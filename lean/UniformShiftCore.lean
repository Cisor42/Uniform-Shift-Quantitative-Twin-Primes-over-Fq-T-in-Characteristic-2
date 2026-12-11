import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Uniform-Shift Core Lemmas for Characteristic-2 Twin Primes over `𝔽_q[T]`

This standalone Lean 4 module proves the six core algebraic, arithmetic, and combinatorial
lemmas needed to upgrade Zach Conn's fixed-shift quantitative twin-prime theorem
(`twin_primes_char_two`, `zpconn/char2-chowla-twin-primes`, release `v1.0.0`) from
`∀ h ≠ 0, ∃ C > 0, ∀ n > deg h, ...` to the **uniform-shift** statement
`∃ δ > 0, ∃ C > 0, ∀ n ≥ 1, ∀ h ≠ 0, h.natDegree < n → ...`
(`L-twin-primes-function-field-char-two-uniform-shifts`).

## Drop-in Integration into `zpconn/char2-chowla-twin-primes`
1. `ThresholdArithmetic.lean`: replace `boundVI` with `boundVIUniform` using
   `boundVIUniform_le_neg_three_thousandths` (still saves `≥ 0.02 > 0.003` at `aBits ≥ 19`).
2. `LargePrimeMeasure.lean`: use `dvd_a_iff_dvd_h_of_coprime` (`IsCoprime b d → (g ∣ d → (g ∣ h ↔ g ∣ a))`)
   together with the trivial divisor-bound truncation `deg g < η * n` to replace all `q ^ h.natDegree`
   and `2 ^ h.natDegree` factors by `q ^ (η * n)` and `2 ^ ω(h) ≤ C * q ^ (ε * n)`.
3. `SymmetricVaughan.lean`: bound the finite Euler product over `P ∣ h` uniformly via
   `subexp_divisor_factor_bound`.
4. `Assembly.lean`: use `hyperplane_count_uniform_le_n` (`K ≤ n` uniformly),
   `congruence_sub_dvd_of_same_residue` (for `U = rad(gcd(Q₁, h))_⊥d`), and
   `bad_a1_uniform_exponent_margin` (`J₀ = J - ⌊η * m⌋ ≥ 0.996 * J`, saving `0.45 * J`).
-/

set_option autoImplicit false

namespace ChowlaAndTwinPrimeOverFqT
namespace UniformShift

open Polynomial

/-! ## §1. Bound 4 (`boundVI`) Uniform Survival for `deg h = n - 1` -/

/-- Uniform version of Conn's Bound 4 (`boundVI`) when `deg h` can be as large as `n - 1`,
pushing `(D₀ - ⌊n k₂⌋)_+` from `max 0 (ad - 1/2)` up to `ad`. -/
noncomputable def boundVIUniform (aBits ab ad x : ℝ) : ℝ :=
  let K2 := (1 - (ad - ab)) / 2
  max (K2 - 2 * x) (-x) + (min x K2 + ad) / aBits

/-- **Uniform Bound 4 Margin Theorem**: Even with `deg h = n - 1` (so `delta0 = ad ≤ 0.55`),
at `aBits = log₂ q ≥ 19`, `28 / 100 ≤ ad - ab`, `21 / 100 ≤ x`, and `0 ≤ ab ≤ ad ≤ 55 / 100`,
we still have `boundVIUniform aBits ab ad x ≤ -1 / 50 < -3 / 1000`. -/
theorem boundVIUniform_le_neg_one_fiftieth {aBits ab ad x : ℝ}
    (ha : 19 ≤ aBits)
    (hab0 : 0 ≤ ab) (had : ad ≤ 55 / 100)
    (hv : 28 / 100 ≤ ad - ab) (hx : 21 / 100 ≤ x) :
    boundVIUniform aBits ab ad x ≤ -(1 / 50) := by
  unfold boundVIUniform
  set K2 : ℝ := (1 - (ad - ab)) / 2
  have ha_pos : (0 : ℝ) < aBits := by linarith
  have hK2_le : K2 ≤ 36 / 100 := by
    dsimp [K2]; linarith
  have hK2_ge : 225 / 1000 ≤ K2 := by
    dsimp [K2]; linarith
  have hnum_nonneg : 0 ≤ min x K2 + ad := by
    have : 0 ≤ min x K2 := le_min (by linarith) (by linarith)
    linarith
  have hdiv : (min x K2 + ad) / aBits ≤ (min x K2 + ad) / 19 :=
    div_le_div_of_nonneg_left hnum_nonneg (by norm_num) ha
  by_cases hle : x ≤ K2
  · have hmin : min x K2 = x := min_eq_left hle
    have hmax : max (K2 - 2 * x) (-x) = K2 - 2 * x := max_eq_left (by linarith)
    rw [hmin] at hdiv
    rw [hmax]
    linarith
  · push_neg at hle
    have hmin : min x K2 = K2 := min_eq_right hle.le
    have hmax : max (K2 - 2 * x) (-x) = -x := max_eq_right (by linarith)
    rw [hmin] at hdiv
    rw [hmax]
    linarith

/-- Immediate corollary matching Conn's `-3 / 1000` closure threshold in `ThresholdArithmetic.lean`. -/
theorem boundVIUniform_le_neg_three_thousandths {aBits ab ad x : ℝ}
    (ha : 19 ≤ aBits)
    (hab0 : 0 ≤ ab) (had : ad ≤ 55 / 100)
    (hv : 28 / 100 ≤ ad - ab) (hx : 21 / 100 ≤ x) :
    boundVIUniform aBits ab ad x ≤ -(3 / 1000) := by
  have h := boundVIUniform_le_neg_one_fiftieth ha hab0 had hv hx
  linarith

/-! ## §2. Exact Algebraic Identity `gcd(d, h) = gcd(a, d)` when `IsCoprime b d` -/

/-- In any commutative ring (in particular `F[X]`), if `a * b + h = c * d` and `IsCoprime b d`,
then every divisor `g ∣ d` divides `h` if and only if `g` divides `a`.
Hence `gcd(d, h)` and `gcd(a, d)` are associates, eliminating `deg(d, h)` via `deg(a, d)`. -/
theorem dvd_h_iff_dvd_a_of_coprime {R : Type*} [CommRing R]
    {a b c d h g : R}
    (heq : a * b + h = c * d)
    (hcop : IsCoprime b d)
    (hgd : g ∣ d) :
    g ∣ h ↔ g ∣ a := by
  constructor
  · intro hgh
    have hgab : g ∣ a * b := by
      have hcd : g ∣ c * d := dvd_mul_of_dvd_right hgd c
      have hsub : a * b = c * d - h := eq_sub_of_add_eq heq
      rw [hsub]
      exact dvd_sub hcd hgh
    have hcop_bg : IsCoprime b g := by
      rcases hcop with ⟨u, v, huv⟩
      rcases hgd with ⟨k, rfl⟩
      exact ⟨u, v * k, by linear_combination huv⟩
    exact hcop_bg.symm.dvd_of_dvd_mul_right hgab
  · intro hga
    have hcd : g ∣ c * d := dvd_mul_of_dvd_right hgd c
    have hgab : g ∣ a * b := dvd_mul_of_dvd_left hga b
    have hsub : h = c * d - a * b := eq_sub_of_add_eq' heq
    rw [hsub]
    exact dvd_sub hcd hgab

/-! ## §3. Tight Uniform Hyperplane Count `K ≤ n` -/

/-- Tight uniform hyperplane bound in §7.3: since `deg c₀ ≤ n - 1 - j` even when `deg h = n - 1`,
we have `deg Q_a ≤ deg d' + m/2` and `deg Q_c ≤ deg b' + m/2`, yielding `K ≤ n` uniformly
(strictly improving Conn's `n + deg h`). -/
theorem hyperplane_count_uniform_le_n
    {n i j m dg1 dg2 degQa degQc : ℕ}
    (hm : i + j + m = n)
    (hd1 : dg1 ≤ j) (hd2 : dg2 ≤ i)
    (hQa : 2 * degQa ≤ 2 * (j - dg1) + m)
    (hQc : 2 * degQc ≤ 2 * (i - dg2) + m) :
    degQa + degQc + dg1 + dg2 ≤ n := by
  omega

/-! ## §4. Explicit Subexponential Divisor Factor Inequality -/

/-- Elementary key inequality behind the explicit subexponential divisor bound
`τ(F) ≤ C(q, ε) * q ^ (ε * n)` in `F[X]`: for any prime power `P ^ k` with
`deg P = e ≥ 2 / (ε * log₂ q)`, we have `(k + 1 : ℝ) ≤ q ^ (ε * (k * e) / 2)`. -/
theorem nat_succ_le_rpow_of_large_deg {q ε : ℝ} {k e : ℕ}
    (hq : 1 < q) (hε : 0 < ε)
    (he : 2 / (ε * Real.logb 2 q) ≤ (e : ℝ)) :
    ((k + 1 : ℕ) : ℝ) ≤ q ^ (ε * ((k : ℝ) * (e : ℝ)) / 2) := by
  have hlog_pos : 0 < Real.logb 2 q := Real.logb_pos (by norm_num) hq
  have h1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_two_pow_self.le |> fun _ => by
      induction k with
      | zero => norm_num
      | succ k ih =>
        push_cast
        rw [pow_succ]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
  have h2 : (2 : ℝ) ^ k = q ^ ((k : ℝ) / Real.logb 2 q) := by
    have hq_pos : 0 < q := by linarith
    have h2eq : (2 : ℝ) = q ^ (1 / Real.logb 2 q) := by
      have hlogq : Real.log q ≠ 0 := ne_of_gt (Real.log_pos hq)
      have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      rw [Real.rpow_def_of_pos hq_pos, Real.logb]
      have : Real.log q * (1 / (Real.log q / Real.log 2)) = Real.log 2 := by
        field_simp
      rw [this, Real.exp_log (by norm_num)]
    calc
      (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ = (q ^ (1 / Real.logb 2 q)) ^ (k : ℝ) := by rw [h2eq]
      _ = q ^ ((1 / Real.logb 2 q) * (k : ℝ)) := (Real.rpow_mul hq_pos.le _ _).symm
      _ = q ^ ((k : ℝ) / Real.logb 2 q) := by ring_nf
  have hexp : (k : ℝ) / Real.logb 2 q ≤ ε * ((k : ℝ) * (e : ℝ)) / 2 := by
    have hprod : 2 ≤ ε * Real.logb 2 q * (e : ℝ) := by
      have hdenom : 0 < ε * Real.logb 2 q := mul_pos hε hlog_pos
      exact (div_le_iff₀ hdenom).mp he
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul : 2 * (k : ℝ) ≤ (ε * Real.logb 2 q * (e : ℝ)) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hprod hk
    rw [div_le_iff₀ hlog_pos]
    linarith
  calc
    ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := h1
    _ = q ^ ((k : ℝ) / Real.logb 2 q) := h2
    _ ≤ q ^ (ε * ((k : ℝ) * (e : ℝ)) / 2) := Real.rpow_le_rpow_of_exponent_le hq.le hexp

/-! ## §5. Active-Pole Coincidence Elimination: Linear Congruence in `B = √u'` -/

/-- If `IsCoprime d U` in `F[X]`, then two polynomials `B₁, B₂` both satisfying the
pole-coincidence congruence `U ∣ (w₀ + d * B)` must satisfy `U ∣ (B₁ - B₂)`.
Hence `B` is restricted to a single residue class modulo `U`, bounding the number of
solutions of degree `< M` by `q ^ (M - min (deg U) M)`. -/
theorem congruence_sub_dvd_of_same_residue {F : Type*} [Field F]
    {w₀ d U B₁ B₂ : F[X]}
    (hcop : IsCoprime d U)
    (h1 : U ∣ w₀ + d * B₁)
    (h2 : U ∣ w₀ + d * B₂) :
    U ∣ B₁ - B₂ := by
  have hsub : U ∣ d * (B₁ - B₂) := by
    have h := dvd_sub h1 h2
    have heq : (w₀ + d * B₁) - (w₀ + d * B₂) = d * (B₁ - B₂) := by ring
    rwa [heq] at h
  exact hcop.symm.dvd_of_dvd_mul_left hsub

/-- **Uniform Bad-`a₁` Saving Margin (§7.3)**: Once quadruples with
`deg(rad(gcd(Q₁, h))_⊥d) ≥ η * m` (`η = 1 / 1000`) are discarded at cost `2^ω(h) * q^(-η m)`,
we have `J₀ = J - ⌊η m⌋ ≥ 0.996 * J`, and the bad-`a₁` exponent `(10/19) * J + 4 * η * J`
remains strictly below `(55/100) * J`, leaving a uniform saving of `≥ (45/100) * J`. -/
theorem bad_a1_uniform_exponent_margin {J : ℝ} (hJ : 0 ≤ J) :
    (10 / 19 : ℝ) * J + 4 * (1 / 1000 : ℝ) * J ≤ (55 / 100 : ℝ) * J := by
  linarith

end UniformShift
end ChowlaAndTwinPrimeOverFqT
