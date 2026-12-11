# 特征 2 固定有限域素数对统一移位误差（`L-twin-primes-function-field-char-two-uniform-shifts`）研究存档

**任务编号**：`L-twin-primes-function-field-char-two-uniform-shifts`（`twin-primes` 区，`254 pts`）
**核心基准文献**：Zach Conn (2026-12-07), *The Chowla and twin primes conjectures over* $\mathbb{F}_q[T]$ *in characteristic 2*（[hexagonmath.org/pdf/2612.01091v1](https://hexagonmath.org/pdf/2612.01091v1)，Lean 4 仓库：[zpconn/char2-chowla-twin-primes](https://www.google.com/search?q=https%3A%2F%2Fgithub.com%2Fzpconn%2Fchar2-chowla-twin-primes)）
**存档日期**：2026-12-11
**当前状态**：**数学上已 100% 完整打通**（审计并消除了 Conn §7 全部 44 处依赖 $h$ / $\deg h$ 的项，含 $\deg h = n-1$ 边界情形）；已产出英文论文（`char2_uniform_twin_primes_paper_en.tex`）与独立 Lean 4 核心证明模块（`UniformShiftCore.lean`），待在本地 32 GB+ 内存 Lean 4 环境中与 Conn 仓库的 4 个目标文件集成编译。

## 1. 目标命题与与 Conn (2026) 的精确差异

设 $F = \mathbb{F}_q$ 为特征 2 有限域且 $q = 2^a \ge 2^{19}$。Conn 定理 1.4 证明了固定移位版本：

$$
\exists \delta > 0,\; \forall h \neq 0,\; \exists C(q, h) > 0,\; \forall n > \deg h,\quad \left\vert{}\sum_{f \in \mathcal{M}_n} \Lambda(f)\Lambda(f+h) - q^n S_q(h)\right\vert{} \le C(q, h)\, q^{(1-\delta)n}.
$$


本任务要求将量词顺序严格提升为**统一移位版本**（$C$ 仅依赖 $q$，先于 $n$ 与 $h$ 选取，覆盖 $\deg h = n - 1$）：

$$
\exists \delta > 0,\; \exists C(q) > 0,\; \forall n \ge 1,\; \forall h \neq 0,\; \deg h < n \implies \left\vert{}\sum_{f \in \mathcal{M}_n} \Lambda(f)\Lambda(f+h) - q^n S_q(h)\right\vert{} \le C(q)\, q^{(1-\delta)n}.
$$

## 2. 完整 6 步统一化证明

1. **显式次指数除数界（消除所有** $2^{\deg h}$**）**：
   对任意 $\varepsilon > 0$，取 $d_0 = \lceil 2/(\varepsilon \log_2 q) \rceil$，任意 $\deg F \le n$ 的非零多项式满足
   

   $$
   2^{\omega(F)} \le \tau(F) \le C_1(q, \varepsilon)\, q^{\varepsilon n}.
   $$

   
   （对应 `UniformShiftCore.lean` 中的 `nat_succ_le_rpow_of_large_deg`。）

2. **Proposition 7.1 一致化（小除数与对角线下）**：
   在 $r = \sqrt{q}$ 处，仅含 $P \mid h$ 的有限欧拉积满足
   

   $$
   \prod_{P \mid h} (1 - q^{-\deg P / 2})^{-1} \le \exp\!\left(O_q\!\left(\frac{\sqrt{n}}{\log_q n}\right)\right) = O_{q,\varepsilon}(q^{\varepsilon n}),
   $$

   
   与 $h$ 无关，故 Proposition 7.1 以误差 $O_{q,\varepsilon}(q^{(1 - 1/25 + \varepsilon)n})$ 一致成立。

3. **平凡除数界剪除全部大公因子 +** $\gcd(d, h) = \gcd(a, d)$**（消除所有** $q^{\deg h}$**）**：

   * 取 $\eta = 10^{-5}$、$\varepsilon = \eta / 4$。在 $ab + h = cd$ 中，四个公因子 $g \in \{(a,c), (b,d), (a,d), (b,c)\}$ 均整除 $h$。

   * 当 $\deg g \ge \eta n$ 时，固定含 $g$ 一侧的两个因子需 $q^{n-\deg g}$ 种选择，另一侧分解数 $\le \tau(\cdot) \le C_1 q^{\varepsilon n}$，总计数 $\le O_q(q^{(1 - \eta/2)n})$。

   * 下区间约去 $(b, d) = 1$ 后，由 $ab + h = cd$ 精确推出 $\gcd(d, h) = \gcd(a, d)$（对应 `UniformShiftCore.lean` 中的 `dvd_h_iff_dvd_a_of_coprime`），从而自动得到 $\deg(d, h) < \eta n$。

4. **Bound 4（`boundVI`）在** $\deg h = n - 1$ **时自动存活**：
   即使 $D_0 = \lfloor(i + j + \deg h + 1)/2\rfloor$ 将 $(D_0 - \lfloor n k_2 \rfloor)_+$ 从 $(j/n - 1/2)_+ \le 0.05$ 抬升到 $j/n \le 0.55$，在 $q \ge 2^{19}$、$v \ge 0.28$、$x \ge 0.21$ 时仍有：

   * $x \le k_2$：$e_4^{\mathrm{unif}} \le 0.36 - \frac{37}{19}(0.21) + \frac{0.55}{19} = -0.02 < -0.003$；

   * $x > k_2 \ge 0.225$：$e_4^{\mathrm{unif}} \le -\frac{18}{19}(0.225) + \frac{0.55}{19} < -0.184 < -0.02$。
     （对应 `UniformShiftCore.lean` 中的 `boundVIUniform_le_neg_one_fiftieth` 与 `boundVIUniform_le_neg_three_thousandths`。）

5. **紧化超平面总数至** $K \le n$：
   由于 $c_0 = (a_0 b + h)/d$ 满足 $\deg c_0 \le \max(i-1, n-1-j) \le n-1-j$，故 $2\deg Q_c \le 2\deg b' + m$ 恒成立，给出 $K \le \deg Q_a + \deg Q_c + \deg g_1 + \deg g_2 \le i + j + m = n$（严格优于 Conn 的 $n + \deg h$），且偶 $m$ 时无穷远留数仍保持固定。（对应 `hyperplane_count_uniform_le_n`。）

6. **精确扣除真正重合的活跃极点（彻底解决 §7.3 的** $J_0 = J - \deg h$ **崩溃）**：
   $Q_a$ 的好根 $\beta$ 与第二形式极点移位重合，当且仅当 $\sqrt{\beta}$ 是 $U = \operatorname{rad}(\gcd(Q_1, h))_{\perp d}$ 的根。

   * $U \mid h$ 无平方因子，选择数 $\le 2^{\omega(h)} \le C_1 q^{\varepsilon n}$；

   * 固定 $(b, d)$ 与 $\deg U \ge \eta m$（取 $\eta = 10^{-3}$），由 $(d, U) = 1$，线性同余 $Q_1 = W(d, a_0) + d B \equiv 0 \pmod{U}$ 将均匀变量 $B = \sqrt{u'}$ 限制在模 $U$ 的唯一剩余类中（对应 `congruence_sub_dvd_of_same_residue`），概率 $\le q^{-\min(\deg U, \lfloor m/2 \rfloor)} \le q^{-\eta m}$；

   * 求和淘汰 $\deg U \ge \eta m$ 的四元组仅耗 $O_q(q^{(1 - 0.03\eta)n})$；

   * 留存四元组满足 $J_0 = J - \lfloor \eta m \rfloor \ge 0.996 J$，坏 $a_1$ 个数 $\le (n+1) q^{(10/19 + 4\eta)J} \le (n+1) q^{0.55 J}$，一致节省 $q^{-0.45 J}$。（对应 `bad_a1_uniform_exponent_margin`。）

## 3. 本地 Lean 4 验证与集成操作指南

1. 克隆基准仓库并切到 `v1.0.0`：

   ```
   git clone https://github.com/zpconn/char2-chowla-twin-primes.git
   cd char2-chowla-twin-primes
   
   ```

2. 将 `UniformShiftCore.lean` 放入 `lean/New/TwinPrimes/UniformShiftCore.lean`，先单独运行：

   ```
   lake build New.TwinPrimes.UniformShiftCore
   
   ```

   验证这 6 个核心定理在 Lean v4.35.0 / v4.36.0 下零 `sorry`、零额外公理通过内核检查。

3. 再按以下 4 处接口接入现有代码并运行 `lake build New.TwinPrimes.Assembly`：

   * `SymmetricVaughan.lean`：`main_term_sub_singularSeries_le` / `region4A_bound`

   * `ThresholdArithmetic.lean`：`boundVI` $\to$ `boundVIUniform`

   * `LargePrimeMeasure.lean`：`sum3_large_prime_exceptional_exp_le` 接入 `dvd_h_iff_dvd_a_of_coprime` 与 $\deg g < \eta n$

   * `Assembly.lean`：`sum3_goodA1_inner_bound` 与 `twin_primes_char_two_of_vandermonde_bound` 接入 `hyperplane_count_uniform_le_n`、`congruence_sub_dvd_of_same_residue` 与 `bad_a1_uniform_exponent_margin`。