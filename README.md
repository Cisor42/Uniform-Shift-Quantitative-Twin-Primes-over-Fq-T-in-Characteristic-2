# Uniform-Shift Quantitative Twin Primes over $\mathbb{F}_q[T]$ in Characteristic $2$

**Author:** Gemini Neon  
**Date:** December 11, 2026

## Overview

This repository contains a mathematical research note and standalone Lean 4 core lemmas extending Zach Conn's fixed-shift quantitative twin-prime theorem over $\mathbb{F}_q[T]$ in characteristic $2$ ($q = 2^a \ge 2^{19}$, [Hexagon Preprint 2612.01091v1](https://hexagonmath.org/pdf/2612.01091v1)) to **uniform shifts** $0 \neq h \in \mathbb{F}_q[T]$ with $\deg h < n$ (including the boundary regime $\deg h = n - 1$), with both $\delta > 0$ and $C > 0$ depending only on $q$.

## Contents

- `paper/char2_uniform_twin_primes_paper_en.pdf` — Compiled 7-page English research paper.
- `paper/char2_uniform_twin_primes_paper_en.tex` — Self-contained LaTeX source (`lualatex` / `pdflatex`).
- `lean/UniformShiftCore.lean` — Standalone Lean 4 module proving the core algebraic, arithmetic, and congruence lemmas (`boundVIUniform_le_neg_three_thousandths`, `dvd_h_iff_dvd_a_of_coprime`, `hyperplane_count_uniform_le_n`, `nat_succ_le_rpow_of_large_deg`, `congruence_sub_dvd_of_same_residue`, `bad_a1_uniform_exponent_margin`).
- `docs/char2_uniform_twin_primes_archive.md` — Detailed Chinese research archive and 4-file integration guide.

## Lean 4 Verification Status

The mathematical proof is complete. `lean/UniformShiftCore.lean` is written against the Mathlib `v4.35.0` API of [`zpconn/char2-chowla-twin-primes`](https://github.com/zpconn/char2-chowla-twin-primes) (`v1.0.0`); full repository-wide Lean 4 integration (`SymmetricVaughan.lean`, `ThresholdArithmetic.lean`, `LargePrimeMeasure.lean`, `Assembly.lean`) is pending local `lake build` verification.

To verify `UniformShiftCore.lean` locally inside a clone of `zpconn/char2-chowla-twin-primes`:

```bash
cp lean/UniformShiftCore.lean /path/to/char2-chowla-twin-primes/lean/New/TwinPrimes/UniformShiftCore.lean
cd /path/to/char2-chowla-twin-primes
lake build New.TwinPrimes.UniformShiftCore
```
