# FR–Collatz Formalization

**Lean 4 formalization and companion manuscripts for the FR (Function-of-R) Decoupling-by-Bisection framework.**

[Jump to the Chinese overview](#中文概览)

> [!IMPORTANT]
> **Research artifact, not an unconditional proof of the Collatz conjecture.**
> The Lean source formalizes the FR framework, its proved invariants, and explicit
> conditional implications. The key conjectural inputs remain open `Prop`s: they
> are neither proved nor assumed as axioms. The numerical scans reported in the
> manuscripts are not recomputed in Lean. Please read [Scope and caveats](#scope-and-caveats)
> before citing this repository.

## Overview

The FR (Function-of-R) Decoupling-by-Bisection framework represents Collatz
dynamics on pairs `(Q, R)` via the decomposition `n = 2Q + R`, with `R > 0`
(and `R = 1` for an odd initial state). The two components separate the scaling
part from the carry-carrying part of the iteration. This repository collects:

- a single Lean 4 source file developing the FR framework (Part I) and its
  layer-topology continuation (Part II);
- two companion manuscripts describing the research programme in detail;
- documentation and licensing for the Lean source.

## Repository contents

| Path | Description |
| --- | --- |
| [`FR_Collatz.lean`](FR_Collatz.lean) | The complete Lean 4 source (3,448 lines): definitions, lemmas, theorems, and explicit conditional statements for Parts I and II. |
| [`papers/FR_Framework_2026-12-28.pdf`](papers/FR_Framework_2026-12-28.pdf) | **Part I companion manuscript:** *FR (Function-of-R) Decoupling-by-Bisection Framework: Discrete Dynamical Analysis of the Collatz Map*. Fei Ren and Fuwen Ren, 28 December 2026, 33 pages. |
| [`papers/FR_Level_Topology_2026-11-23.pdf`](papers/FR_Level_Topology_2026-11-23.pdf) | **Part II companion manuscript:** *Continuation of the FR (Function-of-R) Decoupling-by-Bisection Framework: A Study of the Collatz Map Based on Level-Topology*. Fei Ren and Wei Ren, 23 November 2026, 15 pages. |
| [`LICENSE`](LICENSE) | MIT license for the Lean source. The companion PDFs are not covered by this license; see [License](#license). |

The repository filenames of the PDFs have been normalized for readability; the
PDF contents are unchanged from the author-supplied versions. The manuscript
dates are those printed in the PDFs. Part II builds on Part I.

## What is formalized

### Part I — FR dynamics and the conditional route to Collatz

The Lean file defines `FRState`, the FR transition `fr_step`, its iteration
`fr_iter`, the potential `fr_x (Q, R) = Q / R`, first crossings, the strengthened
potential `fr_y`, and the Collatz conjecture as a Lean `Prop`.

Main Lean entry points:

- `fr_equivalence` and `fr_iter_equiv`: the FR step and its iterates agree
  pointwise with the Collatz map and its iterates.
- `fr_x_step_noninc`: the base potential `x = Q/R` is non-increasing under FR
  steps, with companion lemmas identifying when it is constant or decreases.
- `no_non_trivial_cycle`: no cycle can remain entirely in the region `Q > 0`.
- `bounded_orbit_reaches_Q_zero`: every valid bounded FR orbit reaches `Q = 0`
  in finitely many steps.
- `collatz_iter_eq_one_of_odd_ge_five` and
  `collatzConjecture_of_conjectures`: **conditional** results. If
  `concavityConjecture` and `limitTruncationConjecture` both hold, then every
  positive integer reaches `1` under Collatz iteration.

`concavityConjecture` and `limitTruncationConjecture` are defined as `Prop`s and
are **not proved** in the source.

### Part II — Layer topology and the conditional residence-bound theorem

Part II reuses the FR definitions from Part I and studies layers
`[2^m, 2^(m+1))`, residence counts, and level-wise inflow/outflow.

Main Lean entry points:

- `p2_collatz_step_leaves_layer`: for `m ≥ 1`, a single Collatz step from layer
  `m` never stays in layer `m`.
- `p2_flow_conservation`: under its stated side conditions, residence counts and
  the level-wise inflow/outflow satisfy the finite-prefix flow-conservation
  identity.
- `p2_reaches_one_conditional`: assume the level-wise residence bound
  `p2_residenceBound C` for some `C`, the quantitative condition
  `559 * C < 2^59`, finite verification below `2^68`
  (`p2_verifiedBelow (2^68)`), and boundedness of the standard FR orbit of an
  odd `n ≥ 5`. Then some iterate of `n` equals `1`.
- `p2_reaches_one_conditional_five`: the specialization of the preceding theorem
  to the empirical candidate `C = 5`.

`p2_residenceConjecture` (the Level-wise maximum residence count conjecture) is
an open `Prop`. `p2_empiricalBoundFive` only records the empirical candidate
`C = 5`; it is not a theorem. `fr_bounded` and `p2_verifiedBelow (2^68)` are
explicit hypotheses, not axioms.

## Scope and caveats

- **No unconditional proof of the Collatz conjecture is claimed.** The final
  conditional theorems require the stated conjectures and/or finite-verification
  and boundedness hypotheses.
- A source-text audit finds no `sorry`, `admit`, or custom `axiom` declarations.
  This observation is not a substitute for a Lean kernel check or independent
  review.
- The numerical scans, regression fits, Fourier plots, and the exhaustive
  verification below `2^68` reported in the manuscripts are **not recomputed**
  by the Lean file. Where relevant they appear only as hypotheses or as
  explicitly unproved `Prop`s.
- The manuscripts are research texts shared for scholarly scrutiny. Comments,
  counterexamples, corrections, and independent checks are welcome.

## Checking the formalization

`FR_Collatz.lean` is a single source file importing Mathlib, not a standalone
proof script. The local development workspace uses
`leanprover/lean4:v4.26.0`. This repository does not yet pin a Lake manifest or
include continuous integration.

To type-check the source inside an existing Lake project that has a compatible
Mathlib installation already fetched and built, run:

```bash
lake env lean /absolute/path/to/FR_Collatz.lean
```

After importing the compiled module, useful audit commands are:

```lean
#print axioms collatzConjecture_of_conjectures
#print axioms p2_reaches_one_conditional_five
```

Please report the exact Lean/Mathlib versions, command, and first diagnostic if
you encounter a compatibility or elaboration problem.

## Feedback and citations

Please use [GitHub Issues](https://github.com/hustrenfei/FR_Collatz/issues) for
concrete errors, reproducibility reports, and suggested corrections. When
citing, link to this repository and cite the relevant companion manuscript by
title, authors, and date.

## License

The Lean source code in this repository is released under the [MIT License](LICENSE).
The PDF manuscripts are separately authored companion works; they are **not**
licensed under MIT by this repository. Their copyrights remain with their
respective authors. Please contact the authors regarding reuse of the PDFs.

---

## 中文概览

本仓库包含 **FR（Function-of-R）二分退耦框架**的 Lean 4 形式化源码与两篇配套论文。
框架把 Collatz 迭代表示为 `n = 2Q + R` 上的二维状态 `(Q, R)`，并分别研究：

- **Part I（FR 框架）**：FR 状态转移与 Collatz 映射的等价性、势函数
  `x = Q/R` 的单调性、`Q > 0` 区域不存在非平凡循环，以及有界轨道有限步到达
  `Q = 0`。主要文件为 [`FR_Collatz.lean`](FR_Collatz.lean)，配套论文见上表
  `FR_Framework_2026-12-28.pdf`《FR (Function-of-R) Decoupling-by-Bisection
  Framework: Discrete Dynamical Analysis of the Collatz Map》（Fei Ren、Fuwen Ren，
  2026-12-28）。
- **Part II（层拓扑）**：层区间 `[2^m, 2^(m+1))`、驻留次数与流入/流出守恒；
  在驻留上界、`2^68` 以下有限验证及轨道有界性等明确前提下，得到轨道到达 `1`
  的条件收敛定理。配套论文为
  `FR_Level_Topology_2026-11-23.pdf`《Continuation of the FR (Function-of-R)
  Decoupling-by-Bisection Framework: A Study of the Collatz Map Based on
  Level-Topology》（Fei Ren、Wei Ren，2026-11-23）。

> **重要说明：本仓库不是 Collatz 猜想的无条件证明。** 凹性猜想
> `concavityConjecture`、极限截断猜想 `limitTruncationConjecture`、层最大驻留
> 次数猜想 `p2_residenceConjecture` 以及 `2^68` 以下有限验证和轨道有界性，均作为
> 未证明的 `Prop` 或条件定理的显式假设出现，而不是公理。论文中的数值扫描与图表
> 没有在 Lean 中重新计算。Lean 源码中没有 `sorry`、`admit` 或自定义 `axiom`
> 声明；但这不能代替实际内核检查与同行审查。

**许可证：** `FR_Collatz.lean` 采用 MIT License；两篇 PDF 论文为独立署名作品，
不在 MIT 许可范围内，版权归各自作者所有。

欢迎通过 [GitHub Issues](https://github.com/hustrenfei/FR_Collatz/issues) 报告
错误、复现问题或提出修正建议。
