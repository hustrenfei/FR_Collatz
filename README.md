# FR–Collatz Formalization

**Decoupling the chaos of Collatz dynamics — a two-dimensional Lyapunov theory, formalized in Lean 4.**

[简体中文简介](#中文简介)

The FR (Function-of-R) Decoupling-by-Bisection framework turns the Collatz map
into an exactly equivalent two-dimensional dynamical system. Writing
`n = 2Q + R` separates a high-order pure-scaling component `Q` from a residual
component `R` that absorbs every carry. The entanglement behind the seemingly
chaotic iteration is broken open, and a new monotone structure appears.

## Highlights

- **Decoupling the chaos.** The FR state transition removes the carry
  interference from the large scaling component. `fr_equivalence` and
  `fr_iter_equiv` prove that the resulting `(Q, R)` dynamics agrees pointwise
  with the Collatz map, at every step and for every iterate.

- **The long-sought global monotone Lyapunov potential `x = Q/R`.** The base FR
  potential is non-increasing at every step for every valid state. This supplies
  the globally monotone Lyapunov potential function for Collatz dynamics that
  the field has sought for some 90 years. It is formalized by
  `fr_x_step_noninc` and `fr_x_fr_step_noninc`, together with the exact
  classification of equality and strict-decrease cases.

- **A globally strictly decreasing, well-ordered integer Lyapunov function
  `y`.** The strengthened FR potential is integer-valued, well-ordered, and
  drops by at least one at every transition with `Q > 0`
  (`fr_y_step_lt`, `fr_int_y_step_le_sub_one`). At `Q = 0` it remains zero.
  This is a second, stronger descent principle: not merely non-increase, but a
  strict well-founded decrease on the entire `Q > 0` region.

- **Unconditional exclusion of nontrivial cycles for `Q > 0`.** Lean proves
  `no_non_trivial_cycle`: no positive-period FR cycle can remain in the region
  `Q > 0`. Consequently, any hypothetical nontrivial Collatz cycle is forced
  into the boundary subspace `Q = 0`. For bounded orbits,
  `bounded_orbit_reaches_Q_zero` further proves that `Q = 0` is reached in
  finitely many steps.

- **A structured reduction of the remaining problem.** The framework does not
  leave the boundary behavior unstructured. The **Concavity Conjecture** for
  the FR phase-transition function gives a reduction of the nontrivial-cycle
  problem in the `Q = 0` regime. The **Limit-Truncation Conjecture** for the
  potential `x = Q/R`, together with the Concavity Conjecture, provides the
  structural reduction of divergent orbits. Lean proves
  `collatzConjecture_of_conjectures`: if these two explicit conjectures hold,
  then the Collatz conjecture follows for every positive integer.

> **Open frontier — collaboration invited.** The two conjectures above are the
> precise remaining frontier of the programme. They are formalized as Lean
> `Prop`s and enter the conditional theorems as explicit hypotheses; they are
> not axioms. The author warmly invites mathematicians, number theorists, and
> Lean formalizers to collaborate in closing this frontier and completing the
> final proof of the Collatz conjecture.

## Papers and repository contents

| Path | Description |
| --- | --- |
| [`Solution.lean`](Solution.lean) | Complete Lean 4 proof development (3,490 lines), covering the FR framework (Part I) and its layer-topology continuation (Part II). |
| [`Challenge.lean`](Challenge.lean) | Short independent statement surface for Lean's Comparator: definitions plus two conditional headline theorems with deliberate `sorry` holes. |
| [`FR_Collatz.lean`](FR_Collatz.lean) | Thin root module re-exporting the proof development. |
| [`comparator.json`](comparator.json) | Comparator configuration naming the two compared theorems and permitted standard axioms. |
| [`formalization.yaml`](formalization.yaml) | Palomar metadata: provenance, sources, scope, axioms, automation disclosure, fidelity, and review status. |
| [`papers/FR_Framework_2026-12-28.pdf`](papers/FR_Framework_2026-12-28.pdf) | **Part I:** *FR (Function-of-R) Decoupling-by-Bisection Framework: Discrete Dynamical Analysis of the Collatz Map*. Fei Ren and Fuwen Ren, 28 December 2026, 33 pages. |
| [`papers/FR_Level_Topology_2026-11-23.pdf`](papers/FR_Level_Topology_2026-11-23.pdf) | **Part II — continuation:** *Continuation of the FR (Function-of-R) Decoupling-by-Bisection Framework: A Study of the Collatz Map Based on Level-Topology*. Fei Ren and Wei Ren, 23 November 2026, 15 pages. |
| [`LICENSE`](LICENSE) | MIT license for the Lean source. The separately authored PDF manuscripts are not covered by MIT; see [License](#license). |

The PDF filenames have been normalized for readability; their contents are
unchanged from the author-supplied versions. Part II builds on Part I.

## Inside the Lean development

### Part I — decoupling, Lyapunov potentials, and the route to Collatz

The source defines the FR state and transition (`FRState`, `fr_step`,
`fr_iter`), the base potential `fr_x (Q, R) = Q / R`, the strengthened real and
integer potentials `fr_y` and `fr_int_y`, first-crossing geometry, the
phase-transition function `z`, and the two open conjectures.

| Lean entry point | Content |
| --- | --- |
| `fr_equivalence`, `fr_iter_equiv` | Exact pointwise agreement of FR dynamics with Collatz iteration. |
| `fr_x_step_noninc` | The `x = Q/R` potential is non-increasing at every valid FR step. |
| `fr_y_step_lt`, `fr_int_y_step_le_sub_one` | Strict decrease of the strengthened well-ordered integer Lyapunov function while `Q > 0`. |
| `no_non_trivial_cycle` | No nontrivial cycle can stay entirely in `Q > 0`. |
| `bounded_orbit_reaches_Q_zero` | Every valid bounded FR orbit reaches the boundary `Q = 0` in finitely many steps. |
| `concavityConjecture`, `limitTruncationConjecture` | The two structural conjectures at the open frontier. |
| `collatz_iter_eq_one_of_odd_ge_five`, `collatzConjecture_of_conjectures` | The conditional finale: the two conjectures imply the Collatz conjecture. |

### Part II — layer topology and quantitative residence bounds

The continuation reuses the FR state transition and studies dyadic layers
`[2^m, 2^(m+1))`, residence counts, and level-wise inflow/outflow.

- `p2_collatz_step_leaves_layer`: a Collatz step from layer `m ≥ 1` never stays
  in that layer.
- `p2_flow_conservation`: the finite-prefix level-wise flow-conservation law.
- `p2_residenceConjecture`: the Level-wise maximum residence count conjecture,
  an open structural input on the asymptotic growth `u_m ≤ C m`.
- `p2_reaches_one_conditional` and `p2_reaches_one_conditional_five`: explicit
  conditional convergence theorems from a residence bound, the quantitative
  condition `559 * C < 2^59`, finite verification below `2^68`, and orbit
  boundedness to reaching `1`.

## Formal verification notes

- The source contains no `sorry`, `admit`, or custom `axiom` declarations. The
  open conjectures are represented as `Prop`s; the conditional theorems retain
  them, together with the stated numerical-verification and boundedness inputs,
  as explicit hypotheses.
- The numerical scans, regression fits, Fourier plots, and the exhaustive
  verification below `2^68` reported in the manuscripts are not recomputed by
  the Lean source. They enter only where explicitly stated.
- The Lean file is the machine-checkable companion to the manuscripts. The full
  research programme, including the analytic motivation and the open
  conjectures, is developed in the two PDFs.

## Checking the formalization

The repository is a self-contained Lake project pinned to
`leanprover/lean4:v4.37.0-rc1` and Mathlib `v4.37.0-rc1`, with the dependency
revision committed in [`lake-manifest.json`](lake-manifest.json). It can be
built directly:

```bash
lake exe cache get
lake build
```

For Palomar's independent proof check, `Challenge.lean` states the two
conditional headline theorems without importing the project's proof code.
`Solution.lean` proves the same declarations, and `comparator.json` configures
Lean's bundled `lake comparator` to compare them:

```bash
lake comparator --config comparator.json
```

The published configuration compares:

- `collatzConjecture_of_conjectures`: the two Part I conjectures imply the
  Collatz conjecture;
- `p2_reaches_one_conditional`: the Part II conditional convergence theorem
  with explicit residence-bound, finite-verification, and boundedness
  hypotheses.

The permitted axioms are exactly Lean's standard `propext`, `Quot.sound`, and
`Classical.choice`. The two `sorry` warnings in `Challenge.lean` are the
deliberate statement holes expected by Comparator; the proof development in
`Solution.lean` contains no `sorry`.

Useful axiom-audit commands after building the project are:

```lean
lake env lean --stdin <<'EOF'
import Solution
#print axioms collatzConjecture_of_conjectures
#print axioms p2_reaches_one_conditional
EOF
```

## Collaboration and feedback

The author welcomes collaboration on the remaining conjectures, independent
checks, new proofs, counterexamples, and reproducibility reports. Please use
[GitHub Issues](https://github.com/hustrenfei/FR_Collatz/issues) or
[GitHub Discussions](https://github.com/hustrenfei/FR_Collatz/discussions).
When citing, link to this repository and cite the relevant manuscript.

## License

The Lean source code is released under the [MIT License](LICENSE). The PDF
manuscripts are separately authored companion works and are not covered by
this license; their copyrights remain with their respective authors.

---

## 中文简介

**FR–Collatz 形式化：解耦 Collatz 动力学的混沌，建立二维 Lyapunov 理论。**

本仓库是 **FR（Function-of-R）二分解耦范式**的 Lean 4 形式化与两篇配套论文。
通过把正整数精确分解为 `n = 2Q + R`，FR 把 Collatz 迭代等价地转化为二维状态
`(Q, R)` 上的动力系统：高阶主部 `Q` 只承担纯缩放，余项 `R` 吸收全部进位扰动。
原本纠缠在一起的缩放与进位被彻底分离，混沌背后出现了清晰的单调结构。

### 核心亮点

- **解耦混沌，精确等价。** FR 状态转移把进位干扰从大数主部中剥离。Lean 的
  `fr_equivalence`、`fr_iter_equiv` 证明：FR 迭代在每一步、每一次迭代上都与
  Collatz 映射逐点一致。

- **找到学界追寻约 90 年的全局单调 Lyapunov 势函数 `x = Q/R`。** 对任意合法
  FR 状态，基础势函数 `x` 在每一步都不增。它给出了 Collatz 动力学中长期寻找的
  全局单调 Lyapunov 势函数；`fr_x_step_noninc` 证明单调性，相关定理完整刻画
  等号与严格下降的条件。

- **构造全局严格递减的良序整数值 Lyapunov 函数 `y`。** 强化后的 FR 势函数是
  非负整数值的良序 Lyapunov 势；当 `Q > 0` 时，每一步至少下降 1：
  `fr_y_step_lt`、`fr_int_y_step_le_sub_one`。到达 `Q = 0` 后 `y` 保持为 0。
  这不仅是单调不增，而是在整个 `Q > 0` 区域上的严格良基下降。

- **严格排除 `Q > 0` 情形下的全部 Collatz 非平凡循环。** Lean 无条件证明
  `no_non_trivial_cycle`：任何正周期的 FR 循环都不可能始终停留在 `Q > 0`。
  因此，任何假设性的 Collatz 非平凡循环都被严格逼入边界子空间 `Q = 0`。
  `bounded_orbit_reaches_Q_zero` 进一步证明：每条合法的有界 FR 轨道都在有限步内
  到达 `Q = 0`。

- **把最后的困难凝练为结构清晰的猜想。** 对 FR 相变函数提出**凹性猜想**，据此
  规约 `Q = 0` 区域中的非平凡循环问题；提出势函数 `x = Q/R` 的**极限截断
  猜想**，并与凹性猜想相结合，对发散轨道作出结构性规约。Lean 定理
  `collatzConjecture_of_conjectures` 严格证明：若这两个猜想成立，则对每个正整数
  Collatz 猜想成立。

> **开放前沿，诚邀合作。** 上述两个猜想是这一纲领最后的关键前沿；它们在 Lean
> 中被严格表述为 `Prop`，在条件定理中作为显式假设出现，而不是公理。作者诚挚期待
> 与数论、动力系统和形式化证明领域的学者合作，攻克最后的猜想，完成 Collatz 猜想
> 的最终证明。

### 仓库内容

- [`Solution.lean`](Solution.lean)：3,490 行完整 Lean 4 证明源码，包含 Part I
  （FR 框架、Lyapunov 势函数、循环排除与条件归约）以及 Part II（层拓扑续篇）。
- [`Challenge.lean`](Challenge.lean)：供 Comparator 独立审阅的简短陈述文件；
  其中两个 `sorry` 是 Comparator 要求的声明占位符，证明代码中没有 `sorry`。
- [`comparator.json`](comparator.json)、[`formalization.yaml`](formalization.yaml)：
  Palomar 比较器配置与形式化元数据。
- [`FR_Framework_2026-12-28.pdf`](papers/FR_Framework_2026-12-28.pdf)：Part I
  配套论文 *FR (Function-of-R) Decoupling-by-Bisection Framework: Discrete
  Dynamical Analysis of the Collatz Map*（Fei Ren、Fuwen Ren，2026-12-28，33 页）。
- [`FR_Level_Topology_2026-11-23.pdf`](papers/FR_Level_Topology_2026-11-23.pdf)：
  Part II 续篇 *Continuation of the FR (Function-of-R) Decoupling-by-Bisection
  Framework: A Study of the Collatz Map Based on Level-Topology*（Fei Ren、Wei
  Ren，2026-11-23，15 页）。该文引入二进层 `[2^m, 2^(m+1))`、层驻留次数和层间
  流入/流出守恒，并给出显式的条件收敛定理 `p2_reaches_one_conditional`。

### 验证与许可

Lean 证明源码中没有 `sorry`、`admit` 或自定义 `axiom`；开放猜想以 `Prop` 形式保留，
论文中的数值扫描、拟合、图表与 `2^68` 以下有限验证没有在 Lean 源码中重新计算。
仓库现已固定为 Lake 项目，工具链为 `leanprover/lean4:v4.37.0-rc1`，Mathlib 为
`v4.37.0-rc1`，可直接运行：

```bash
lake build
lake comparator --config comparator.json
```

提交 Palomar 时应使用提交后的完整 40 位 Git commit SHA，并选择仓库根目录的
`comparator.json`；Palomar 在 Linux 沙箱中独立重建 Challenge 与 Solution，
比较定理类型、检查公理，并重放证明到内核。普通 `lake build` 通过不等同于
Palomar 已完成审核或登记。

Lean 源码采用 [MIT License](LICENSE)；两篇 PDF 为独立署名论文，不在 MIT 许可
范围内，版权归各自作者所有。

**合作与反馈：** 欢迎通过
[Issues](https://github.com/hustrenfei/FR_Collatz/issues) 或
[Discussions](https://github.com/hustrenfei/FR_Collatz/discussions)
提交独立核查、新证明、反例、修正意见或复现报告。诚邀全球同行携手完成最后的证明。
