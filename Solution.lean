/-
# FR–Collatz Formalization: Two Parts

This file contains, in the order of the papers, two connected formalization
projects. **Part I** builds the FR (Function-of-R) decoupling-by-bisection
framework. **Part II** builds on the FR states, iteration, the potential
`fr_x`, first-crossing notions and related theorems from Part I, and introduces
layer topology and level-wise residence counts. Both parts live in this file;
Part II directly reuses definitions and theorems from Part I.

## Part I — First Paper: The FR Decoupling-by-Bisection Framework

- Main objects: the decomposition `n = 2Q + R` (`R > 0`) of a positive odd
  integer, the equivalent FR state transition, and the base potential
  `x = Q / R`.
- Established results: the FR transition agrees pointwise with the Collatz map;
  the potential `x = Q / R` is non-increasing under FR steps; no non-trivial
  cycle exists when `Q > 0` holds throughout the orbit.
- Correct boundedness bridge: `fr_bounded` directly supplies the coordinate
  bounds needed for finite-state pigeonhole, via `bounded_has_repeat`. Together
  with `no_non_trivial_cycle` this yields `bounded_orbit_reaches_Q_zero`:
  every valid bounded orbit reaches `Q = 0` in finitely many steps.
- This part puts forward two open conjectures, defined only as `Prop`s (neither
  axioms nor proved theorems):
  1. **the Concavity Conjecture for the FR Phase‑Transition Function**
     (`concavityConjecture`): a parity-sensitive concavity condition on the
     second finite difference at a first crossing.
  2. **the conjecture on Limit Truncation of FR Potential Function x = Q/R**
     (`limitTruncationConjecture`): concerning the boundary case `Q = 0` and
     divergent orbits.
- Conditional finale of Part I: `collatzConjecture_of_conjectures` proves
  `collatzConjecture` from these two conjectures. The limit-truncation
  conjecture supplies a first crossing for every odd `n ≥ 5`; the concavity
  conjecture bounds the crossing parameter by `r ≤ 14`; the crossing state
  represents `3r - 2 ≤ 40`, and a finite check shows that all these crossing
  values reach `1`. Even integers reduce to `n / 2`, while `1` and `3` are
  checked directly.

The results of Part I are not an unconditional proof of the Collatz conjecture.
Its contribution is the conditional implication: if **the Concavity Conjecture
for the FR Phase‑Transition Function** and **the conjecture on Limit Truncation
of FR Potential Function x = Q/R** both hold, then the Collatz conjecture
follows. The `Q = 0` boundary and divergent orbits are precisely the two
conjectural inputs in that conditional proof.

## Part II — Second Paper: Layer-Topology Study of Collatz Orbits

- Main objects: the layers `[2^m, 2^(m+1))`, the level-wise residence count,
  and the per-layer inflow and outflow.
- Basic results: one Collatz step always leaves the current layer; for every
  finite prefix starting outside a layer, `p2_visits = p2_inflow = p2_outflow`
  (level-wise flow conservation).
- The main open conjecture of this part is **the Level-wise maximum residence
  count conjecture** (`p2_residenceConjecture`): there is an absolute constant
  `C` such that the maximum residence count `u_m` in layer `m` satisfies
  `u_m ≤ C m`. Here `p2_empiricalBoundFive` only records the empirical
  candidate `C = 5` from the numerical table; the conditional theorem also uses
  the explicit quantitative side condition `559 C < 2^59`.
- Conditional result: assuming the residence bound, the quantitative condition,
  the finite-verification hypothesis `p2_verifiedBelow (2^68)`, and boundedness
  of the orbit, `p2_reaches_one_conditional` proves that the orbit reaches `1`
  in finitely many steps. `p2_reaches_one_conditional_five` is the
  specialization `C = 5`.
- The numerical scan tables, regression plots, Fourier spectrum and exhaustive
  verification below `2^68` are not recomputed in this file. They occur only as
  explicit hypotheses or empirical `Prop`s, never as axioms.
-/

-- Corresponding author of the first paper: Fei Ren, Bureau of Culture, Tourism
-- of Yuecheng District, Shaoxing, China; email: hust_renfei@alumni.hust.edu.cn.
-- Originator of the FR Decoupling-by-Bisection idea: Fuwen Ren, Shaoxing
-- Yangming High School, China; email: 1725806682@qq.com.

module

public import Mathlib

public section

-- ============================================================================
-- PART I · FIRST PAPER: The FR Decoupling-by-Bisection Framework
-- The two open conjectures put forward in this part:
--   * `concavityConjecture` (Conjecture 6.10)
--       the Concavity Conjecture for the FR Phase‑Transition Function
--   * `limitTruncationConjecture` (Conjecture 8.3)
--       the conjecture on Limit Truncation of FR Potential Function x = Q/R
-- Conditional finale of Part I:
--   * `collatzConjecture_of_conjectures` : both conjectures imply
--     `collatzConjecture`.
-- ============================================================================

-- ============================================================================
-- Part I · Paper 1, Section 3: Fundamental definitions and state-transition rules
-- ============================================================================

@[expose]
def collatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

structure FRState where
  Q : Nat
  R : Nat
deriving BEq, Repr

@[expose]
def fr_valid (s : FRState) : Prop := 0 < s.R
@[expose]
def fr_decomp (n : Nat) (s : FRState) : Prop :=
  n = 2 * s.Q + s.R ∧ fr_valid s

@[expose]
def fr_init (n : Nat) (_h_n_odd : n % 2 = 1) : FRState :=
  { Q := (n - 1) / 2, R := 1 }

theorem fr_init_correct (n : Nat) (h_n_odd : n % 2 = 1) :
  fr_decomp n (fr_init n h_n_odd) := by
  constructor
  · simp [fr_init]; omega
  · exact Nat.zero_lt_one

@[expose]
def fr_step_raw (Q R : Nat) : FRState :=
  if R % 2 = 1 then
    { Q := 3 * Q, R := 3 * R + 1 }
  else if Q % 2 = 0 then
    { Q := Q / 2, R := R / 2 }
  else
    { Q := (Q - 1) / 2, R := R / 2 + 1 }

@[expose]
def fr_step (s : FRState) : FRState := fr_step_raw s.Q s.R

theorem fr_step_valid (s : FRState) (h : fr_valid s) : fr_valid (fr_step s) := by
  have hR : 0 < s.R := h
  by_cases hRodd : s.R % 2 = 1
  · rw [fr_step, fr_step_raw, ite_eq_left hRodd]
    simp [fr_valid]
  · by_cases hQeven : s.Q % 2 = 0
    · rw [fr_step, fr_step_raw, ite_eq_right hRodd, ite_eq_left hQeven]
      simp [fr_valid]; omega
    · rw [fr_step, fr_step_raw, ite_eq_right hRodd, ite_eq_right hQeven]
      simp [fr_valid]

theorem fr_equivalence (n : Nat) (s : FRState) (h_decomp : fr_decomp n s) :
  fr_decomp (collatz n) (fr_step s) := by
  rcases h_decomp with ⟨h_eq, h_valid⟩
  have hR : 0 < s.R := h_valid
  by_cases hRodd : s.R % 2 = 1
  · rw [fr_step, fr_step_raw, ite_eq_left hRodd]
    have h_n_odd : n % 2 = 1 := by rw [h_eq]; omega
    have h_collatz : collatz n = 3 * n + 1 := by
      rw [collatz]
      apply ite_eq_right; omega
    rw [h_collatz]
    dsimp only [fr_decomp, fr_valid]
    constructor
    · have h_arith : 3 * n + 1 = 2 * (3 * s.Q) + (3 * s.R + 1) := by rw [h_eq]; omega
      exact h_arith
    · omega
  · have hReven : s.R % 2 = 0 := by omega
    by_cases hQeven : s.Q % 2 = 0
    · rw [fr_step, fr_step_raw, ite_eq_right hRodd, ite_eq_left hQeven]
      have h_n_even : n % 2 = 0 := by rw [h_eq]; omega
      have h_collatz : collatz n = n / 2 := by
        rw [collatz]
        apply ite_eq_left; omega
      rw [h_collatz]
      dsimp only [fr_decomp, fr_valid]
      constructor
      · have h_arith : n / 2 = 2 * (s.Q / 2) + (s.R / 2) := by rw [h_eq]; omega
        exact h_arith
      · omega
    · rw [fr_step, fr_step_raw, ite_eq_right hRodd, ite_eq_right hQeven]
      have h_n_even : n % 2 = 0 := by rw [h_eq]; omega
      have h_collatz : collatz n = n / 2 := by
        rw [collatz]
        apply ite_eq_left; omega
      rw [h_collatz]
      dsimp only [fr_decomp, fr_valid]
      constructor
      · have h_arith : n / 2 = 2 * ((s.Q - 1) / 2) + ((s.R / 2) + 1) := by rw [h_eq]; omega
        exact h_arith
      · omega

/-- Definition 3.5 of the paper: the three possible FR step types. -/
inductive FRStepKind where
  | oddStep
  | oddEvenStep
  | evenEvenStep
deriving DecidableEq, Repr

@[expose]
def fr_step_kind (s : FRState) : FRStepKind :=
  if s.R % 2 = 1 then .oddStep
  else if s.Q % 2 = 0 then .evenEvenStep
  else .oddEvenStep

/-- Definition 3.6: the block difference `D = Q - R`, valued in `ℤ`. -/
@[expose]
def fr_block_diff (s : FRState) : ℤ := (s.Q : ℤ) - (s.R : ℤ)

@[expose]
def fr_iter (s : FRState) (k : Nat) : FRState :=
  Nat.rec s (fun _ ih => fr_step ih) k

@[expose]
def collatz_iter (n : Nat) (k : Nat) : Nat :=
  Nat.rec n (fun _ ih => collatz ih) k

@[simp] theorem fr_iter_zero (s : FRState) : fr_iter s 0 = s := rfl
@[simp] theorem fr_iter_succ (s : FRState) (k : Nat) :
    fr_iter s (k + 1) = fr_step (fr_iter s k) := rfl
@[simp] theorem collatz_iter_zero (n : Nat) : collatz_iter n 0 = n := rfl
@[simp] theorem collatz_iter_succ (n k : Nat) :
    collatz_iter n (k + 1) = collatz (collatz_iter n k) := rfl

theorem fr_iter_equiv (n : Nat) (s : FRState) (h_decomp : fr_decomp n s) (k : Nat) :
  fr_decomp (collatz_iter n k) (fr_iter s k) := by
  induction k with
  | zero =>
    simp [fr_iter, collatz_iter]
    exact h_decomp
  | succ k ih =>
    simp [fr_iter, collatz_iter]
    exact fr_equivalence (collatz_iter n k) (fr_iter s k) ih

/-- Definition 3.9: `s` is a periodic point of period `T`. -/
@[expose]
def fr_is_cycle (s : FRState) (T : Nat) : Prop :=
  0 < T ∧ fr_iter s T = s

/-- Definition 3.9: the paper calls periods with `T > 3` non-trivial. -/
@[expose]
def fr_is_nontrivial_cycle (s : FRState) (T : Nat) : Prop :=
  3 < T ∧ fr_iter s T = s

/-- Definition 3.10: the size `S = Q + R` of a state. -/
@[expose]
def fr_size (s : FRState) : Nat := s.Q + s.R

/-- Definition 3.10: an orbit is bounded if its `Q + R` values are bounded. -/
@[expose]
def fr_bounded (s : FRState) : Prop :=
  ∃ M : Nat, 0 < M ∧ ∀ t : Nat, fr_size (fr_iter s t) ≤ M

/-- Definition 3.10: an orbit is divergent when its `Q + R` values are unbounded. -/
@[expose]
def fr_divergent (s : FRState) : Prop := ¬ fr_bounded s

@[expose]
def n_of (s : FRState) : Nat := 2 * s.Q + s.R

theorem fr_Q_zero_invariant (s : FRState) (h : s.Q = 0) : (fr_step s).Q = 0 := by
  let Q := s.Q
  let R := s.R
  have hQ : Q = 0 := h
  have h_step_def : fr_step s = fr_step_raw Q R := by rfl
  rw [h_step_def, hQ]
  by_cases hRodd : R % 2 = 1
  · rw [fr_step_raw, ite_eq_left hRodd]
  · have hRnotodd : ¬ (R % 2 = 1) := hRodd
    rw [fr_step_raw, ite_eq_right hRnotodd]
    have h0mod2 : (0 % 2 = 0) := by simp
    rw [ite_eq_left h0mod2]

theorem fr_Q_zero_iter_invariant (s : FRState) (k : Nat) (h : (fr_iter s k).Q = 0) :
  ∀ m : Nat, (fr_iter s (k + m)).Q = 0 := by
  intro m
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have h_add : k + (m + 1) = (k + m) + 1 := by omega
    have h1 : fr_iter s ((k + m) + 1) = fr_step (fr_iter s (k + m)) := by simp [fr_iter]
    have goal : (fr_iter s (k + (m + 1))).Q = 0 := by
      rw [h_add, h1]
      exact fr_Q_zero_invariant (fr_iter s (k + m)) ih
    exact goal

theorem fr_decomp_bounds (n : Nat) (s : FRState) (h : fr_decomp n s) :
  s.Q ≤ n ∧ s.R ≤ n := by
  rcases h with ⟨h_eq, _⟩
  have h1 : n = 2 * s.Q + s.R := h_eq
  have hq : s.Q ≤ n := by omega
  have hr : s.R ≤ n := by omega
  exact ⟨hq, hr⟩

-- ============================================================================
-- Supporting lemma: validity R > 0 is preserved along every FR orbit.
theorem fr_iter_valid (s : FRState) (h : fr_valid s) :
  ∀ k : Nat, fr_valid (fr_iter s k) := by
  intro k
  induction k with
  | zero => simpa [fr_iter] using h
  | succ k ih =>
    simp [fr_iter]
    exact fr_step_valid (fr_iter s k) ih


-- Part I · Paper 1, Section 4: The FR base Lyapunov potential x and its properties
-- ============================================================================

/-- The FR coordinate `x = Q / R`, viewed as a real number. -/
@[expose]
noncomputable def fr_x (s : FRState) : ℝ :=
  (s.Q : ℝ) / (s.R : ℝ)

@[simp] theorem fr_x_of_Q_zero (s : FRState) (hQ : s.Q = 0) :
    fr_x s = 0 := by
  simp [fr_x, hQ]
/-- Under `R > 0`, `x = Q / R` is zero exactly when `Q = 0`. -/
theorem fr_x_eq_zero_iff (s : FRState) (hR : 0 < s.R) :
    fr_x s = 0 ↔ s.Q = 0 := by
  rw [fr_x]
  have hRreal : (s.R : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hR)
  constructor
  · intro h
    have hQcast : (s.Q : ℝ) = 0 := by
      exact (div_eq_zero_iff.mp h).resolve_right hRreal
    exact_mod_cast hQcast
  · intro hQ
    simp [hQ]
/-- Theorem 4.3 of the paper: `x = Q / R` is non-increasing at every FR step
for every valid state (`R > 0`, and `Q ≥ 0` automatically). -/
theorem fr_x_step_noninc (Q R : Nat) (hR : 0 < R) :
    fr_x (fr_step_raw Q R) ≤ fr_x ⟨Q, R⟩ := by
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hQnonneg : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  by_cases hRodd : R % 2 = 1
  · have hstep : fr_step_raw Q R = ⟨3 * Q, 3 * R + 1⟩ := by
      rw [fr_step_raw, ite_eq_left hRodd]
    rw [hstep]
    simp only [fr_x]
    push_cast
    field_simp
    nlinarith
  · by_cases hQeven : Q % 2 = 0
    · let q := Q / 2
      let r := R / 2
      have hQeq : Q = 2 * q := by dsimp [q]; omega
      have hReq : R = 2 * r := by dsimp [r]; omega
      have hrpos : 0 < r := by omega
      have hstep : fr_step_raw Q R = ⟨q, r⟩ := by
        dsimp [q, r]
        rw [fr_step_raw, ite_eq_right hRodd, ite_eq_left hQeven]
      rw [hstep, hQeq, hReq]
      have hrreal : (0 : ℝ) < r := by exact_mod_cast hrpos
      simp only [fr_x]
      push_cast
      field_simp
      exact le_rfl
    · let q := (Q - 1) / 2
      let r := R / 2
      have hQeq : Q = 2 * q + 1 := by dsimp [q]; omega
      have hReq : R = 2 * r := by dsimp [r]; omega
      have hrpos : 0 < r := by omega
      have hstep : fr_step_raw Q R = ⟨q, r + 1⟩ := by
        dsimp [q, r]
        rw [fr_step_raw, ite_eq_right hRodd, ite_eq_right hQeven]
      rw [hstep, hQeq, hReq]
      have hrreal : (0 : ℝ) < r := by exact_mod_cast hrpos
      have hqnonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      simp only [fr_x]
      push_cast
      field_simp
      nlinarith

/-- State-level form of Theorem 4.3. -/
theorem fr_x_fr_step_noninc (s : FRState) (hR : 0 < s.R) :
    fr_x (fr_step s) ≤ fr_x s := by
  simpa [fr_step] using fr_x_step_noninc s.Q s.R hR

-- Strict decrease in the odd-R, positive-Q branch.
theorem fr_x_step_lt_of_Rodd (Q R : Nat) (hR : 0 < R)
    (hRodd : R % 2 = 1) (hQpos : 0 < Q) :
    fr_x (fr_step_raw Q R) < fr_x ⟨Q, R⟩ := by
  have hstep : fr_step_raw Q R = ⟨3 * Q, 3 * R + 1⟩ := by
    rw [fr_step_raw, ite_eq_left hRodd]
  rw [hstep]
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  simp only [fr_x]
  push_cast
  field_simp
  nlinarith

-- Equality in the even-even branch.
theorem fr_x_step_eq_of_Reven_Qeven (Q R : Nat) (hR : 0 < R)
    (hRodd : R % 2 ≠ 1) (hQeven : Q % 2 = 0) :
    fr_x (fr_step_raw Q R) = fr_x ⟨Q, R⟩ := by
  let q := Q / 2
  let r := R / 2
  have hQeq : Q = 2 * q := by dsimp [q]; omega
  have hReq : R = 2 * r := by dsimp [r]; omega
  have hrpos : 0 < r := by omega
  have hstep : fr_step_raw Q R = ⟨q, r⟩ := by
    dsimp [q, r]
    rw [fr_step_raw, ite_eq_right hRodd, ite_eq_left hQeven]
  rw [hstep, hQeq, hReq]
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hrpos
  simp only [fr_x]
  push_cast
  field_simp

-- Strict decrease in the even-R, odd-Q branch.
theorem fr_x_step_lt_of_Reven_Qodd (Q R : Nat) (hR : 0 < R)
    (hRodd : R % 2 ≠ 1) (hQeven : Q % 2 ≠ 0) :
    fr_x (fr_step_raw Q R) < fr_x ⟨Q, R⟩ := by
  let q := (Q - 1) / 2
  let r := R / 2
  have hQeq : Q = 2 * q + 1 := by dsimp [q]; omega
  have hReq : R = 2 * r := by dsimp [r]; omega
  have hrpos : 0 < r := by omega
  have hstep : fr_step_raw Q R = ⟨q, r + 1⟩ := by
    dsimp [q, r]
    rw [fr_step_raw, ite_eq_right hRodd, ite_eq_right hQeven]
  rw [hstep, hQeq, hReq]
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hqnonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  simp only [fr_x]
  push_cast
  field_simp
  nlinarith

-- Theorem 4.3: the exact equality characterization at a raw step.
theorem fr_x_step_eq_iff (Q R : Nat) (hR : 0 < R) :
    fr_x (fr_step_raw Q R) = fr_x ⟨Q, R⟩ ↔
      Q = 0 ∨ (R % 2 = 0 ∧ Q % 2 = 0) := by
  by_cases hRodd : R % 2 = 1
  · constructor
    · intro heq
      by_cases hQ : Q = 0
      · exact Or.inl hQ
      · exfalso
        have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ
        have hlt := fr_x_step_lt_of_Rodd Q R hR hRodd hQpos
        linarith
    · intro h
      rcases h with hQ | hbad
      · subst hQ
        rw [fr_step_raw, ite_eq_left hRodd]
        simp [fr_x]
      · omega
  · have hReven : R % 2 = 0 := by omega
    by_cases hQeven : Q % 2 = 0
    · have heq := fr_x_step_eq_of_Reven_Qeven Q R hR hRodd hQeven
      rw [heq]
      constructor
      · intro _; exact Or.inr ⟨hReven, hQeven⟩
      · intro _; rfl
    · constructor
      · intro heq
        exfalso
        have hlt := fr_x_step_lt_of_Reven_Qodd Q R hR hRodd hQeven
        linarith
      · intro h
        rcases h with hQ | hbad
        · subst hQ
          omega
        · exact absurd hbad.2 hQeven

-- Theorem 4.3, combined statement: non-increase together with the exact
-- equality characterization.  The non-increase half is `fr_x_step_noninc`
-- proved earlier in this file.
theorem fr_x_step_noninc_and_eq_iff (Q R : Nat) (hR : 0 < R) :
    fr_x (fr_step_raw Q R) ≤ fr_x ⟨Q, R⟩ ∧
      (fr_x (fr_step_raw Q R) = fr_x ⟨Q, R⟩ ↔
        Q = 0 ∨ (R % 2 = 0 ∧ Q % 2 = 0)) :=
  ⟨fr_x_step_noninc Q R hR, fr_x_step_eq_iff Q R hR⟩

-- State-level equality wrapper of Theorem 4.3.
theorem fr_x_fr_step_eq_iff (s : FRState) (hR : 0 < s.R) :
    fr_x (fr_step s) = fr_x s ↔
      s.Q = 0 ∨ (s.R % 2 = 0 ∧ s.Q % 2 = 0) := by
  simpa [fr_step] using fr_x_step_eq_iff s.Q s.R hR
-- Corollary 4.4: monotone convergence of x along the orbit to a finite
-- nonnegative limit.
theorem fr_x_tendsto_limit (s : FRState) (hR : 0 < s.R) :
    ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun t : Nat => fr_x (fr_iter s t)) Filter.atTop (nhds L) := by
  have hanti : Antitone (fun t : Nat => fr_x (fr_iter s t)) := by
    apply antitone_nat_of_succ_le
    intro t
    change fr_x (fr_step (fr_iter s t)) ≤ fr_x (fr_iter s t)
    exact fr_x_fr_step_noninc (fr_iter s t) (fr_iter_valid s hR t)
  have hnonneg : ∀ t : Nat, (0 : ℝ) ≤ fr_x (fr_iter s t) := by
    intro t
    simp only [fr_x]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hbdd : BddBelow (Set.range (fun t : Nat => fr_x (fr_iter s t))) := by
    refine ⟨0, ?_⟩
    rintro y ⟨t, rfl⟩
    exact hnonneg t
  refine ⟨⨅ t : Nat, fr_x (fr_iter s t), ?_, ?_⟩
  · exact le_ciInf hnonneg
  · exact tendsto_atTop_ciInf hanti hbdd
/-- Definition 4.5: discrete relative rate of change `V_Q` (for `Q ≠ 0`). -/
@[expose]
noncomputable def fr_vq (s : FRState) : ℝ :=
  ((fr_step s).Q : ℝ) / (s.Q : ℝ) - 1

/-- Definition 4.5: discrete relative rate of change `V_R` (for `R ≠ 0`). -/
@[expose]
noncomputable def fr_vr (s : FRState) : ℝ :=
  ((fr_step s).R : ℝ) / (s.R : ℝ) - 1
-- Theorem 4.6: V_Q ≤ V_R for Q ≠ 0, R ≠ 0, R > 0.
theorem fr_vq_le_fr_vr (s : FRState) (hQ : s.Q ≠ 0) (_hR : s.R ≠ 0)
    (hRpos : 0 < s.R) : fr_vq s ≤ fr_vr s := by
  have hQpos : 0 < s.Q := Nat.pos_of_ne_zero hQ
  have hstepR : 0 < (fr_step s).R := fr_step_valid s hRpos
  have hx := fr_x_fr_step_noninc s hRpos
  have hQreal : (0 : ℝ) < (s.Q : ℝ) := by exact_mod_cast hQpos
  have hRreal : (0 : ℝ) < (s.R : ℝ) := by exact_mod_cast hRpos
  have hstepRreal : (0 : ℝ) < ((fr_step s).R : ℝ) := by exact_mod_cast hstepR
  simp only [fr_x] at hx
  have hcross : ((fr_step s).Q : ℝ) * (s.R : ℝ) ≤ (s.Q : ℝ) * ((fr_step s).R : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hx hRreal.le
    field_simp at h1
    linarith
  rw [fr_vq, fr_vr]
  have hratio : ((fr_step s).Q : ℝ) / (s.Q : ℝ) ≤ ((fr_step s).R : ℝ) / (s.R : ℝ) := by
    rw [div_le_div_iff₀ hQreal hRreal]
    linarith
  linarith
/-- Theorem 4.8, odd-R branch: if the odd step is taken, then
`x - x' = x / (3R + 1)`. -/
theorem fr_x_decrement_odd (Q R : Nat) (hR : 0 < R) :
    fr_x ⟨Q, R⟩ - fr_x ⟨3 * Q, 3 * R + 1⟩ =
      fr_x ⟨Q, R⟩ / (3 * (R : ℝ) + 1) := by
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  simp only [fr_x]
  push_cast
  field_simp
  ring

/-- Theorem 4.8, even-R/odd-Q branch, written with `Q = 2q + 1`, `R = 2r`.
The successor is `(q, r + 1)` and the decrement is `(2x + 1)/(R + 2)`. -/
theorem fr_x_decrement_even_odd (q r : Nat) (hr : 0 < r) :
    fr_x ⟨2 * q + 1, 2 * r⟩ - fr_x ⟨q, r + 1⟩ =
      (2 * fr_x ⟨2 * q + 1, 2 * r⟩ + 1) / (2 * (r : ℝ) + 2) := by
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [fr_x]
  push_cast
  field_simp
  ring

/-- Theorem 4.8, even-even branch: with `Q = 2q, R = 2r`, the successor is
`(q, r)` and the potential is unchanged. -/
theorem fr_x_decrement_even_even (q r : Nat) (hr : 0 < r) :
    fr_x ⟨2 * q, 2 * r⟩ - fr_x ⟨q, r⟩ = 0 := by
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [fr_x]
  push_cast
  field_simp
  ring

-- ============================================================================
-- Part I · Paper 1, Section 5: Non-existence of non-trivial cycles for Q > 0; enhanced potentials
-- ============================================================================

/--
The pigeonhole principle for FR states with a fixed decomposition `n = 2Q + R`,
`R > 0`. In every state the coordinate `Q` is less than `n + 1`, so the infinite
sequence `f` must have two distinct indices with the same state. If the order
comes from the iteration index, this gives a repetition and hence a cycle.
-/
theorem pigeonhole (n : Nat) (f : Nat → FRState)
  (h : ∀ k : Nat, fr_decomp n (f k)) :
  ∃ k m : Nat, k < m ∧ f k = f m := by
  let g : Nat → Fin (n + 1) := fun k =>
    ⟨(f k).Q, by
      have hk := h k
      rcases hk with ⟨hdecomp, hvalid⟩
      dsimp [fr_valid] at hvalid
      omega⟩
  obtain ⟨k, m, hne, hkm⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hq : (f k).Q = (f m).Q := congrArg Fin.val hkm
  have hk := h k
  have hm := h m
  rcases hk with ⟨hk_eq, hk_pos⟩
  rcases hm with ⟨hm_eq, hm_pos⟩
  dsimp [fr_valid] at hk_pos hm_pos
  have hr : (f k).R = (f m).R := by omega
  have hf : f k = f m := by
    rcases hkstate : f k with ⟨qk, rk⟩
    rcases hmstate : f m with ⟨qm, rm⟩
    have hq' : qk = qm := by simpa [hkstate, hmstate] using hq
    have hr' : rk = rm := by simpa [hkstate, hmstate] using hr
    rw [hq', hr']
  by_cases hlt : k < m
  · exact ⟨k, m, hlt, hf⟩
  · have hgt : m < k := by omega
    exact ⟨m, k, hgt, hf.symm⟩

/--
Repeated-state result under the **much stronger** hypothesis that the
decomposition parameter `n_of (fr_iter s k)` is constant along the orbit.
This is only a finite-box argument for a fixed `n`; it is NOT the bridge from
`fr_bounded`.  For a bounded orbit use `bounded_has_repeat` below instead.
-/
theorem pigeonhole_has_repeat (s : FRState) (h_valid : fr_valid s)
  (h_n_const : ∀ k : Nat, n_of (fr_iter s k) = n_of s) :
  ∃ k m : Nat, k < m ∧ fr_iter s k = fr_iter s m := by
  let n := n_of s
  let f : Nat → FRState := fr_iter s
  have h1 : ∀ k : Nat, fr_decomp n (f k) := by
    intro k
    have h_eq : n_of (f k) = n := h_n_const k
    have h_valid_k : fr_valid (f k) := fr_iter_valid s h_valid k
    have h_eq' : n = 2 * (f k).Q + (f k).R := by
      dsimp [n_of] at h_eq
      exact Eq.symm h_eq
    exact ⟨h_eq', h_valid_k⟩
  exact pigeonhole n f h1

/--
Correct finite-state pigeonhole bridge for bounded orbits:
if `fr_bounded s`, then the infinite FR orbit of `s` has two equal states at
strictly increasing times.  No constancy of `n_of` is required; boundedness
of `fr_size = Q + R` bounds both coordinates `Q` and `R` by the same `M`.
-/
theorem bounded_has_repeat (s : FRState) (h_bdd : fr_bounded s) :
    ∃ k m : Nat, k < m ∧ fr_iter s k = fr_iter s m := by
  rcases h_bdd with ⟨M, hMpos, hM⟩
  let f : Nat → FRState := fr_iter s
  have hfQ : ∀ k : Nat, (f k).Q ≤ M := by
    intro k
    have h := hM k
    change fr_size (f k) ≤ M at h
    simp [fr_size] at h
    omega
  have hfR : ∀ k : Nat, (f k).R ≤ M := by
    intro k
    have h := hM k
    change fr_size (f k) ≤ M at h
    simp [fr_size] at h
    omega
  let g : Nat → Fin (M + 1) × Fin (M + 1) := fun k =>
    (⟨(f k).Q, Nat.lt_succ_of_le (hfQ k)⟩,
     ⟨(f k).R, Nat.lt_succ_of_le (hfR k)⟩)
  obtain ⟨k, m, hne, hkm⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hQ : (f k).Q = (f m).Q :=
    congrArg (fun p : Fin (M + 1) × Fin (M + 1) => p.1.val) hkm
  have hR : (f k).R = (f m).R :=
    congrArg (fun p : Fin (M + 1) × Fin (M + 1) => p.2.val) hkm
  have hf : f k = f m := by
    rcases hk : f k with ⟨qk, rk⟩
    rcases hm : f m with ⟨qm, rm⟩
    have hq' : qk = qm := by simpa [hk, hm] using hQ
    have hr' : rk = rm := by simpa [hk, hm] using hR
    rw [hq', hr']
  by_cases hlt : k < m
  · exact ⟨k, m, hlt, hf⟩
  · have hgt : m < k := by omega
    exact ⟨m, k, hgt, hf.symm⟩

theorem fr_iter_add (s : FRState) (a b : Nat) :
  fr_iter s (a + b) = fr_iter (fr_iter s a) b := by
  induction b with
  | zero =>
    simp [fr_iter]
  | succ b ih =>
    rw [show a + (b + 1) = a + b + 1 by omega]
    simp [ih]

theorem repeat_implies_cycle (s : FRState) (k m : Nat)
  (hkm : k < m) (heq : fr_iter s k = fr_iter s m) :
  ∃ t : Nat, t > 0 ∧ fr_iter (fr_iter s k) t = fr_iter s k := by
  let t := m - k
  have ht_pos : t > 0 := by omega
  have h_sum : k + t = m := by omega
  have h_add : fr_iter s (k + t) = fr_iter (fr_iter s k) t := fr_iter_add s k t
  have h2 : fr_iter s m = fr_iter (fr_iter s k) t := by
    rw [h_sum] at h_add
    exact h_add
  have h_goal : fr_iter (fr_iter s k) t = fr_iter s k := by
    rw [← h2, heq]
  exact ⟨t, ht_pos, h_goal⟩

/-- A bounded orbit repeats and therefore yields a genuine positive-length
cycle starting at some later state `fr_iter s k`. -/
theorem bounded_repeat_gives_cycle (s : FRState) (h_bdd : fr_bounded s) :
    ∃ k t : Nat, 0 < t ∧ fr_iter (fr_iter s k) t = fr_iter s k := by
  obtain ⟨k, m, hkm, heq⟩ := bounded_has_repeat s h_bdd
  obtain ⟨t, htpos, hcycle⟩ := repeat_implies_cycle s k m hkm heq
  exact ⟨k, t, htpos, hcycle⟩

theorem n_of_fr_step (s : FRState) (n : Nat) (h : fr_decomp n s) :
  n_of (fr_step s) = collatz n := by
  have h' := fr_equivalence n s h
  rcases h' with ⟨h_eq, _⟩
  have h_def : n_of (fr_step s) = 2 * (fr_step s).Q + (fr_step s).R := by
    dsimp [n_of]
  rw [h_def]
  exact Eq.symm h_eq

theorem n_of_fr_iter (s : FRState) (n : Nat) (h : fr_decomp n s) (k : Nat) :
  n_of (fr_iter s k) = collatz_iter n k := by
  induction k with
  | zero =>
    simp [fr_iter, collatz_iter]
    rcases h with ⟨h_eq, _⟩
    have h_def : n_of s = 2 * s.Q + s.R := by rfl
    have h_link : 2 * s.Q + s.R = n := Eq.symm h_eq
    calc
      n_of s = 2 * s.Q + s.R := h_def
      _ = n := h_link
  | succ k ih =>
    have h_step_eq : fr_iter s (k + 1) = fr_step (fr_iter s k) := by
      simp [fr_iter]
    have h_decomp_k : fr_decomp (collatz_iter n k) (fr_iter s k) :=
      fr_iter_equiv n s h k
    have h2 : n_of (fr_step (fr_iter s k)) = collatz (collatz_iter n k) :=
      n_of_fr_step (fr_iter s k) (collatz_iter n k) h_decomp_k
    have h_goal : n_of (fr_iter s (k + 1)) = collatz (collatz_iter n k) := by
      rw [h_step_eq]
      exact h2
    simpa [collatz_iter] using h_goal

theorem fr_cycle_implies_collatz_cycle (s : FRState) (n : Nat) (h : fr_decomp n s)
  (t : Nat) (_ht_pos : t > 0) (h_cycle : fr_iter s t = s) :
  collatz_iter n t = n := by
  have h_main : n_of (fr_iter s t) = collatz_iter n t := n_of_fr_iter s n h t
  rw [h_cycle] at h_main
  have h_s : n_of s = n := by
    rcases h with ⟨h_eq, _⟩
    have h_def : n_of s = 2 * s.Q + s.R := by rfl
    have h_link : 2 * s.Q + s.R = n := Eq.symm h_eq
    calc
      n_of s = 2 * s.Q + s.R := h_def
      _ = n := h_link
  rw [h_s] at h_main
  exact Eq.symm h_main

theorem collatz_iter_add (n : Nat) (a b : Nat) :
  collatz_iter n (a + b) = collatz_iter (collatz_iter n a) b := by
  induction b with
  | zero =>
    simp [collatz_iter]
  | succ b ih =>
    rw [show a + (b + 1) = a + b + 1 by omega]
    simp [ih]

theorem repeat_state_gives_collatz_cycle (s : FRState) (n : Nat) (_h_valid : fr_valid s)
  (h : fr_decomp n s) :
  (∃ k m : Nat, k < m ∧ fr_iter s k = fr_iter s m) →
  (∃ x t : Nat, t > 0 ∧ collatz_iter x t = x) := by
  intro h_repeat
  rcases h_repeat with ⟨k, m, hkm, heq⟩
  have h_cycle : ∃ t' : Nat, t' > 0 ∧ fr_iter (fr_iter s k) t' = fr_iter s k :=
    repeat_implies_cycle s k m hkm heq
  rcases h_cycle with ⟨t', ht'_pos, h_t_cycle⟩
  let s0 := fr_iter s k
  let x := collatz_iter n k
  have h_decomp_s0 : fr_decomp x s0 := fr_iter_equiv n s h k
  have h_coll_cycle : collatz_iter x t' = x :=
    fr_cycle_implies_collatz_cycle s0 x h_decomp_s0 t' ht'_pos h_t_cycle
  exact ⟨x, t', ht'_pos, h_coll_cycle⟩

@[expose]
def frac_lt (Q₁ R₁ Q₂ R₂ : Nat) (_hR₁ : 0 < R₁) (_hR₂ : 0 < R₂) : Prop :=
  Q₁ * R₂ < Q₂ * R₁

@[expose]
def frac_eq (Q₁ R₁ Q₂ R₂ : Nat) (_hR₁ : 0 < R₁) (_hR₂ : 0 < R₂) : Prop :=
  Q₁ * R₂ = Q₂ * R₁

theorem fr_step_raw_Q0 (R : Nat) : (fr_step_raw 0 R).Q = 0 := by
  by_cases hRodd : R % 2 = 1
  · rw [fr_step_raw, ite_eq_left hRodd]
  · rw [fr_step_raw, ite_eq_right hRodd]; rfl

theorem even_has_double (n : Nat) : n % 2 = 0 → ∃ k : Nat, n = 2 * k := by
  intro h
  refine ⟨n / 2, ?_⟩
  omega

theorem case_tree (Q R : Nat) (hR : 0 < R) :
  (Q = 0 → frac_eq (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R
    (fr_step_valid ⟨Q, R⟩ hR) hR) ∧
  (0 < Q →
    ( (R % 2 = 1 → frac_lt (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R
        (fr_step_valid ⟨Q, R⟩ hR) hR)
    ∧ (R % 2 = 0 →
        ( (Q % 2 = 0 → frac_eq (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R
            (fr_step_valid ⟨Q, R⟩ hR) hR)
        ∧ (¬ (Q % 2 = 0) → frac_lt (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R
            (fr_step_valid ⟨Q, R⟩ hR) hR) )
      )
    )
  ) := by
  constructor

  -- first case: Q = 0
  · intro hQ0
    have h1 : (fr_step_raw Q R).Q = 0 := by
      rw [hQ0]
      exact fr_step_raw_Q0 R

    dsimp [frac_eq]
    rw [h1, hQ0]

    have hA : 0 * R = 0 := Nat.zero_mul R
    have hB : 0 * (fr_step_raw 0 R).R = 0 := Nat.zero_mul ((fr_step_raw 0 R).R)
    rw [hA, hB]

  -- second case: Q > 0
  · intro hQpos
    constructor

    -- branch 2.1: R % 2 = 1  (R odd)
    · intro hRodd
      have hS : (fr_step_raw Q R).Q = 3 * Q := by
        rw [fr_step_raw, ite_eq_left hRodd]
      have hT : (fr_step_raw Q R).R = 3 * R + 1 := by
        rw [fr_step_raw, ite_eq_left hRodd]

      dsimp [frac_lt]
      rw [hS, hT]

      have h_eqA : (3 * Q) * R = 3 * (Q * R) := Nat.mul_assoc 3 Q R
      have h_eqB : Q * (3 * R) = (Q * 3) * R := Eq.symm (Nat.mul_assoc Q 3 R)
      have h_eqB2 : Q * 3 = 3 * Q := Nat.mul_comm Q 3
      have h_eqB3 : (Q * 3) * R = (3 * Q) * R := by rw [h_eqB2]
      have h_eqB4 : Q * (3 * R) = 3 * (Q * R) := by
        rw [h_eqB, h_eqB3, h_eqA]

      have h_eqC : Q * (3 * R + 1) = Q * (3 * R) + Q * 1 := Nat.mul_add Q (3 * R) 1
      have h_eqD : Q * 1 = Q := by simp
      have h_final : Q * (3 * R + 1) = 3 * (Q * R) + Q := by
        rw [h_eqC, h_eqD, h_eqB4]

      rw [h_eqA, h_final]
      apply Nat.lt_add_of_pos_right
      exact hQpos

    -- branch 2.2: R % 2 = 0  (R even)
    · intro hReven
      have hNotRodd : ¬ (R % 2 = 1) := by
        intro h
        rw [hReven] at h
        omega

      constructor

      -- subbranch 2.2.1: Q % 2 = 0 (Q even, R even)
      · intro hQeven
        have hS : (fr_step_raw Q R).Q = Q / 2 := by
          rw [fr_step_raw, ite_eq_right hNotRodd, ite_eq_left hQeven]
        have hT : (fr_step_raw Q R).R = R / 2 := by
          rw [fr_step_raw, ite_eq_right hNotRodd, ite_eq_left hQeven]

        dsimp [frac_eq]
        rw [hS, hT]

        have hQdouble : ∃ k, Q = 2 * k := even_has_double Q hQeven
        have hRdouble : ∃ m, R = 2 * m := even_has_double R hReven
        rcases hQdouble with ⟨k, hk⟩
        rcases hRdouble with ⟨m, hm⟩

        rw [hk, hm]
        simp [Nat.mul_comm, Nat.mul_left_comm]

      -- subbranch 2.2.2: Q % 2 = 0 (Q odd, R even)
      · intro hNotQeven
        have hS : (fr_step_raw Q R).Q = (Q - 1) / 2 := by
          rw [fr_step_raw, ite_eq_right hNotRodd, ite_eq_right hNotQeven]
        have hT : (fr_step_raw Q R).R = R / 2 + 1 := by
          rw [fr_step_raw, ite_eq_right hNotRodd, ite_eq_right hNotQeven]

        dsimp [frac_lt]
        rw [hS, hT]

        have hRdouble : ∃ m, R = 2 * m := even_has_double R hReven
        rcases hRdouble with ⟨m, hm⟩
        have hm_pos : 0 < m := by
          have hRpos : 0 < R := hR
          rw [hm] at hRpos
          omega

        have hQodd : Q % 2 = 1 := by omega
        have hq : ∃ t, Q = 2 * t + 1 := by
          refine ⟨Q / 2, ?_⟩
          omega
        rcases hq with ⟨t, ht⟩

        have hL : ((2 * t + 1 - 1) / 2) = t := by omega
        have hRdiv : (2 * m) / 2 = m := by omega

        have h_eq1 : (2 * t + 1) * (m + 1) = 2 * t * (m + 1) + 1 * (m + 1) := by
          simp [Nat.add_mul]
        have h_eq2 : 2 * t * (m + 1) + 1 * (m + 1) = 2 * t * m + 2 * t + (m + 1) := by
          simp [Nat.mul_add, Nat.add_assoc]
        have h_eq3 : 2 * t * m + 2 * t + (m + 1) = 2 * t * m + 2 * t + m + 1 := by
          simp [Nat.add_assoc]
        have h_eq4 : 2 * t * m + (2 * t + m + 1) = 2 * t * m + 2 * t + m + 1 := by
          simp [Nat.add_assoc]

        have h_main : 2 * t * m < (2 * t + 1) * (m + 1) := by
          calc
            2 * t * m
              < 2 * t * m + (2 * t + m + 1) := by omega
            _ = 2 * t * m + 2 * t + m + 1 := h_eq4
            _ = (2 * t + 1) * (m + 1) := by
              rw [←h_eq3, ←h_eq2, ←h_eq1]

        have h_comm : t * (2 * m) = 2 * t * m := by
          calc
            t * (2 * m)
              = t * 2 * m := by simp [Nat.mul_assoc]
            _ = 2 * t * m := by simp [Nat.mul_comm t 2]

        rw [ht, hm, hL, hRdiv, h_comm]
        exact h_main

-- These theorems state the standard order properties of the fractional
-- comparison `frac_eq` and `frac_lt`. They follow from the cross-multiplication
-- definitions and the positivity of the denominators.

theorem frac_lt_not_eq
  (q1 r1 q2 r2 : Nat)
  (hr1 : 0 < r1) (hr2 : 0 < r2)
  (hlt : frac_lt q1 r1 q2 r2 hr1 hr2)
  (heq : frac_eq q1 r1 q2 r2 hr1 hr2) : False := by
  dsimp [frac_lt, frac_eq] at hlt heq
  omega

theorem frac_trans_eq_eq
  (q1 r1 q2 r2 q3 r3 : Nat)
  (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
  (h1 : frac_eq q1 r1 q2 r2 hr1 hr2)
  (h2 : frac_eq q2 r2 q3 r3 hr2 hr3) :
  frac_eq q1 r1 q3 r3 hr1 hr3 := by
  dsimp [frac_eq] at h1 h2 ⊢
  nlinarith

theorem frac_trans_lt
  (q1 r1 q2 r2 q3 r3 : Nat)
  (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
  (h1 : frac_lt q1 r1 q2 r2 hr1 hr2)
  (h2 : frac_lt q2 r2 q3 r3 hr2 hr3) :
  frac_lt q1 r1 q3 r3 hr1 hr3 := by
  dsimp [frac_lt] at h1 h2 ⊢
  nlinarith

theorem frac_trans_lt_eq
  (q1 r1 q2 r2 q3 r3 : Nat)
  (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
  (h1 : frac_lt q1 r1 q2 r2 hr1 hr2)
  (h2 : frac_eq q2 r2 q3 r3 hr2 hr3) :
  frac_lt q1 r1 q3 r3 hr1 hr3 := by
  dsimp [frac_lt, frac_eq] at h1 h2 ⊢
  nlinarith

theorem frac_trans_eq_lt
  (q1 r1 q2 r2 q3 r3 : Nat)
  (hr1 : 0 < r1) (hr2 : 0 < r2) (hr3 : 0 < r3)
  (h1 : frac_eq q1 r1 q2 r2 hr1 hr2)
  (h2 : frac_lt q2 r2 q3 r3 hr2 hr3) :
  frac_lt q1 r1 q3 r3 hr1 hr3 := by
  dsimp [frac_lt, frac_eq] at h1 h2 ⊢
  nlinarith

theorem frac_eq_refl
  (q r : Nat)
  (hr : 0 < r) :
  frac_eq q r q r hr hr := by
  rfl

-- The FR transition preserves the positivity of R.
theorem step_R_pos (Q R : Nat) (hRpos : 0 < R) :
  0 < (fr_step_raw Q R).R := by
  simpa [fr_valid, fr_step] using fr_step_valid ⟨Q, R⟩ hRpos

theorem step_nonincreasing
  (Q R : Nat)
  (hQpos : 0 < Q)
  (hRpos : 0 < R)
  (hstepRpos : 0 < (fr_step_raw Q R).R) :
  (frac_lt (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R hstepRpos hRpos)
  ∨ (frac_eq (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R hstepRpos hRpos) := by
  have h_ct := case_tree Q R hRpos
  have h_main : (R % 2 = 1 → frac_lt (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R hstepRpos hRpos)
    ∧ (R % 2 = 0 → ((Q % 2 = 0 → frac_eq (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R hstepRpos hRpos)
        ∧ (¬ (Q % 2 = 0) → frac_lt (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R hstepRpos hRpos)))
    := h_ct.2 hQpos
  by_cases hRodd : R % 2 = 1
  · left
    exact h_main.1 hRodd
  · have hReven : R % 2 = 0 := by omega
    have h_even_branch := h_main.2 hReven
    by_cases hQeven : Q % 2 = 0
    · right
      exact h_even_branch.1 hQeven
    · left
      exact h_even_branch.2 hQeven

theorem step_strictly_decreasing_on_eq_case
  (Q R : Nat)
  (hQpos : 0 < Q)
  (hRpos : 0 < R)
  (hstepRpos : 0 < (fr_step_raw Q R).R)
  (h_eq : frac_eq (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R hstepRpos hRpos) :
  (fr_step_raw Q R).Q < Q := by
  have h_ct := case_tree Q R hRpos
  have h_main : (R % 2 = 1 → frac_lt (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R hstepRpos hRpos)
    ∧ (R % 2 = 0 → ((Q % 2 = 0 → frac_eq (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R hstepRpos hRpos)
        ∧ (¬ (Q % 2 = 0) → frac_lt (fr_step_raw Q R).Q (fr_step_raw Q R).R Q R hstepRpos hRpos)))
    := h_ct.2 hQpos
  by_cases hRodd : R % 2 = 1
  · have h_lt := h_main.1 hRodd
    have h_contra : False := frac_lt_not_eq _ _ _ _ hstepRpos hRpos h_lt h_eq
    exfalso
    exact h_contra
  · have hReven : R % 2 = 0 := by omega
    have h_even_branch := h_main.2 hReven
    by_cases hQeven : Q % 2 = 0
    · have hS : (fr_step_raw Q R).Q = Q / 2 := by
        rw [fr_step_raw, ite_eq_right hRodd, ite_eq_left hQeven]
      rw [hS]
      omega
    · have h_lt := h_even_branch.2 hQeven
      have h_contra : False := frac_lt_not_eq _ _ _ _ hstepRpos hRpos h_lt h_eq
      exfalso
      exact h_contra

theorem orbit_noninc
  (f : Nat → FRState)
  (hstep : ∀ i, f (i + 1) = fr_step_raw (f i).Q (f i).R)
  (hstepRpos : ∀ q r : Nat, 0 < r → 0 < (fr_step_raw q r).R)
  (hall_pos : ∀ i, (f i).Q > 0 ∧ (f i).R > 0) :
  ∀ n : Nat,
    (frac_lt (f n).Q (f n).R (f 0).Q (f 0).R (hall_pos n).2 (hall_pos 0).2)
    ∨ (frac_eq (f n).Q (f n).R (f 0).Q (f 0).R (hall_pos n).2 (hall_pos 0).2) := by
  intro n
  induction n with
  | zero =>
    right
    exact frac_eq_refl (f 0).Q (f 0).R (hall_pos 0).2
  | succ n ih =>
    let s_n := f n
    let s_n1 := f (n + 1)
    have h_eq : s_n1 = fr_step_raw s_n.Q s_n.R := hstep n
    have hpos_n : 0 < s_n.Q ∧ 0 < s_n.R := hall_pos n
    have h_raw_pos : 0 < (fr_step_raw s_n.Q s_n.R).R := hstepRpos s_n.Q s_n.R hpos_n.2
    have hpos_n1 : 0 < s_n1.R := by
      rw [h_eq]
      exact h_raw_pos

    have h_raw_step :
      (frac_lt (fr_step_raw s_n.Q s_n.R).Q (fr_step_raw s_n.Q s_n.R).R s_n.Q s_n.R h_raw_pos hpos_n.2)
      ∨ (frac_eq (fr_step_raw s_n.Q s_n.R).Q (fr_step_raw s_n.Q s_n.R).R s_n.Q s_n.R h_raw_pos hpos_n.2)
      := step_nonincreasing s_n.Q s_n.R hpos_n.1 hpos_n.2 h_raw_pos

    have h_step :
      (frac_lt s_n1.Q s_n1.R s_n.Q s_n.R hpos_n1 hpos_n.2)
      ∨ (frac_eq s_n1.Q s_n1.R s_n.Q s_n.R hpos_n1 hpos_n.2) := by
      rcases h_raw_step with hL | hR
      · left
        simpa [h_eq] using hL
      · right
        simpa [h_eq] using hR

    rcases ih with h_ih_lt | h_ih_eq
    · -- s_n < f0
      rcases h_step with h_st_lt | h_st_eq
      · left
        exact frac_trans_lt s_n1.Q s_n1.R s_n.Q s_n.R (f 0).Q (f 0).R hpos_n1 hpos_n.2 (hall_pos 0).2 h_st_lt h_ih_lt
      · left
        exact frac_trans_eq_lt s_n1.Q s_n1.R s_n.Q s_n.R (f 0).Q (f 0).R hpos_n1 hpos_n.2 (hall_pos 0).2 h_st_eq h_ih_lt
    · -- s_n = f0
      rcases h_step with h_st_lt | h_st_eq
      · left
        exact frac_trans_lt_eq s_n1.Q s_n1.R s_n.Q s_n.R (f 0).Q (f 0).R hpos_n1 hpos_n.2 (hall_pos 0).2 h_st_lt h_ih_eq
      · right
        exact frac_trans_eq_eq s_n1.Q s_n1.R s_n.Q s_n.R (f 0).Q (f 0).R hpos_n1 hpos_n.2 (hall_pos 0).2 h_st_eq h_ih_eq

theorem after_drop_strictly_lt
  (f : Nat → FRState)
  (hstep : ∀ i, f (i + 1) = fr_step_raw (f i).Q (f i).R)
  (hstepRpos : ∀ q r : Nat, 0 < r → 0 < (fr_step_raw q r).R)
  (hall_pos : ∀ i, (f i).Q > 0 ∧ (f i).R > 0)
  (i : Nat)
  (h_drop : frac_lt (f (i + 1)).Q (f (i + 1)).R (f i).Q (f i).R
    (hall_pos (i + 1)).2 (hall_pos i).2) :
  ∀ m : Nat, i + 1 ≤ m →
    frac_lt (f m).Q (f m).R (f 0).Q (f 0).R (hall_pos m).2 (hall_pos 0).2 := by
  have P : ∀ m : Nat, (i + 1 ≤ m → frac_lt (f m).Q (f m).R (f 0).Q (f 0).R (hall_pos m).2 (hall_pos 0).2) := by
    intro m
    induction m with
    | zero =>
      intro hle
      exfalso
      omega
    | succ m ih =>
      intro hle
      by_cases h : i + 1 ≤ m
      · -- m ⇒ m+1
        have h_ih' : frac_lt (f m).Q (f m).R (f 0).Q (f 0).R (hall_pos m).2 (hall_pos 0).2 := ih h
        have h_step_m : (frac_lt (f (m + 1)).Q (f (m + 1)).R (f m).Q (f m).R (hall_pos (m + 1)).2 (hall_pos m).2)
                     ∨ (frac_eq (f (m + 1)).Q (f (m + 1)).R (f m).Q (f m).R (hall_pos (m + 1)).2 (hall_pos m).2) := by
          have h_raw : f (m + 1) = fr_step_raw (f m).Q (f m).R := hstep m
          have h_rawpos : 0 < (fr_step_raw (f m).Q (f m).R).R := hstepRpos (f m).Q (f m).R (hall_pos m).2
          have h_st := step_nonincreasing (f m).Q (f m).R (hall_pos m).1 (hall_pos m).2 h_rawpos
          simpa [h_raw] using h_st
        rcases h_step_m with hL | hE
        · exact frac_trans_lt (f (m + 1)).Q (f (m + 1)).R (f m).Q (f m).R (f 0).Q (f 0).R (hall_pos (m + 1)).2 (hall_pos m).2 (hall_pos 0).2 hL h_ih'
        · exact frac_trans_eq_lt (f (m + 1)).Q (f (m + 1)).R (f m).Q (f m).R (f 0).Q (f 0).R (hall_pos (m + 1)).2 (hall_pos m).2 (hall_pos 0).2 hE h_ih'
      · -- m < i+1, i+1 ≤ m+1 implies m = i
        have hmi : m = i := by omega
        rw [hmi]
        have h_le_i : (frac_lt (f i).Q (f i).R (f 0).Q (f 0).R (hall_pos i).2 (hall_pos 0).2)
                   ∨ (frac_eq (f i).Q (f i).R (f 0).Q (f 0).R (hall_pos i).2 (hall_pos 0).2)
          := orbit_noninc f hstep hstepRpos hall_pos i
        rcases h_le_i with hLt | hEq
        · -- f i < f0, f(i+1) < f i
          exact frac_trans_lt (f (i + 1)).Q (f (i + 1)).R (f i).Q (f i).R (f 0).Q (f 0).R (hall_pos (i + 1)).2 (hall_pos i).2 (hall_pos 0).2 h_drop hLt
        · -- f i = f0, f(i+1) < f i
          exact frac_trans_lt_eq (f (i + 1)).Q (f (i + 1)).R (f i).Q (f i).R (f 0).Q (f 0).R (hall_pos (i + 1)).2 (hall_pos i).2 (hall_pos 0).2 h_drop hEq
  exact P

theorem state_eq_gives_frac_eq
  (s t : FRState)
  (hst : s = t)
  (hs_pos : 0 < s.Q ∧ 0 < s.R)
  (ht_pos : 0 < t.Q ∧ 0 < t.R) :
  frac_eq s.Q s.R t.Q t.R hs_pos.2 ht_pos.2 := by
  subst t
  exact frac_eq_refl s.Q s.R hs_pos.2

theorem chain_all_eq
  (f : Nat → FRState)
  (k : Nat) (_hk : k > 0)
  (hstep : ∀ i, f (i + 1) = fr_step_raw (f i).Q (f i).R)
  (hstepRpos : ∀ q r : Nat, 0 < r → 0 < (fr_step_raw q r).R)
  (hall_pos : ∀ i, (f i).Q > 0 ∧ (f i).R > 0)
  (hcycle : f k = f 0) :
  ∀ i, i < k →
    frac_eq (f (i + 1)).Q (f (i + 1)).R (f i).Q (f i).R
      (hall_pos (i + 1)).2 (hall_pos i).2 := by
  intro i hi
  by_cases h : frac_eq (f (i + 1)).Q (f (i + 1)).R (f i).Q (f i).R
    (hall_pos (i + 1)).2 (hall_pos i).2
  · exact h
  · have hpos_i : 0 < (f i).Q ∧ 0 < (f i).R := hall_pos i
    have hpos_i1 : 0 < (f (i + 1)).R := (hall_pos (i + 1)).2
    have h_step : (frac_lt (f (i + 1)).Q (f (i + 1)).R (f i).Q (f i).R hpos_i1 hpos_i.2)
               ∨ (frac_eq (f (i + 1)).Q (f (i + 1)).R (f i).Q (f i).R hpos_i1 hpos_i.2) := by
      have h_raw : f (i + 1) = fr_step_raw (f i).Q (f i).R := hstep i
      have h_rawpos : 0 < (fr_step_raw (f i).Q (f i).R).R := hstepRpos (f i).Q (f i).R hpos_i.2
      have h_st := step_nonincreasing (f i).Q (f i).R hpos_i.1 hpos_i.2 h_rawpos
      simpa [h_raw] using h_st
    rcases h_step with hL | hE
    · have h_k_lt : frac_lt (f k).Q (f k).R (f 0).Q (f 0).R (hall_pos k).2 (hall_pos 0).2
        := after_drop_strictly_lt f hstep hstepRpos hall_pos i hL k (by omega)
      have h_frac_eq : frac_eq (f k).Q (f k).R (f 0).Q (f 0).R (hall_pos k).2 (hall_pos 0).2 :=
        state_eq_gives_frac_eq (f k) (f 0) hcycle (hall_pos k) (hall_pos 0)
      have h_contra : False := frac_lt_not_eq (f k).Q (f k).R (f 0).Q (f 0).R (hall_pos k).2 (hall_pos 0).2 h_k_lt h_frac_eq
      exfalso
      exact h_contra
    · contradiction

theorem cycle_all_frac_eq_initial
  (f : Nat → FRState)
  (k : Nat) (hk : k > 0)
  (hstep : ∀ i, f (i + 1) = fr_step_raw (f i).Q (f i).R)
  (hstepRpos : ∀ q r : Nat, 0 < r → 0 < (fr_step_raw q r).R)
  (hall_pos : ∀ i, (f i).Q > 0 ∧ (f i).R > 0)
  (hcycle : f k = f 0) :
  ∀ i, i < k → frac_eq (f i).Q (f i).R (f 0).Q (f 0).R
    (hall_pos i).2 (hall_pos 0).2 := by
  have h_chain : ∀ i, i < k → frac_eq (f (i + 1)).Q (f (i + 1)).R (f i).Q (f i).R
      (hall_pos (i + 1)).2 (hall_pos i).2 :=
    chain_all_eq f k hk hstep hstepRpos hall_pos hcycle
  intro i
  induction i with
  | zero =>
    intro _
    exact frac_eq_refl (f 0).Q (f 0).R (hall_pos 0).2
  | succ i ih =>
    intro h_lt_succ
    have h_lt : i < k := by omega
    have h_link : frac_eq (f (i + 1)).Q (f (i + 1)).R (f i).Q (f i).R
        (hall_pos (i + 1)).2 (hall_pos i).2 := h_chain i h_lt
    have h_ih' : frac_eq (f i).Q (f i).R (f 0).Q (f 0).R (hall_pos i).2 (hall_pos 0).2 := ih h_lt
    exact frac_trans_eq_eq
      (f (i + 1)).Q (f (i + 1)).R
      (f i).Q (f i).R
      (f 0).Q (f 0).R
      (hall_pos (i + 1)).2 (hall_pos i).2 (hall_pos 0).2
      h_link h_ih'

theorem no_non_trivial_cycle
  (f : Nat → FRState)
  (k : Nat) (hk : k > 0)
  (hstep : ∀ i, f (i + 1) = fr_step_raw (f i).Q (f i).R)
  (hstepRpos : ∀ q r : Nat, 0 < r → 0 < (fr_step_raw q r).R)
  (hall_pos : ∀ i, (f i).Q > 0 ∧ (f i).R > 0)
  (hcycle : f k = f 0) :
  False := by
  have h_all_eq : ∀ i, i < k → frac_eq (f i).Q (f i).R (f 0).Q (f 0).R
      (hall_pos i).2 (hall_pos 0).2 :=
    cycle_all_frac_eq_initial f k hk hstep hstepRpos hall_pos hcycle
  have h_strict_decr : ∀ i, i < k → (f (i + 1)).Q < (f i).Q := by
    intro i hi
    let q := (f i).Q
    let r := (f i).R
    have hfi1 : f (i + 1) = fr_step_raw q r := hstep i
    have h_eq : frac_eq (f (i + 1)).Q (f (i + 1)).R q r
        (hall_pos (i + 1)).2 (hall_pos i).2 :=
      chain_all_eq f k hk hstep hstepRpos hall_pos hcycle i hi
    have h_eq' : frac_eq (fr_step_raw q r).Q (fr_step_raw q r).R q r
        (hstepRpos q r (hall_pos i).2) (hall_pos i).2 := by
      have hQ : (f (i + 1)).Q = (fr_step_raw q r).Q := by rw [hfi1]
      have hR : (f (i + 1)).R = (fr_step_raw q r).R := by rw [hfi1]
      simpa [hQ, hR] using h_eq
    have h_goal : (f (i + 1)).Q < (f i).Q := by
      have h1 : (f (i + 1)).Q = (fr_step_raw q r).Q := by rw [hfi1]
      have h2 : (f i).Q = q := rfl
      rw [h1, h2]
      exact step_strictly_decreasing_on_eq_case q r (hall_pos i).1 (hall_pos i).2
        (hstepRpos q r (hall_pos i).2) h_eq'
    exact h_goal

  have h_ind : ∀ t, t ≤ k → (0 < t → (f t).Q < (f 0).Q) := by
    intro t
    induction t with
    | zero =>
      intro hle hpos
      exfalso
      have h : ¬ (0 < 0) := by decide
      exact h hpos
    | succ t ih =>
      intro hle hpos
      have hlt : t < k := Nat.lt_of_succ_le hle
      have hstep' : (f (t + 1)).Q < (f t).Q := h_strict_decr t hlt
      by_cases h0 : t = 0
      · subst h0
        exact hstep'
      · have hpos_t : 0 < t := Nat.pos_of_ne_zero h0
        have hle_t : t ≤ k := Nat.le_of_succ_le hle
        have hih : (f t).Q < (f 0).Q := ih hle_t hpos_t
        exact Nat.lt_trans hstep' hih

  have h_main : ∀ t, 0 < t → t ≤ k → (f t).Q < (f 0).Q := by
    intro t hpos hle
    exact h_ind t hle hpos

  have h_k_lt : (f k).Q < (f 0).Q := h_main k hk (Nat.le_refl k)
  have h_eqQ : (f k).Q = (f 0).Q := by rw [hcycle]
  have h_contra : ¬ ((f k).Q < (f 0).Q) := by
    rw [h_eqQ]
    simp
  exact h_contra h_k_lt

/-- No bounded valid FR orbit can stay strictly positive in `Q` forever:
a repetition gives a cycle, contradicting `no_non_trivial_cycle`. -/
theorem no_bounded_positive_orbit
    (s : FRState) (hR : 0 < s.R) (h_bdd : fr_bounded s)
    (hQpos : ∀ k : Nat, 0 < (fr_iter s k).Q) : False := by
  obtain ⟨k, m, hkm, heq⟩ := bounded_has_repeat s h_bdd
  obtain ⟨t, htpos, hcycle⟩ := repeat_implies_cycle s k m hkm heq
  let s0 := fr_iter s k
  let f : Nat → FRState := fr_iter s0
  have hstep : ∀ i : Nat, f (i + 1) = fr_step_raw (f i).Q (f i).R := by
    intro i
    simp [f, fr_iter, fr_step]
  have hstepRpos : ∀ q r : Nat, 0 < r → 0 < (fr_step_raw q r).R := by
    intro q r hr
    exact step_R_pos q r hr
  have hall_pos : ∀ i : Nat, 0 < (f i).Q ∧ 0 < (f i).R := by
    intro i
    have hadd : fr_iter s (k + i) = f i := by
      dsimp [f, s0]
      exact fr_iter_add s k i
    constructor
    · have h := hQpos (k + i)
      rw [← hadd]
      exact h
    · have h := fr_iter_valid s hR (k + i)
      rw [← hadd]
      exact h
  have hcycle' : f t = f 0 := by
    dsimp [f]
    exact hcycle
  exact no_non_trivial_cycle f t htpos hstep hstepRpos hall_pos hcycle'

/-- Every bounded valid FR orbit reaches the boundary `Q = 0` in finitely many
steps. -/
theorem bounded_orbit_reaches_Q_zero
    (s : FRState) (hR : 0 < s.R) (h_bdd : fr_bounded s) :
    ∃ k : Nat, (fr_iter s k).Q = 0 := by
  by_contra h
  have hQpos : ∀ k : Nat, 0 < (fr_iter s k).Q := by
    intro k
    exact Nat.pos_of_ne_zero (by
      intro hk
      apply h
      exact ⟨k, hk⟩)
  exact no_bounded_positive_orbit s hR h_bdd hQpos

/-- The potential `y = x * (3n + 1) / (2n + 1)`, where `n = 2Q + R = n_of s`. -/
@[expose]
noncomputable def fr_y (s : FRState) : ℝ :=
  fr_x s * ((3 * (n_of s : ℝ) + 1) / (2 * (n_of s : ℝ) + 1))
@[simp] theorem fr_y_of_Q_zero (s : FRState) (hQ : s.Q = 0) :
    fr_y s = 0 := by
  simp [fr_y, fr_x, hQ]
/-- Under `R > 0`, the potential `y` is zero exactly when `Q = 0`. -/
theorem fr_y_eq_zero_iff (s : FRState) (hR : 0 < s.R) :
    fr_y s = 0 ↔ s.Q = 0 := by
  rw [fr_y]
  have hfac : ((3 * (n_of s : ℝ) + 1) / (2 * (n_of s : ℝ) + 1)) ≠ 0 := by
    apply div_ne_zero
    · have hn : (0 : ℝ) ≤ (n_of s : ℝ) := by
        exact_mod_cast Nat.zero_le (n_of s)
      nlinarith
    · have hn : (0 : ℝ) ≤ (n_of s : ℝ) := by
        exact_mod_cast Nat.zero_le (n_of s)
      nlinarith
  rw [mul_eq_zero]
  constructor
  · rintro (hx | hbad)
    · exact (fr_x_eq_zero_iff s hR).mp hx
    · exact absurd hbad hfac
  · intro hQ
    exact Or.inl ((fr_x_eq_zero_iff s hR).mpr hQ)
/-- Odd-R step: `Q' = 3Q`, `R' = 3R + 1`; the potential strictly decreases. -/
theorem fr_y_step_lt_odd
    (Q R : Nat) (hQ : 0 < Q) (hR : 0 < R) (hRodd : R % 2 = 1) :
    fr_y (fr_step_raw Q R) < fr_y ⟨Q, R⟩ := by
  have hstep : fr_step_raw Q R = ⟨3 * Q, 3 * R + 1⟩ := by
    rw [fr_step_raw, ite_eq_left hRodd]
  rw [hstep]
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hQreal : (0 : ℝ) < Q := by exact_mod_cast hQ
  simp only [fr_y, fr_x, n_of]
  push_cast
  field_simp
  ring_nf
  nlinarith

/-- Even-R, even-Q step: `Q' = Q / 2`, `R' = R / 2`; the potential strictly decreases. -/
theorem fr_y_step_lt_even_even
    (Q R : Nat) (hQ : 0 < Q) (hR : 0 < R)
    (hRnot : ¬ R % 2 = 1) (hQeven : Q % 2 = 0) :
    fr_y (fr_step_raw Q R) < fr_y ⟨Q, R⟩ := by
  have hReven : R % 2 = 0 := by omega
  let q := Q / 2
  let r := R / 2
  have hQeq : Q = 2 * q := by dsimp [q]; omega
  have hReq : R = 2 * r := by dsimp [r]; omega
  have hstep : fr_step_raw Q R = ⟨q, r⟩ := by
    dsimp [q, r]
    rw [fr_step_raw, ite_eq_right hRnot, ite_eq_left hQeven]
  have hqpos : 0 < q := by omega
  have hrpos : 0 < r := by omega
  rw [hstep, hQeq, hReq]
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hrpos
  simp only [fr_y, fr_x, n_of]
  push_cast
  field_simp
  ring_nf
  nlinarith

/-- Even-R, odd-Q step: `Q' = (Q - 1) / 2`, `R' = R / 2 + 1`; the potential strictly decreases. -/
theorem fr_y_step_lt_even_odd
    (Q R : Nat) (hQ : 0 < Q) (hR : 0 < R)
    (hRnot : ¬ R % 2 = 1) (hQnot : ¬ Q % 2 = 0) :
    fr_y (fr_step_raw Q R) < fr_y ⟨Q, R⟩ := by
  have hReven : R % 2 = 0 := by omega
  have hQodd : Q % 2 = 1 := by omega
  let q := (Q - 1) / 2
  let r := R / 2
  have hQeq : Q = 2 * q + 1 := by dsimp [q]; omega
  have hReq : R = 2 * r := by dsimp [r]; omega
  have hstep : fr_step_raw Q R = ⟨q, r + 1⟩ := by
    dsimp [q, r]
    rw [fr_step_raw, ite_eq_right hRnot, ite_eq_right hQnot]
  have hrpos : 0 < r := by omega
  rw [hstep, hQeq, hReq]
  have hqnonneg : (0 : ℝ) ≤ q := by exact_mod_cast Nat.zero_le q
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hrpos
  simp only [fr_y, fr_x, n_of]
  push_cast
  field_simp
  ring_nf
  nlinarith

/--
Main potential theorem: for every state with `Q > 0` and `R > 0`, all three
FR step branches make `y = x * (3n + 1) / (2n + 1)` strictly decrease.
-/
theorem fr_y_step_lt
    (Q R : Nat) (hQ : 0 < Q) (hR : 0 < R) :
    fr_y (fr_step_raw Q R) < fr_y ⟨Q, R⟩ := by
  by_cases hRodd : R % 2 = 1
  · exact fr_y_step_lt_odd Q R hQ hR hRodd
  · by_cases hQeven : Q % 2 = 0
    · exact fr_y_step_lt_even_even Q R hQ hR hRodd hQeven
    · exact fr_y_step_lt_even_odd Q R hQ hR hRodd hQeven

/-- State-level form: `fr_step s` has strictly smaller potential than `s`
when `s.Q > 0` and `s.R > 0`. -/
theorem fr_y_fr_step_lt
    (s : FRState) (hQ : 0 < s.Q) (hR : 0 < s.R) :
    fr_y (fr_step s) < fr_y s := by
  simpa [fr_step] using fr_y_step_lt s.Q s.R hQ hR

/-- Along an FR orbit, whenever the current `Q` is positive, the next
potential value is strictly smaller. -/
theorem fr_y_iter_succ_lt
    (s : FRState) (k : Nat) (hR : 0 < s.R)
    (hQ : 0 < (fr_iter s k).Q) :
    fr_y (fr_iter s (k + 1)) < fr_y (fr_iter s k) := by
  have hRk : 0 < (fr_iter s k).R := fr_iter_valid s hR k
  simpa [fr_iter] using fr_y_fr_step_lt (fr_iter s k) hQ hRk

/--
Strict monotonicity along a finite stretch of an FR orbit: if `i < j` and
every intermediate state from `i` up to `j` has `Q > 0`, then `y_j < y_i`.
-/
theorem fr_y_iter_lt_of_pos
    (s : FRState) (hR : 0 < s.R) :
    ∀ {i j : Nat}, i < j →
      (∀ m, i ≤ m → m < j → 0 < (fr_iter s m).Q) →
      fr_y (fr_iter s j) < fr_y (fr_iter s i) := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    intro hpos
    by_cases hsame : i = j
    · subst hsame
      have hQj : 0 < (fr_iter s i).Q :=
        hpos i (Nat.le_refl i) (Nat.lt_succ_self i)
      exact fr_y_iter_succ_lt s i hR hQj
    · have hij' : i < j := by omega
      have hpos' : ∀ m, i ≤ m → m < j → 0 < (fr_iter s m).Q :=
        fun m him hmj => hpos m him (by omega)
      have hprev : fr_y (fr_iter s j) < fr_y (fr_iter s i) := ih hij' hpos'
      have hQj : 0 < (fr_iter s j).Q :=
        hpos j (by omega) (Nat.lt_succ_self j)
      have hstep : fr_y (fr_iter s (j + 1)) < fr_y (fr_iter s j) :=
        fr_y_iter_succ_lt s j hR hQj
      exact lt_trans hstep hprev

/--
For a bounded orbit with a common upper bound `Nmax` on its vertices
`n = n_of s`, the scaled real drop is at least one in the odd-`R` branch.
-/
theorem fr_y_scaled_gap_ge_one_odd
    (Q R Nmax : Nat) (hQ : 0 < Q) (hR : 0 < R) (hRodd : R % 2 = 1)
    (hN : n_of ⟨Q, R⟩ ≤ Nmax) :
    (1 : ℝ) ≤ (fr_y ⟨Q, R⟩ - fr_y (fr_step_raw Q R)) * (Nmax : ℝ) ^ 4 := by
  have hstep : fr_step_raw Q R = ⟨3 * Q, 3 * R + 1⟩ := by
    rw [fr_step_raw, ite_eq_left hRodd]
  rw [hstep]
  have hNnat : 3 ≤ Nmax := by dsimp [n_of] at hN; omega
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hQreal : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hNreal : (3 : ℝ) ≤ Nmax := by exact_mod_cast hNnat
  have hNbound : (2 * (Q : ℝ) + (R : ℝ)) ≤ (Nmax : ℝ) := by
    dsimp [n_of] at hN
    exact_mod_cast hN
  have hdiff : fr_y ⟨Q, R⟩ - fr_y ⟨3 * Q, 3 * R + 1⟩ =
      ((Q : ℝ) * (6 * (Q : ℝ) + 2 * (R : ℝ) + 1)) /
        ((R : ℝ) * (3 * (R : ℝ) + 1) * (4 * (Q : ℝ) + 2 * (R : ℝ) + 1)) := by
    simp only [fr_y, fr_x, n_of]
    push_cast
    field_simp
    ring
  rw [hdiff]
  have hdenpos : (0 : ℝ) < (R : ℝ) * (3 * (R : ℝ) + 1) *
      (4 * (Q : ℝ) + 2 * (R : ℝ) + 1) := by positivity
  rw [div_mul_eq_mul_div, one_le_div hdenpos]
  have hfactor : (9 : ℝ) ≤ 6 * (Q : ℝ) + 2 * (R : ℝ) + 1 := by nlinarith
  have hnum_ge : (9 : ℝ) ≤ (Q : ℝ) * (6 * (Q : ℝ) + 2 * (R : ℝ) + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hQ1) (sub_nonneg.mpr hfactor)]
  have hRleN : (R : ℝ) ≤ Nmax := by nlinarith
  have h3R : 3 * (R : ℝ) + 1 ≤ 3 * (Nmax : ℝ) + 1 := by nlinarith
  have h2nle : 4 * (Q : ℝ) + 2 * (R : ℝ) + 1 ≤ 2 * (Nmax : ℝ) + 1 := by nlinarith
  have hden_le : (R : ℝ) * (3 * (R : ℝ) + 1) * (4 * (Q : ℝ) + 2 * (R : ℝ) + 1) ≤
      (Nmax : ℝ) * (3 * (Nmax : ℝ) + 1) * (2 * (Nmax : ℝ) + 1) := by gcongr
  have hden_le12 : (Nmax : ℝ) * (3 * (Nmax : ℝ) + 1) * (2 * (Nmax : ℝ) + 1) ≤
      12 * (Nmax : ℝ) ^ 3 := by nlinarith
  have hden_le_N4 : (R : ℝ) * (3 * (R : ℝ) + 1) * (4 * (Q : ℝ) + 2 * (R : ℝ) + 1) ≤
      9 * (Nmax : ℝ) ^ 4 := by nlinarith
  have hnumN : 9 * (Nmax : ℝ) ^ 4 ≤
      (Q : ℝ) * (6 * (Q : ℝ) + 2 * (R : ℝ) + 1) * (Nmax : ℝ) ^ 4 := by
    exact mul_le_mul_of_nonneg_right hnum_ge (by positivity)
  nlinarith

/--
Even-`R`, even-`Q` branch: the scaled real drop is at least one when the
orbit's vertices are bounded by `Nmax`.
-/
theorem fr_y_scaled_gap_ge_one_even_even
    (Q R Nmax : Nat) (hQ : 0 < Q) (hR : 0 < R)
    (hRnot : ¬ R % 2 = 1) (hQeven : Q % 2 = 0)
    (hN : n_of ⟨Q, R⟩ ≤ Nmax) :
    (1 : ℝ) ≤ (fr_y ⟨Q, R⟩ - fr_y (fr_step_raw Q R)) * (Nmax : ℝ) ^ 4 := by
  have hReven : R % 2 = 0 := by omega
  let q := Q / 2
  let r := R / 2
  have hQeq : Q = 2 * q := by dsimp [q]; omega
  have hReq : R = 2 * r := by dsimp [r]; omega
  have hstep : fr_step_raw Q R = ⟨q, r⟩ := by
    dsimp [q, r]
    rw [fr_step_raw, ite_eq_right hRnot, ite_eq_left hQeven]
  have hqpos : 0 < q := by omega
  have hrpos : 0 < r := by omega
  rw [hstep, hQeq, hReq]
  have hNnat : 6 ≤ Nmax := by dsimp [n_of] at hN; omega
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqpos
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
  have hNreal : (6 : ℝ) ≤ Nmax := by exact_mod_cast hNnat
  have hNqr : 4 * q + 2 * r ≤ Nmax := by
    dsimp [n_of] at hN
    omega
  have hNbound : 4 * (q : ℝ) + 2 * (r : ℝ) ≤ Nmax := by exact_mod_cast hNqr
  have hdiff : fr_y ⟨2 * q, 2 * r⟩ - fr_y ⟨q, r⟩ =
      ((q : ℝ) * (2 * (q : ℝ) + (r : ℝ))) /
        ((r : ℝ) * (4 * (q : ℝ) + 2 * (r : ℝ) + 1) *
          (8 * (q : ℝ) + 4 * (r : ℝ) + 1)) := by
    simp only [fr_y, fr_x, n_of]
    push_cast
    field_simp
    ring
  rw [hdiff]
  have hdenpos : (0 : ℝ) < (r : ℝ) * (4 * (q : ℝ) + 2 * (r : ℝ) + 1) *
      (8 * (q : ℝ) + 4 * (r : ℝ) + 1) := by positivity
  rw [div_mul_eq_mul_div, one_le_div hdenpos]
  have hfactor : (3 : ℝ) ≤ 2 * (q : ℝ) + (r : ℝ) := by nlinarith
  have hnum_ge : (3 : ℝ) ≤ (q : ℝ) * (2 * (q : ℝ) + (r : ℝ)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hfactor)]
  have hrleN : (r : ℝ) ≤ Nmax := by nlinarith
  have h1 : 4 * (q : ℝ) + 2 * (r : ℝ) + 1 ≤ 2 * (Nmax : ℝ) := by nlinarith
  have h2 : 8 * (q : ℝ) + 4 * (r : ℝ) + 1 ≤ 3 * (Nmax : ℝ) := by nlinarith
  have hden_le : (r : ℝ) * (4 * (q : ℝ) + 2 * (r : ℝ) + 1) *
      (8 * (q : ℝ) + 4 * (r : ℝ) + 1) ≤
      (Nmax : ℝ) * (2 * (Nmax : ℝ)) * (3 * (Nmax : ℝ)) := by gcongr
  have hden_le_N4 : (r : ℝ) * (4 * (q : ℝ) + 2 * (r : ℝ) + 1) *
      (8 * (q : ℝ) + 4 * (r : ℝ) + 1) ≤ 3 * (Nmax : ℝ) ^ 4 := by nlinarith
  have hnumN : 3 * (Nmax : ℝ) ^ 4 ≤
      (q : ℝ) * (2 * (q : ℝ) + (r : ℝ)) * (Nmax : ℝ) ^ 4 := by
    exact mul_le_mul_of_nonneg_right hnum_ge (by positivity)
  nlinarith

/--
Even-`R`, odd-`Q` branch: the scaled real drop is at least one when the
orbit's vertices are bounded by `Nmax`.
-/
theorem fr_y_scaled_gap_ge_one_even_odd
    (Q R Nmax : Nat) (hQ : 0 < Q) (hR : 0 < R)
    (hRnot : ¬ R % 2 = 1) (hQnot : ¬ Q % 2 = 0)
    (hN : n_of ⟨Q, R⟩ ≤ Nmax) :
    (1 : ℝ) ≤ (fr_y ⟨Q, R⟩ - fr_y (fr_step_raw Q R)) * (Nmax : ℝ) ^ 4 := by
  have hReven : R % 2 = 0 := by omega
  have hQodd : Q % 2 = 1 := by omega
  let q := (Q - 1) / 2
  let r := R / 2
  have hQeq : Q = 2 * q + 1 := by dsimp [q]; omega
  have hReq : R = 2 * r := by dsimp [r]; omega
  have hstep : fr_step_raw Q R = ⟨q, r + 1⟩ := by
    dsimp [q, r]
    rw [fr_step_raw, ite_eq_right hRnot, ite_eq_right hQnot]
  have hrpos : 0 < r := by omega
  rw [hstep, hQeq, hReq]
  have hNnat : 4 ≤ Nmax := by dsimp [n_of] at hN; omega
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrpos
  have hqnonneg : (0 : ℝ) ≤ q := by exact_mod_cast Nat.zero_le q
  have hNreal : (4 : ℝ) ≤ Nmax := by exact_mod_cast hNnat
  have hNqr : 4 * q + 2 * r + 2 ≤ Nmax := by
    dsimp [n_of] at hN
    omega
  have hNbound : 4 * (q : ℝ) + 2 * (r : ℝ) + 2 ≤ Nmax := by exact_mod_cast hNqr
  have hdiff : fr_y ⟨2 * q + 1, 2 * r⟩ - fr_y ⟨q, r + 1⟩ =
      ((2 * (q : ℝ) + (r : ℝ) + 1) *
          (48 * (q : ℝ) ^ 2 + 50 * (q : ℝ) * (r : ℝ) + 64 * (q : ℝ) +
            12 * (r : ℝ) ^ 2 + 32 * (r : ℝ) + 21)) /
        (2 * (r : ℝ) * ((r : ℝ) + 1) * (4 * (q : ℝ) + 2 * (r : ℝ) + 3) *
          (8 * (q : ℝ) + 4 * (r : ℝ) + 5)) := by
    simp only [fr_y, fr_x, n_of]
    push_cast
    field_simp
    ring
  rw [hdiff]
  have hdenpos : (0 : ℝ) < 2 * (r : ℝ) * ((r : ℝ) + 1) *
      (4 * (q : ℝ) + 2 * (r : ℝ) + 3) *
      (8 * (q : ℝ) + 4 * (r : ℝ) + 5) := by positivity
  rw [div_mul_eq_mul_div, one_le_div hdenpos]
  have hf1 : (2 : ℝ) ≤ 2 * (q : ℝ) + (r : ℝ) + 1 := by nlinarith
  have hf2 : (21 : ℝ) ≤ 48 * (q : ℝ) ^ 2 + 50 * (q : ℝ) * (r : ℝ) +
      64 * (q : ℝ) + 12 * (r : ℝ) ^ 2 + 32 * (r : ℝ) + 21 := by nlinarith
  have hnum_ge : (42 : ℝ) ≤
      (2 * (q : ℝ) + (r : ℝ) + 1) *
        (48 * (q : ℝ) ^ 2 + 50 * (q : ℝ) * (r : ℝ) + 64 * (q : ℝ) +
          12 * (r : ℝ) ^ 2 + 32 * (r : ℝ) + 21) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hf1) (sub_nonneg.mpr hf2)]
  have h1 : 2 * (r : ℝ) ≤ 2 * (Nmax : ℝ) := by nlinarith
  have h2 : (r : ℝ) + 1 ≤ Nmax := by nlinarith
  have h3 : 4 * (q : ℝ) + 2 * (r : ℝ) + 3 ≤ 2 * (Nmax : ℝ) := by nlinarith
  have h4 : 8 * (q : ℝ) + 4 * (r : ℝ) + 5 ≤ 3 * (Nmax : ℝ) := by nlinarith
  have hden_le : 2 * (r : ℝ) * ((r : ℝ) + 1) *
      (4 * (q : ℝ) + 2 * (r : ℝ) + 3) *
      (8 * (q : ℝ) + 4 * (r : ℝ) + 5) ≤
      (2 * (Nmax : ℝ)) * (Nmax : ℝ) * (2 * (Nmax : ℝ)) * (3 * (Nmax : ℝ)) := by
    gcongr
  have hden_le_N4 : 2 * (r : ℝ) * ((r : ℝ) + 1) *
      (4 * (q : ℝ) + 2 * (r : ℝ) + 3) *
      (8 * (q : ℝ) + 4 * (r : ℝ) + 5) ≤ 42 * (Nmax : ℝ) ^ 4 := by nlinarith
  have hnumN : 42 * (Nmax : ℝ) ^ 4 ≤
      (2 * (q : ℝ) + (r : ℝ) + 1) *
        (48 * (q : ℝ) ^ 2 + 50 * (q : ℝ) * (r : ℝ) + 64 * (q : ℝ) +
          12 * (r : ℝ) ^ 2 + 32 * (r : ℝ) + 21) * (Nmax : ℝ) ^ 4 := by
    exact mul_le_mul_of_nonneg_right hnum_ge (by positivity)
  nlinarith

/--
If all vertices of a state orbit are bounded by `Nmax`, then for every state
with `Q > 0`, the scaled real potential drop is at least `1 / Nmax^4`.
-/
theorem fr_y_scaled_gap_ge_one
    (Q R Nmax : Nat) (hQ : 0 < Q) (hR : 0 < R)
    (hN : n_of ⟨Q, R⟩ ≤ Nmax) :
    (1 : ℝ) ≤ (fr_y ⟨Q, R⟩ - fr_y (fr_step_raw Q R)) * (Nmax : ℝ) ^ 4 := by
  by_cases hRodd : R % 2 = 1
  · exact fr_y_scaled_gap_ge_one_odd Q R Nmax hQ hR hRodd hN
  · by_cases hQeven : Q % 2 = 0
    · exact fr_y_scaled_gap_ge_one_even_even Q R Nmax hQ hR hRodd hQeven hN
    · exact fr_y_scaled_gap_ge_one_even_odd Q R Nmax hQ hR hRodd hQeven hN

/-- The floor of `y * Nmax^4`, i.e. the integer-valued FR potential. -/
@[expose]
noncomputable def fr_int_y (s : FRState) (Nmax : Nat) : ℤ :=
  Int.floor (fr_y s * (Nmax : ℝ) ^ 4)

theorem fr_y_nonneg (s : FRState) (hR : 0 < s.R) : 0 ≤ fr_y s := by
  rw [fr_y, fr_x]
  have hRreal : (0 : ℝ) < s.R := by exact_mod_cast hR
  have hQnonneg : (0 : ℝ) ≤ (s.Q : ℝ) := Nat.cast_nonneg s.Q
  have hnnonneg : (0 : ℝ) ≤ (n_of s : ℝ) := Nat.cast_nonneg (n_of s)
  have hnum_nonneg : (0 : ℝ) ≤ 3 * (n_of s : ℝ) + 1 := by nlinarith
  have hden_nonneg : (0 : ℝ) ≤ 2 * (n_of s : ℝ) + 1 := by nlinarith
  exact mul_nonneg (div_nonneg hQnonneg hRreal.le) (div_nonneg hnum_nonneg hden_nonneg)

/-- The integer-valued potential is nonnegative. -/
theorem fr_int_y_nonneg (s : FRState) (Nmax : Nat) (hR : 0 < s.R) :
    0 ≤ fr_int_y s Nmax := by
  rw [fr_int_y]
  apply Int.floor_nonneg.mpr
  exact mul_nonneg (fr_y_nonneg s hR) (pow_nonneg (Nat.cast_nonneg Nmax) 4)

private theorem int_floor_succ_le_of_one_le_sub (a b : ℝ) (h : 1 ≤ a - b) :
    Int.floor b + 1 ≤ Int.floor a := by
  have hb : ((Int.floor b + 1 : ℤ) : ℝ) ≤ a := by
    have hfloor : (Int.floor b : ℝ) ≤ b := Int.floor_le b
    push_cast
    linarith
  exact (Int.le_floor).mpr hb

/--
Integer-potential descent: for a bounded orbit and a state with `Q > 0`,
`int_y` decreases by at least one in every FR iteration step.
-/
theorem fr_int_y_step_le_sub_one
    (Q R Nmax : Nat) (hQ : 0 < Q) (hR : 0 < R)
    (hN : n_of ⟨Q, R⟩ ≤ Nmax) :
    fr_int_y (fr_step_raw Q R) Nmax + 1 ≤ fr_int_y ⟨Q, R⟩ Nmax := by
  unfold fr_int_y
  apply int_floor_succ_le_of_one_le_sub
  have hgap := fr_y_scaled_gap_ge_one Q R Nmax hQ hR hN
  have hgap' : (1 : ℝ) ≤ fr_y ⟨Q, R⟩ * (Nmax : ℝ) ^ 4 -
      fr_y (fr_step_raw Q R) * (Nmax : ℝ) ^ 4 := by
    simpa only [sub_mul] using hgap
  exact hgap'

theorem fr_int_y_step_lt
    (Q R Nmax : Nat) (hQ : 0 < Q) (hR : 0 < R)
    (hN : n_of ⟨Q, R⟩ ≤ Nmax) :
    fr_int_y (fr_step_raw Q R) Nmax < fr_int_y ⟨Q, R⟩ Nmax := by
  have h := fr_int_y_step_le_sub_one Q R Nmax hQ hR hN
  omega

/-- State-level integer-potential descent by at least one. -/
theorem fr_int_y_fr_step_le_sub_one
    (s : FRState) (Nmax : Nat) (hQ : 0 < s.Q) (hR : 0 < s.R)
    (hN : n_of s ≤ Nmax) :
    fr_int_y (fr_step s) Nmax + 1 ≤ fr_int_y s Nmax := by
  simpa [fr_step] using fr_int_y_step_le_sub_one s.Q s.R Nmax hQ hR hN

/--
On an FR orbit whose vertices are all bounded by `Nmax`, every step from a
state with `Q > 0` lowers `fr_int_y` by at least one.
-/
theorem fr_int_y_iter_succ_le_sub_one
    (s : FRState) (Nmax : Nat) (hR : 0 < s.R)
    (hN : ∀ k : Nat, n_of (fr_iter s k) ≤ Nmax) (k : Nat)
    (hQ : 0 < (fr_iter s k).Q) :
    fr_int_y (fr_iter s (k + 1)) Nmax + 1 ≤ fr_int_y (fr_iter s k) Nmax := by
  have hRk : 0 < (fr_iter s k).R := fr_iter_valid s hR k
  have hNk : n_of (fr_iter s k) ≤ Nmax := hN k
  simpa [fr_iter, fr_step] using
    fr_int_y_step_le_sub_one (fr_iter s k).Q (fr_iter s k).R Nmax hQ hRk hNk

-- ============================================================================
-- Part I · Paper 1, Section 6: Crossing points, the phase-transition function, and concavity
-- ============================================================================

/-- Definition 6.1: `t` is the first time at which `Q ≤ R`. -/
@[expose]
def isFirstCross (s : FRState) (t : Nat) : Prop :=
  (fr_iter s t).Q ≤ (fr_iter s t).R ∧
    ∀ j : Nat, j < t → (fr_iter s j).R < (fr_iter s j).Q
theorem sec6_fr_x_iter_le (s : FRState) (hR : 0 < s.R) :
    forall k : Nat, fr_x (fr_iter s k) ≤ fr_x s := by
  intro k
  induction k with
  | zero => simp [fr_iter]
  | succ k ih =>
      have hvalid : fr_valid (fr_iter s k) := fr_iter_valid s hR k
      have hstep : fr_x (fr_iter s (k + 1)) ≤ fr_x (fr_iter s k) := by
        have h := fr_x_step_noninc (fr_iter s k).Q (fr_iter s k).R hvalid
        simpa [fr_iter, fr_step] using h
      exact le_trans hstep ih

theorem sec6_fr_x_le_one_iff (s : FRState) (hR : 0 < s.R) :
    fr_x s ≤ 1 ↔ s.Q ≤ s.R := by
  have hRreal : (0 : Real) < (s.R : Real) := by exact_mod_cast hR
  rw [fr_x, div_le_one hRreal]
  exact Nat.cast_le

/-- Lemma 6.3 (one-way membrane): after a first crossing, Q ≤ R forever. -/
theorem sec6_firstCross_persists (s : FRState) (hR : 0 < s.R) (t : Nat)
    (h : isFirstCross s t) :
    forall m : Nat, t ≤ m → (fr_iter s m).Q ≤ (fr_iter s m).R := by
  intro m hm
  have hRt : 0 < (fr_iter s t).R := fr_iter_valid s hR t
  have hxt : fr_x (fr_iter s t) ≤ 1 := (sec6_fr_x_le_one_iff _ hRt).mpr h.1
  have hmono : fr_x (fr_iter (fr_iter s t) (m - t)) ≤ fr_x (fr_iter s t) :=
    sec6_fr_x_iter_le (fr_iter s t) hRt (m - t)
  have hsplit : fr_iter s m = fr_iter (fr_iter s t) (m - t) := by
    have hts : m = t + (m - t) := by omega
    conv_lhs => rw [hts]
    rw [fr_iter_add]
  have hRm : 0 < (fr_iter (fr_iter s t) (m - t)).R :=
    fr_iter_valid (fr_iter s t) hRt (m - t)
  rw [hsplit]
  exact (sec6_fr_x_le_one_iff _ hRm).mp (le_trans hmono hxt)

/-- Lemma 6.4: the predecessor of a first crossing must be an odd-even step. -/
theorem sec6_firstCross_pred_oddEven (s : FRState) (t : Nat) (ht : 0 < t)
    (h : isFirstCross s t) :
    (fr_iter s (t - 1)).R % 2 = 0 ∧ (fr_iter s (t - 1)).Q % 2 = 1 := by
  let u := fr_iter s (t - 1)
  have hpred : u.R < u.Q := h.2 (t - 1) (by omega)
  have hsucc : fr_iter s t = fr_step_raw u.Q u.R := by
    have ht' : t = (t - 1) + 1 := by omega
    rw [ht']
    simp [u, fr_iter, fr_step]
  have hcross : (fr_step_raw u.Q u.R).Q ≤ (fr_step_raw u.Q u.R).R := by
    rw [← hsucc]; exact h.1
  by_cases hRodd : u.R % 2 = 1
  · exfalso
    rw [fr_step_raw, ite_eq_left hRodd] at hcross
    simp only at hcross
    omega
  · have hReven : u.R % 2 = 0 := by omega
    by_cases hQeven : u.Q % 2 = 0
    · exfalso
      rw [fr_step_raw, ite_eq_right hRodd, ite_eq_left hQeven] at hcross
      simp only at hcross
      omega
    · rcases Nat.mod_two_eq_zero_or_one u.Q with h0 | h1
      · exact absurd h0 hQeven
      · exact ⟨hReven, h1⟩

/-- Lemma 6.4, successor-index form (k+1 instead of t with t>0). -/
theorem sec6_firstCross_pred_oddEven_succ (s : FRState) (k : Nat)
    (h : isFirstCross s (k + 1)) :
    (fr_iter s k).R % 2 = 0 ∧ (fr_iter s k).Q % 2 = 1 := by
  have h := sec6_firstCross_pred_oddEven s (k + 1) (by omega) h
  simpa using h

/-- Backward invariant: if the successor has even R and difference divisible by 3,
then the predecessor also has even R and difference divisible by 3. -/
theorem sec6_backstep_invariant (Q R : Nat) (hR : 0 < R) (hQR : R < Q)
    (hReven_next : (fr_step_raw Q R).R % 2 = 0)
    (hQRnext : (fr_step_raw Q R).R < (fr_step_raw Q R).Q)
    (hDnext : ((fr_step_raw Q R).Q - (fr_step_raw Q R).R) % 3 = 0) :
    R % 2 = 0 ∧ (Q - R) % 3 = 0 := by
  by_cases hRodd : R % 2 = 1
  · exfalso
    have hD : (fr_step_raw Q R).Q - (fr_step_raw Q R).R = 3 * (Q - R) - 1 := by
      rw [fr_step_raw, ite_eq_left hRodd]
      simp
      omega
    rw [hD] at hDnext
    omega
  · have hReven : R % 2 = 0 := by omega
    by_cases hQeven : Q % 2 = 0
    · refine ⟨hReven, ?_⟩
      have hD : (fr_step_raw Q R).Q - (fr_step_raw Q R).R = (Q - R) / 2 := by
        rw [fr_step_raw, ite_eq_right hRodd, ite_eq_left hQeven]
        simp
        omega
      rw [hD] at hDnext
      omega
    · refine ⟨hReven, ?_⟩
      have hD : (fr_step_raw Q R).Q - (fr_step_raw Q R).R = ((Q - R) - 3) / 2 := by
        rw [fr_step_raw, ite_eq_right hRodd, ite_eq_right hQeven]
        simp
        omega
      rw [hD] at hDnext
      omega

/-- Lemma 6.5, restricted (and stronger) form: for an orbit starting at a state with
odd R (in particular R = 1), a first crossing at time t > 0 is strict. -/
theorem sec6_firstCross_ne_of_R_odd (s : FRState) (hRpos : 0 < s.R)
    (hRodd : s.R % 2 = 1) (t : Nat) (ht : 0 < t) (h : isFirstCross s t) :
    (fr_iter s t).Q ≠ (fr_iter s t).R := by
  intro heq
  have hpred := sec6_firstCross_pred_oddEven s t ht h
  have hsucc : fr_iter s t =
      fr_step_raw (fr_iter s (t - 1)).Q (fr_iter s (t - 1)).R := by
    have ht' : t = (t - 1) + 1 := by omega
    rw [ht']
    simp [fr_iter, fr_step]
  have hbase : (fr_iter s (t - 1)).R % 2 = 0 ∧
      ((fr_iter s (t - 1)).Q - (fr_iter s (t - 1)).R) % 3 = 0 := by
    constructor
    · exact hpred.1
    · have hR1 : Not ((fr_iter s (t - 1)).R % 2 = 1) := by omega
      have hQ1 : Not ((fr_iter s (t - 1)).Q % 2 = 0) := by omega
      have hstep : fr_iter s t =
          { Q := ((fr_iter s (t - 1)).Q - 1) / 2,
            R := (fr_iter s (t - 1)).R / 2 + 1 } := by
        rw [hsucc, fr_step_raw, ite_eq_right hR1, ite_eq_right hQ1]
      rw [hstep] at heq
      simp at heq
      omega
  have hInv : forall k : Nat, k ≤ t - 1 →
      (fr_iter s (t - 1 - k)).R % 2 = 0 ∧
        ((fr_iter s (t - 1 - k)).Q - (fr_iter s (t - 1 - k)).R) % 3 = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        simpa using hbase
    | succ k ih =>
        intro hk
        have hk' : k ≤ t - 1 := by omega
        have ihk := ih hk'
        have hjlt : t - 1 - (k + 1) < t := by omega
        have hQR : (fr_iter s (t - 1 - (k + 1))).R <
            (fr_iter s (t - 1 - (k + 1))).Q := h.2 _ hjlt
        have hRj : 0 < (fr_iter s (t - 1 - (k + 1))).R :=
          fr_iter_valid s hRpos _
        have hstepj : fr_iter s (t - 1 - (k + 1) + 1) =
            fr_step_raw (fr_iter s (t - 1 - (k + 1))).Q
              (fr_iter s (t - 1 - (k + 1))).R := by
          simp [fr_iter, fr_step]
        have hj : t - 1 - (k + 1) + 1 = t - 1 - k := by omega
        rw [hj] at hstepj
        have hQRnext : (fr_iter s (t - 1 - k)).R < (fr_iter s (t - 1 - k)).Q := h.2 _ (by omega)
        have hb := sec6_backstep_invariant
          (fr_iter s (t - 1 - (k + 1))).Q (fr_iter s (t - 1 - (k + 1))).R
          hRj hQR (by rw [← hstepj]; exact ihk.1) (by rw [← hstepj]; exact hQRnext)
          (by rw [← hstepj]; exact ihk.2)
        exact hb
  have h0 := hInv (t - 1) (by omega)
  have hzero : t - 1 - (t - 1) = 0 := by omega
  rw [hzero] at h0
  have h0' : s.R % 2 = 0 := by simpa [fr_iter] using h0.1
  omega

/-- The crossing gap: after a first crossing the crossing point is (r-1,r) or (r,r). -/
theorem sec6_firstCross_gap (s : FRState) (hR : 0 < s.R) (t : Nat) (ht : 0 < t)
    (h : isFirstCross s t) :
    (fr_iter s t).Q = (fr_iter s t).R ∨ (fr_iter s t).Q + 1 = (fr_iter s t).R := by
  have hpred := sec6_firstCross_pred_oddEven s t ht h
  have hsucc : fr_iter s t =
      fr_step_raw (fr_iter s (t - 1)).Q (fr_iter s (t - 1)).R := by
    have ht' : t = (t - 1) + 1 := by omega
    rw [ht']
    simp [fr_iter, fr_step]
  have hR1 : Not ((fr_iter s (t - 1)).R % 2 = 1) := by omega
  have hQ1 : Not ((fr_iter s (t - 1)).Q % 2 = 0) := by omega
  have hstep : fr_iter s t =
      { Q := ((fr_iter s (t - 1)).Q - 1) / 2,
        R := (fr_iter s (t - 1)).R / 2 + 1 } := by
    rw [hsucc, fr_step_raw, ite_eq_right hR1, ite_eq_right hQ1]
  have hq : ((fr_iter s (t - 1)).Q - 1) / 2 = (fr_iter s t).Q := by rw [hstep]
  have hr : (fr_iter s (t - 1)).R / 2 + 1 = (fr_iter s t).R := by rw [hstep]
  have hpredlt : (fr_iter s (t - 1)).R < (fr_iter s (t - 1)).Q :=
    h.2 (t - 1) (by omega)
  have hRtpos : 0 < (fr_iter s (t - 1)).R := fr_iter_valid s hR (t - 1)
  have hcross : (fr_iter s t).Q ≤ (fr_iter s t).R := h.1
  omega

/-- Lemma 6.5 consequence: with odd initial R and t > 0, the first crossing is (r-1,r). -/
theorem sec6_firstCross_eq_succ_of_R_odd (s : FRState) (hR : 0 < s.R)
    (hRodd : s.R % 2 = 1) (t : Nat) (ht : 0 < t) (h : isFirstCross s t) :
    (fr_iter s t).Q + 1 = (fr_iter s t).R := by
  have hgap := sec6_firstCross_gap s hR t ht h
  have hne := sec6_firstCross_ne_of_R_odd s hR hRodd t ht h
  rcases hgap with hEq | hSucc
  · exact absurd hEq hne
  · exact hSucc

/-- First crossing from a standard FR initial state (n odd, n >= 5) is (r-1,r). -/
theorem sec6_firstCross_fr_init_succ (n : Nat) (hn : n % 2 = 1) (hn5 : 5 ≤ n)
    (t : Nat) (h : isFirstCross (fr_init n hn) t) :
    (fr_iter (fr_init n hn) t).Q + 1 = (fr_iter (fr_init n hn) t).R := by
  have hR : 0 < (fr_init n hn).R := by simp [fr_init]
  have hRodd : (fr_init n hn).R % 2 = 1 := by simp [fr_init]
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · subst h0
      simp [isFirstCross, fr_init, fr_iter] at h
      omega
    · exact hp
  exact sec6_firstCross_eq_succ_of_R_odd _ hR hRodd t ht h

/-- Lemma 6.5, paper form: a first crossing of a standard initial orbit with Q = R
can only be the state (1,1) (equivalently n0 = 3, t = 0). -/
theorem sec6_firstCross_fr_init_eq_one_one (n : Nat) (hn : n % 2 = 1) (t : Nat)
    (h : isFirstCross (fr_init n hn) t)
    (heq : (fr_iter (fr_init n hn) t).Q = (fr_iter (fr_init n hn) t).R) :
    (fr_iter (fr_init n hn) t).Q = 1 ∧
      (fr_iter (fr_init n hn) t).R = 1 := by
  have hR : 0 < (fr_init n hn).R := by simp [fr_init]
  have hRodd : (fr_init n hn).R % 2 = 1 := by simp [fr_init]
  by_cases ht : t = 0
  · subst ht
    dsimp [fr_iter] at heq ⊢
    simp [fr_init] at heq ⊢
    omega
  · have hpos : 0 < t := by omega
    exact absurd heq (sec6_firstCross_ne_of_R_odd _ hR hRodd t hpos h)

/-- Lemma 6.6 (algebraic closed forms) for standard initial states n >= 5. -/
theorem sec6_firstCross_neighbourhood (n : Nat) (hn : n % 2 = 1) (hn5 : 5 ≤ n)
    (t : Nat) (h : isFirstCross (fr_init n hn) t) :
    (fr_iter (fr_init n hn) (t - 1)).Q =
        2 * (fr_iter (fr_init n hn) t).R - 1 ∧
    (fr_iter (fr_init n hn) (t - 1)).R =
        2 * (fr_iter (fr_init n hn) t).R - 2 ∧
    (fr_iter (fr_init n hn) t).Q = (fr_iter (fr_init n hn) t).R - 1 ∧
    ((fr_iter (fr_init n hn) t).R % 2 = 0 →
      (fr_iter (fr_init n hn) (t + 1)).Q =
          (fr_iter (fr_init n hn) t).R / 2 - 1 ∧
      (fr_iter (fr_init n hn) (t + 1)).R =
          (fr_iter (fr_init n hn) t).R / 2 + 1) ∧
    ((fr_iter (fr_init n hn) t).R % 2 = 1 →
      (fr_iter (fr_init n hn) (t + 1)).Q =
          3 * (fr_iter (fr_init n hn) t).R - 3 ∧
      (fr_iter (fr_init n hn) (t + 1)).R =
          3 * (fr_iter (fr_init n hn) t).R + 1) := by
  set s := fr_init n hn with hs
  set r := (fr_iter s t).R with hr
  have hR : 0 < s.R := by simp [s, fr_init]
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hp
    · subst h0
      simp [isFirstCross, fr_init, fr_iter, s] at h
      omega
    · exact hp
  have hpred := sec6_firstCross_pred_oddEven s t ht h
  have hsucc : fr_iter s t =
      fr_step_raw (fr_iter s (t - 1)).Q (fr_iter s (t - 1)).R := by
    have ht' : t = (t - 1) + 1 := by omega
    rw [ht']
    simp [fr_iter, fr_step]
  have hR1 : Not ((fr_iter s (t - 1)).R % 2 = 1) := by omega
  have hQ1 : Not ((fr_iter s (t - 1)).Q % 2 = 0) := by omega
  have hstep : fr_iter s t =
      { Q := ((fr_iter s (t - 1)).Q - 1) / 2,
        R := (fr_iter s (t - 1)).R / 2 + 1 } := by
    rw [hsucc, fr_step_raw, ite_eq_right hR1, ite_eq_right hQ1]
  have hq : ((fr_iter s (t - 1)).Q - 1) / 2 = (fr_iter s t).Q := by rw [hstep]
  have hrr : (fr_iter s (t - 1)).R / 2 + 1 = (fr_iter s t).R := by rw [hstep]
  have hgap : (fr_iter s t).Q + 1 = (fr_iter s t).R := by
    have h' : isFirstCross (fr_init n hn) t := by simpa [hs] using h
    have hg := sec6_firstCross_fr_init_succ n hn hn5 t h'
    simpa [hs] using hg
  have hRtpos : 0 < (fr_iter s t).R := fr_iter_valid s hR t
  have hq_r : (fr_iter s t).Q = (fr_iter s t).R - 1 := by omega
  have hpredQ : (fr_iter s (t - 1)).Q = 2 * (fr_iter s t).R - 1 := by omega
  have hpredR : (fr_iter s (t - 1)).R = 2 * (fr_iter s t).R - 2 := by omega
  have hsucc_step : fr_iter s (t + 1) =
      fr_step_raw (fr_iter s t).Q (fr_iter s t).R := by
    simp [fr_iter, fr_step]
  refine And.intro hpredQ (And.intro hpredR (And.intro hq_r ?_))
  constructor
  · intro heven
    have heven' : (fr_iter s t).R % 2 = 0 := by simpa [hr] using heven
    have h1 : fr_iter s (t + 1) =
        { Q := ((fr_iter s t).Q - 1) / 2,
          R := (fr_iter s t).R / 2 + 1 } := by
      rw [hsucc_step, fr_step_raw,
        ite_eq_right (by omega : Not ((fr_iter s t).R % 2 = 1)),
        ite_eq_right (by omega : Not ((fr_iter s t).Q % 2 = 0))]
    rw [h1]
    constructor <;> simp <;> omega
  · intro hodd
    have hodd' : (fr_iter s t).R % 2 = 1 := by simpa [hr] using hodd
    have h1 : fr_iter s (t + 1) =
        { Q := 3 * (fr_iter s t).Q, R := 3 * (fr_iter s t).R + 1 } := by
      rw [hsucc_step, fr_step_raw, ite_eq_left hodd']
    rw [h1]
    constructor <;> simp <;> omega
/-- Definition 6.7: `z(Q,R) = R / (Q-R)^2`.
At `Q = R` the real division in Lean is totalized to zero; all crossing
formulas below are evaluated only at points with `Q ≠ R`. -/
@[expose]
noncomputable def fr_z (Q R : Nat) : ℝ :=
  (R : ℝ) / ((Q : ℝ) - (R : ℝ)) ^ 2
/-- The second-order finite difference `Δ₂` at a crossing with parameter `r`
(equation (6.3) of the paper). -/
@[expose]
noncomputable def fr_delta2 (r : Nat) : ℝ :=
  if r % 2 = 0 then ((r : ℝ) - 14) / 8
  else (3 * (r : ℝ) - 31) / 16
/-- The arithmetic concavity condition `Δ₂ ≤ 0`, written as the parity-sensitive
bound from Theorem 6.9: even `r` must satisfy `r ≤ 14`, odd `r` must satisfy
`r ≤ 9`. -/
@[expose]
def fr_concavity_bound (r : Nat) : Prop :=
  (r % 2 = 0 ∧ r ≤ 14) ∨ (r % 2 = 1 ∧ r ≤ 9)
/-- Theorem 6.8, even branch, written with `r = 2q`. The three terms are the
values of `z` at the crossing predecessor, crossing point and successor. -/
theorem fr_z_delta2_even (q : Nat) (hq : 0 < q) :
    fr_z (4 * q - 1) (4 * q - 2) - 2 * fr_z (2 * q - 1) (2 * q) +
        fr_z (q - 1) (q + 1) = fr_delta2 (2 * q) := by
  have hq1 : 1 ≤ q := hq
  have h1 : ((4 * q - 1 : Nat) : ℝ) = 4 * (q : ℝ) - 1 := by
    have hh : 1 ≤ 4 * q := by omega
    rw [Nat.cast_sub hh]
    push_cast
    ring
  have h2 : ((4 * q - 2 : Nat) : ℝ) = 4 * (q : ℝ) - 2 := by
    have hh : 2 ≤ 4 * q := by omega
    rw [Nat.cast_sub hh]
    push_cast
    ring
  have h3 : ((2 * q - 1 : Nat) : ℝ) = 2 * (q : ℝ) - 1 := by
    have hh : 1 ≤ 2 * q := by omega
    rw [Nat.cast_sub hh]
    push_cast
    ring
  have h4 : ((q - 1 : Nat) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub hq1]
    push_cast
    ring
  have hmod : (2 * q) % 2 = 0 := by omega
  simp only [fr_z, fr_delta2]
  rw [ite_eq_left hmod, h1, h2, h3, h4]
  push_cast
  norm_num
  field_simp
  ring

/-- Theorem 6.8, odd branch, written with `r = 2q + 1`. -/
theorem fr_z_delta2_odd (q : Nat) :
    fr_z (4 * q + 1) (4 * q) - 2 * fr_z (2 * q) (2 * q + 1) +
        fr_z (6 * q) (6 * q + 4) = fr_delta2 (2 * q + 1) := by
  have hodd : (2 * q + 1) % 2 ≠ 0 := by omega
  simp only [fr_z, fr_delta2]
  rw [ite_eq_right hodd]
  push_cast
  field_simp
  ring

/-- Theorem 6.9 (algebraic part): `Δ₂ ≤ 0` is equivalent to the
parity-sensitive concavity bounds `r ≤ 14` for even `r` and `r ≤ 9` for odd
`r`. -/
theorem fr_delta2_nonpos_iff (r : Nat) (hr : 1 ≤ r) :
    fr_delta2 r ≤ 0 ↔ fr_concavity_bound r := by
  unfold fr_delta2 fr_concavity_bound
  by_cases heven : r % 2 = 0
  · have hodd : ¬ r % 2 = 1 := by omega
    rw [ite_eq_left heven]
    simp [heven]
    constructor
    · intro h
      have hreal : (r : ℝ) ≤ 14 := by linarith
      exact_mod_cast hreal
    · intro h
      have hreal : (r : ℝ) ≤ 14 := by exact_mod_cast h
      linarith
  · have hodd : r % 2 = 1 := by omega
    rw [ite_eq_right heven]
    simp [hodd]
    constructor
    · intro h
      have hreal : 3 * (r : ℝ) ≤ 31 := by linarith
      have hnat : 3 * r ≤ 31 := by exact_mod_cast hreal
      omega
    · intro h
      have hreal : (r : ℝ) ≤ 9 := by exact_mod_cast h
      linarith
/--
Part I · Open conjecture 1 (Conjecture 6.10):
**the Concavity Conjecture for the FR Phase‑Transition Function**.

For an odd initial value `n ≥ 5`, if `t` is the first crossing time, then the
crossing parameter `r = R_t` satisfies `r ≤ 14` in the even case or `r ≤ 9`
in the odd case. This proposition is only defined as a `Prop`; it is neither
an axiom nor a theorem proved in Part I.
-/
@[expose]
def concavityConjecture : Prop :=
  ∀ (n : Nat) (hn : n % 2 = 1), 5 ≤ n →
    ∀ t : Nat, isFirstCross (fr_init n hn) t →
      fr_concavity_bound ((fr_iter (fr_init n hn) t).R)

-- ============================================================================
-- Part I · Paper 1, Section 8: Limit truncation and its conjecture
-- ============================================================================

/-- `L` is a stable positive limit candidate for the FR potential on orbit `s`. -/
@[expose]
noncomputable def fr_stable_positive_limit (s : FRState) (L : ℝ) : Prop :=
  0 < L ∧ Filter.Tendsto (fun t : Nat => fr_x (fr_iter s t)) Filter.atTop (nhds L)

/-- `L > 0` is an unstable limit candidate: if the orbit approaches `L`, then
some finite iteration already satisfies `x < L`. -/
@[expose]
noncomputable def fr_unstable_limit_candidate (s : FRState) (L : ℝ) : Prop :=
  0 < L ∧ (Filter.Tendsto (fun t : Nat => fr_x (fr_iter s t)) Filter.atTop (nhds L) →
    ∃ t : Nat, fr_x (fr_iter s t) < L)

/-- Definition 8.2: the orbit has FR limit truncation when every positive limit
candidate is unstable and `x = 0` is attained in finitely many steps. -/
@[expose]
noncomputable def fr_limit_truncation (s : FRState) : Prop :=
  (∀ L : ℝ, 0 < L → fr_unstable_limit_candidate s L) ∧
    ∃ t : Nat, (fr_iter s t).Q = 0 ∧ fr_x (fr_iter s t) = 0

/--
Part I · Open conjecture 2 (Conjecture 8.3):
**the conjecture on Limit Truncation of FR Potential Function x = Q/R**.

For every odd initial value `n ≥ 5` (the standard FR initial state has `R = 1`
and automatically `Q = (n-1)/2 > 1`), the orbit potential satisfies
`fr_limit_truncation`: every positive limit candidate is unstable, and `x = 0`
is attained in finitely many steps. This is only a `Prop`; it is not an axiom
and is not a theorem proved in Part I.
-/
@[expose]
noncomputable def limitTruncationConjecture : Prop :=
  ∀ (n : Nat) (hn : n % 2 = 1), 5 ≤ n →
    fr_limit_truncation (fr_init n hn)

-- ============================================================================
-- Part I · Conditional finale: the two conjectures imply the Collatz conjecture
-- ============================================================================

/-- The Collatz conjecture: every positive integer reaches `1` after finitely
many iterations of the Collatz map. -/
@[expose]
def collatzConjecture : Prop :=
  ∀ n : Nat, 0 < n → ∃ t : Nat, collatz_iter n t = 1

set_option maxRecDepth 12000 in
/--
Finite check needed after the Concavity Conjecture bounds the first-crossing
parameter `r`: for every `1 ≤ r ≤ 14`, the integer represented by the crossing
state `(r-1, r)`, namely `3r - 2`, reaches `1` within `106` Collatz steps.
The worst case in this range is `r = 11`, i.e. `3r - 2 = 31`.
-/
private theorem collatz_iter_three_mul_sub_two_of_le_fourteen (r : Nat)
    (hr1 : 1 ≤ r) (hr14 : r ≤ 14) :
    ∃ t : Nat, collatz_iter (3 * r - 2) t = 1 := by
  have h106 : collatz_iter (3 * r - 2) 106 = 1 ∨
      collatz_iter (3 * r - 2) 106 = 2 ∨
      collatz_iter (3 * r - 2) 106 = 4 := by
    interval_cases r <;> decide
  rcases h106 with h | h | h
  · exact ⟨106, h⟩
  · refine ⟨107, ?_⟩
    rw [show 107 = 106 + 1 by omega, collatz_iter_add, h]
    decide
  · refine ⟨108, ?_⟩
    rw [show 108 = 106 + 2 by omega, collatz_iter_add, h]
    decide

/--
**Conditional odd-orbit theorem.**  Assume
`concavityConjecture` and `limitTruncationConjecture` from Part I.  Then every
odd integer `n ≥ 5` reaches `1` in finitely many Collatz steps.

Proof outline:
1. `limitTruncationConjecture` gives a time `t` with `Q_t = 0`.  Since the
   initial state has `Q_0 > R_0` and `Q_t = 0 ≤ R_t`, a first crossing time
   `t_c` exists.
2. `sec6_firstCross_fr_init_succ` gives `Q_{t_c} = r - 1`, `R_{t_c} = r`.
3. `concavityConjecture` gives `fr_concavity_bound r`, hence `r ≤ 14`.
4. The crossing state represents `3r - 2`; by
   `collatz_iter_three_mul_sub_two_of_le_fourteen`, it reaches `1` within
   `106` steps.
5. Pointwise FR–Collatz equivalence transports this back to the orbit of `n`.
-/
theorem collatz_iter_eq_one_of_odd_ge_five
    (hConc : concavityConjecture) (hLimit : limitTruncationConjecture)
    {n : Nat} (hnOdd : n % 2 = 1) (hn5 : 5 ≤ n) :
    ∃ t : Nat, collatz_iter n t = 1 := by
  let s0 := fr_init n hnOdd
  have hR0 : 0 < s0.R := by simp [s0, fr_init]
  have hdecomp : fr_decomp n s0 := by
    dsimp [s0]
    exact fr_init_correct n hnOdd
  have hlim : fr_limit_truncation s0 := hLimit n hnOdd hn5
  rcases hlim.2 with ⟨t0, hQt0, _⟩
  have hRt0 : 0 < (fr_iter s0 t0).R := fr_iter_valid s0 hR0 t0
  have hex : ∃ t : Nat, (fr_iter s0 t).Q ≤ (fr_iter s0 t).R :=
    ⟨t0, by omega⟩
  let tc := Nat.find hex
  have htc_le : (fr_iter s0 tc).Q ≤ (fr_iter s0 tc).R := Nat.find_spec hex
  have hfirst : isFirstCross s0 tc := by
    refine ⟨htc_le, ?_⟩
    intro j hj
    have hnot : ¬ (fr_iter s0 j).Q ≤ (fr_iter s0 j).R := by
      intro hle
      have hle' : tc ≤ j := Nat.find_min' hex hle
      omega
    omega
  have hsucc : (fr_iter s0 tc).Q + 1 = (fr_iter s0 tc).R := by
    dsimp [s0]
    exact sec6_firstCross_fr_init_succ n hnOdd hn5 tc hfirst
  let r := (fr_iter s0 tc).R
  have hrpos : 1 ≤ r := by
    have := fr_iter_valid s0 hR0 tc
    dsimp [r]
    omega
  have hbound : fr_concavity_bound r := hConc n hnOdd hn5 tc hfirst
  have hrle : r ≤ 14 := by
    rcases hbound with ⟨_, hle⟩ | ⟨_, hle⟩ <;> omega
  obtain ⟨k, hsmall⟩ :=
    collatz_iter_three_mul_sub_two_of_le_fourteen r hrpos hrle
  have hntc : collatz_iter n tc = 3 * r - 2 := by
    have hval := n_of_fr_iter s0 n hdecomp tc
    unfold n_of at hval
    have hQ : (fr_iter s0 tc).Q = r - 1 := by omega
    have hR : (fr_iter s0 tc).R = r := rfl
    rw [hQ, hR] at hval
    omega
  refine ⟨tc + k, ?_⟩
  rw [collatz_iter_add, hntc, hsmall]

/--
**Conditional finale of Part I.**  If both open conjectures of the first paper
hold — the Concavity Conjecture for the FR Phase‑Transition Function and the
conjecture on Limit Truncation of FR Potential Function x = Q/R — then the
Collatz conjecture holds for every positive integer.

Even positive integers reduce to `n / 2`; the odd values `1` and `3` are
checked directly; every odd `n ≥ 5` is handled by
`collatz_iter_eq_one_of_odd_ge_five`. -/
theorem collatzConjecture_of_conjectures
    (hConc : concavityConjecture) (hLimit : limitTruncationConjecture) :
    collatzConjecture := by
  intro n hnpos
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have hhalfpos : 0 < n / 2 := by omega
      have hhalflt : n / 2 < n := by omega
      obtain ⟨t, ht⟩ := ih (n / 2) hhalflt hhalfpos
      have hstep1 : collatz_iter n 1 = n / 2 := by
        simp [collatz_iter, collatz, heven]
      refine ⟨1 + t, ?_⟩
      rw [collatz_iter_add, hstep1, ht]
    · by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      · by_cases hn3 : n = 3
        · subst n
          exact ⟨7, by decide⟩
        · have hn5 : 5 ≤ n := by omega
          exact collatz_iter_eq_one_of_odd_ge_five hConc hLimit hodd hn5


-- ============================================================================
-- PART II · SECOND PAPER (PAPER 2)
-- FR Decoupling-by-Bisection Framework, Continued:
-- A Study of the Collatz Map via Layer Topology
-- ============================================================================
--
-- This part follows Part I and reuses the FR state transition, `fr_iter`,
-- `fr_x`, `isFirstCross`, `sec6_firstCross_*`, and related definitions and
-- theorems from above.
--
-- Main open conjecture of this part:
--   * `p2_residenceConjecture` (Conjecture 4.1)
--       the Level-wise maximum residence count conjecture: there is an
--       absolute constant C > 0 such that, for every layer m ≥ 3, every
--       Collatz orbit starting in layer m has cumulative residence count s_m
--       in layer m over every finite prefix bounded by u_m ≤ C m.
--
-- Reading guide:
--   1. Part I (above): FR dynamics, the potential, exclusion of cycles when
--      Q > 0, the boundedness bridge, and the conditional finale
--      `collatzConjecture_of_conjectures` (the two Part I conjectures imply
--      the Collatz conjecture);
--   2. Part II, Section 3: layer definitions, one-step exit from a layer,
--      residence counts, inflow/outflow and flow conservation;
--   3. Part II, Section 4: the Level-wise maximum residence count conjecture
--      and its empirical candidate C = 5;
--   4. Part II, Section 5: potential descent estimates, the large-number
--      synchronization lemma, and the conditional main theorem.
--
-- Notes: all conjectures are only defined as `Prop`s and are never used as
-- axioms. The finite scan 2^3 ≤ n < 2^37, regression fits, and frequency
-- plots in the paper are not recomputed here; Barina's verification below
-- 2^68 is likewise not executed here, but enters as the explicit hypothesis
-- `hverify : p2_verifiedBelow (2^68)` of the conditional main theorem.
-- ============================================================================

/-- Section 3, Definition 3.1: the `m`-th layer is the half-open interval
`[2^m, 2^(m+1))` of natural numbers. -/
@[expose]
def p2_inLayer (m n : Nat) : Prop :=
  2 ^ m ≤ n ∧ n < 2 ^ (m + 1)

instance (m n : Nat) : Decidable (p2_inLayer m n) := by
  unfold p2_inLayer
  infer_instance

/-- Lemma 3.2 (odd branch): an odd integer in layer `m` maps into layer
`m+1` or layer `m+2`. -/
theorem p2_collatz_odd_jumps_layer {m n : Nat}
    (hn : p2_inLayer m n) (hodd : n % 2 = 1) :
    p2_inLayer (m + 1) (collatz n) ∨ p2_inLayer (m + 2) (collatz n) := by
  rcases hn with ⟨hlo, hhi⟩
  have hcol : collatz n = 3 * n + 1 := by
    unfold collatz
    rw [ite_eq_right (by omega)]
  have hp : (0 : Nat) < 2 ^ m := by positivity
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have h3 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
  have h4 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by rw [pow_succ]; ring
  have hlow : 2 ^ (m + 1) ≤ 3 * n + 1 := by omega
  have hup : 3 * n + 1 < 2 ^ (m + 3) := by omega
  rw [hcol]
  by_cases hmid : 3 * n + 1 < 2 ^ (m + 2)
  · left
    exact ⟨by simpa using hlow, hmid⟩
  · right
    exact ⟨by omega, by omega⟩

/-- Lemma 3.2 (even branch): an even integer in layer `m`, `m ≥ 1`, maps
into layer `m-1`. -/
theorem p2_collatz_even_step_layer {m n : Nat} (hm : 1 ≤ m)
    (hn : p2_inLayer m n) (heven : n % 2 = 0) :
    p2_inLayer (m - 1) (collatz n) := by
  rcases hn with ⟨hlo, hhi⟩
  have hcol : collatz n = n / 2 := by
    unfold collatz
    rw [ite_eq_left heven]
  have hm' : m = (m - 1) + 1 := by omega
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [hm']
    rw [pow_succ]
    ring
  have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hhalf : 2 * (n / 2) = n := by omega
  rcases hpow with hpow
  constructor
  · rw [hcol]
    omega
  · rw [hcol]
    omega

/-- Lemma 3.2 (single-step exit): for `m ≥ 1`, a single Collatz step from
layer `m` never stays in layer `m`. -/
theorem p2_collatz_step_leaves_layer {m n : Nat} (hm : 1 ≤ m)
    (hn : p2_inLayer m n) :
    ¬ p2_inLayer m (collatz n) := by
  intro hnext
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · have h := p2_collatz_even_step_layer hm hn heven
    rcases h with ⟨hlo, hhi⟩
    rcases hnext with ⟨hlo', _⟩
    have hm' : m = (m - 1) + 1 := by omega
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [hm']
      rw [pow_succ]
      ring
    omega
  · rcases p2_collatz_odd_jumps_layer hn hodd with h | h
    · rcases h with ⟨hlo, hhi⟩
      rcases hnext with ⟨_, hhi'⟩
      have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
      omega
    · rcases h with ⟨hlo, _⟩
      rcases hnext with ⟨_, hhi'⟩
      have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
      omega

/-- Number of times among `t = 0, …, T-1` that `collatz_iter n t` belongs
to layer `m`.  This is the paper's layer residence count truncated at time `T`. -/
@[expose]
def p2_visits (m n : Nat) (T : Nat) : Nat :=
  Nat.rec 0
    (fun t ih => ih + if p2_inLayer m (collatz_iter n t) then 1 else 0)
    T

/-- Number of single-step entrances into layer `m` among `t < T`. -/
@[expose]
def p2_inflow (m n : Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => p2_inflow m n T +
      if 1 ≤ T ∧ p2_inLayer m (collatz_iter n T) ∧
          ¬ p2_inLayer m (collatz_iter n (T - 1)) then 1 else 0

/-- Number of single-step exits from layer `m` among `t < T`. -/
@[expose]
def p2_outflow (m n : Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => p2_outflow m n T +
      if p2_inLayer m (collatz_iter n T) ∧
          ¬ p2_inLayer m (collatz_iter n (T + 1)) then 1 else 0

@[simp] theorem p2_visits_zero (m n : Nat) : p2_visits m n 0 = 0 := rfl
@[simp] theorem p2_inflow_zero (m n : Nat) : p2_inflow m n 0 = 0 := rfl
@[simp] theorem p2_outflow_zero (m n : Nat) : p2_outflow m n 0 = 0 := rfl

theorem p2_visits_succ (m n T : Nat) :
    p2_visits m n (T + 1) = p2_visits m n T +
      if p2_inLayer m (collatz_iter n T) then 1 else 0 := rfl

/-- Every visit to layer `m` (`m ≥ 1`) is followed immediately by an exit. -/
theorem p2_outflow_eq_visits {m n : Nat} (hm : 1 ≤ m) :
    ∀ T : Nat, p2_outflow m n T = p2_visits m n T := by
  intro T
  induction T with
  | zero => rfl
  | succ T ih =>
      rw [p2_visits_succ]
      change p2_outflow m n T +
          (if p2_inLayer m (collatz_iter n T) ∧
              ¬ p2_inLayer m (collatz_iter n (T + 1)) then 1 else 0) =
        p2_visits m n T +
          (if p2_inLayer m (collatz_iter n T) then 1 else 0)
      rw [ih]
      congr 1
      by_cases h : p2_inLayer m (collatz_iter n T)
      · have hout : ¬ p2_inLayer m (collatz_iter n (T + 1)) := by
          have hle := p2_collatz_step_leaves_layer hm h
          simpa [collatz_iter] using hle
        rw [ite_eq_left ⟨h, hout⟩, ite_eq_left h]
      · rw [ite_eq_right (by intro hh; exact h hh.1), ite_eq_right h]

/-- If the orbit starts outside layer `m` (`m ≥ 1`), then up to every finite
horizon its residence count equals its inflow count and its outflow count.
This is the finite-prefix form of Lemma 3.12 (single-layer flow conservation).
The conclusion holds for every `T`, hence also for the complete finite orbit;
repetition-freeness is not needed for this counting identity, because a single
step can never remain in the same layer. -/
theorem p2_inflow_eq_visits {m n : Nat} (hm : 1 ≤ m)
    (hstart : ¬ p2_inLayer m n) :
    ∀ T : Nat, p2_visits m n T = p2_inflow m n T := by
  intro T
  induction T with
  | zero => rfl
  | succ T ih =>
      rw [p2_visits_succ]
      change p2_visits m n T +
          (if p2_inLayer m (collatz_iter n T) then 1 else 0) =
        p2_inflow m n T +
          (if 1 ≤ T ∧ p2_inLayer m (collatz_iter n T) ∧
              ¬ p2_inLayer m (collatz_iter n (T - 1)) then 1 else 0)
      rw [ih]
      congr 1
      cases T with
      | zero =>
          have h0 : ¬ p2_inLayer m (collatz_iter n 0) := by
            simpa [collatz_iter] using hstart
          rw [ite_eq_right h0, ite_eq_right (by omega)]
      | succ k =>
          by_cases h : p2_inLayer m (collatz_iter n (k + 1))
          · have hprev : ¬ p2_inLayer m (collatz_iter n (k + 1 - 1)) := by
              rw [show k + 1 - 1 = k by omega]
              intro hp
              have hle := p2_collatz_step_leaves_layer hm hp
              exact hle (by simpa [collatz_iter] using h)
            rw [ite_eq_left h, ite_eq_left ⟨by omega, h, hprev⟩]
          · rw [ite_eq_right h, ite_eq_right (by intro hh; exact h hh.2.1)]

theorem p2_flow_conservation {m n : Nat} (hm : 1 ≤ m)
    (hstart : ¬ p2_inLayer m n) :
    ∀ T : Nat,
      p2_visits m n T = p2_inflow m n T ∧
      p2_visits m n T = p2_outflow m n T := by
  intro T
  exact ⟨p2_inflow_eq_visits hm hstart T,
    (p2_outflow_eq_visits (m := m) (n := n) hm T).symm⟩

/--
Part II · Quantitative form of the Level-wise maximum residence count
conjecture.

`p2_residenceBound C` states that for every `m ≥ 3` and every integer `n` in
layer `m`, the orbit of `n` visits layer `m` at most `C * m` times in every
finite prefix `T`, i.e. `p2_visits m n T ≤ C * m`. For a finite orbit, having
this bound for every prefix is equivalent to bounding the total residence
count, so this is a precise counting version of `u_m ≤ C m` in the paper.
-/
@[expose]
def p2_residenceBound (C : Nat) : Prop :=
  0 < C ∧ ∀ m : Nat, 3 ≤ m → ∀ n : Nat, p2_inLayer m n →
    ∀ T : Nat, p2_visits m n T ≤ C * m

/--
Part II · Main open conjecture (Conjecture 4.1):
**the Level-wise maximum residence count conjecture**.

There exists an absolute constant `C`, independent of the layer index `m`,
such that `p2_residenceBound C` holds for every `m ≥ 3`. This proposition is
only defined as a `Prop`; it is not proved in Part II, and the conditional
main theorems take it as a hypothesis.
-/
@[expose]
def p2_residenceConjecture : Prop :=
  ∃ C : Nat, p2_residenceBound C

/--
The empirical candidate `C = 5` from the numerical table, formalized as a
separate proposition. It is the specialization of the Level-wise maximum
residence count conjecture to `C = 5`, not a proved theorem; the conditional
theorem `p2_reaches_one_conditional_five` derives its conclusion with this
statement as a hypothesis.
-/
@[expose]
def p2_empiricalBoundFive : Prop := p2_residenceBound 5

/-- Splitting an orbit prefix at time `t`. -/
theorem p2_visits_add (m n t s : Nat) :
    p2_visits m n (t + s) = p2_visits m n t + p2_visits m (collatz_iter n t) s := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hadd : t + (s + 1) = (t + s) + 1 := by omega
      rw [hadd, p2_visits_succ, ih, p2_visits_succ]
      rw [collatz_iter_add]
      omega

/-- No visits before the first visit. -/
theorem p2_visits_eq_zero_of_no_visit {m n T : Nat}
    (h : ∀ k : Nat, k < T → ¬ p2_inLayer m (collatz_iter n k)) :
    p2_visits m n T = 0 := by
  induction T with
  | zero => rfl
  | succ T ih =>
      rw [p2_visits_succ]
      have hT : ¬ p2_inLayer m (collatz_iter n T) := h T (Nat.lt_succ_self T)
      have hprev : ∀ k : Nat, k < T → ¬ p2_inLayer m (collatz_iter n k) :=
        fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self T))
      rw [ih hprev, ite_eq_right hT]

/-- Under Conjecture 4.1, an arbitrary orbit (not necessarily starting in the
layer) makes at most `C * m` visits to layer `m ≥ 3` during any finite prefix.
This is the global form actually used in the Section 5 estimate.  The
hypothesis `htfirst` says that `t` is the first visit time to the layer. -/
theorem p2_global_visits_bound {C : Nat} (hC : p2_residenceBound C)
    {m n : Nat} (hm : 3 ≤ m) (t : Nat)
    (ht : p2_inLayer m (collatz_iter n t))
    (htfirst : ∀ k : Nat, k < t → ¬ p2_inLayer m (collatz_iter n k)) :
    ∀ H : Nat, p2_visits m n H ≤ C * m := by
  intro H
  by_cases hHt : H ≤ t
  · have hzero : p2_visits m n H = 0 :=
      p2_visits_eq_zero_of_no_visit (fun k hk => htfirst k (by omega))
    rw [hzero]
    exact Nat.zero_le _
  · push Not at hHt
    obtain ⟨k, hkH⟩ : ∃ k, H = t + k := ⟨H - t, by omega⟩
    subst hkH
    rw [p2_visits_add]
    have hpre : p2_visits m n t = 0 := p2_visits_eq_zero_of_no_visit htfirst
    rw [hpre]
    have hrest : p2_visits m (collatz_iter n t) k ≤ C * m :=
      (hC.2 m hm (collatz_iter n t) ht k)
    omega

-- ============================================================================
-- Section 5, analytic core: potential drop estimates after the first crossing
-- ============================================================================

theorem p2_fr_x_nonneg (s : FRState) (hR : 0 < s.R) : 0 ≤ fr_x s := by
  rw [fr_x]
  have hRreal : (0 : ℝ) < (s.R : ℝ) := by exact_mod_cast hR
  positivity

theorem p2_fr_x_lt_one_iff (s : FRState) (hR : 0 < s.R) :
    fr_x s < 1 ↔ s.Q < s.R := by
  rw [fr_x]
  have hRreal : (0 : ℝ) < (s.R : ℝ) := by exact_mod_cast hR
  rw [div_lt_one hRreal]
  exact Nat.cast_lt

/-- Lemma 5.10 (step estimate): once `x < 1`, every FR step decreases the
potential by strictly less than `3 / R`.  This includes the `Q = 0` case
(where the decrease is zero) and both parities of `R`. -/
theorem p2_x_drop_lt_three_div_R (s : FRState) (hR : 0 < s.R)
    (hx : fr_x s < 1) :
    fr_x s - fr_x (fr_step s) < 3 / (s.R : ℝ) := by
  have hRreal : (0 : ℝ) < (s.R : ℝ) := by exact_mod_cast hR
  have hxnonneg : 0 ≤ fr_x s := p2_fr_x_nonneg s hR
  by_cases hRodd : s.R % 2 = 1
  · have hstep : fr_step s = ⟨3 * s.Q, 3 * s.R + 1⟩ := by
      rw [fr_step, fr_step_raw]
      simp [hRodd]
    have hdec : fr_x s - fr_x (fr_step s) =
        fr_x s / (3 * (s.R : ℝ) + 1) := by
      rw [hstep]
      exact fr_x_decrement_odd s.Q s.R hR
    rw [hdec]
    have hden : (0 : ℝ) < 3 * (s.R : ℝ) + 1 := by positivity
    have h1 : fr_x s / (3 * (s.R : ℝ) + 1) < 1 / (3 * (s.R : ℝ) + 1) :=
      div_lt_div_of_pos_right hx hden
    have h2 : (1 : ℝ) / (3 * (s.R : ℝ) + 1) ≤ 3 / (s.R : ℝ) := by
      rw [div_le_div_iff₀ hden hRreal]
      nlinarith
    exact lt_of_lt_of_le h1 h2
  · have hReven : s.R % 2 = 0 := by omega
    let r := s.R / 2
    have hrpos : 0 < r := by dsimp [r]; omega
    have hReq : s.R = 2 * r := by dsimp [r]; omega
    by_cases hQeven : s.Q % 2 = 0
    · let q := s.Q / 2
      have hQeq : s.Q = 2 * q := by dsimp [q]; omega
      have hstep : fr_step s = ⟨q, r⟩ := by
        rw [fr_step, fr_step_raw]
        simp [hRodd, hQeven, q, r]
      have hxs : fr_x s = fr_x ⟨2 * q, 2 * r⟩ := by
        simp [fr_x, hQeq, hReq]
      have hdec : fr_x s - fr_x (fr_step s) = 0 := by
        rw [hstep, hxs]
        exact fr_x_decrement_even_even q r hrpos
      rw [hdec]
      exact div_pos (by norm_num) hRreal
    · let q := s.Q / 2
      have hQeq : s.Q = 2 * q + 1 := by dsimp [q]; omega
      have hstep : fr_step s = ⟨q, r + 1⟩ := by
        rw [fr_step, fr_step_raw]
        simp [hRodd, hQeven, q, r]
        omega
      have hxs : fr_x s = fr_x ⟨2 * q + 1, 2 * r⟩ := by
        simp [fr_x, hQeq, hReq]
      have hdec : fr_x s - fr_x (fr_step s) =
          (2 * fr_x s + 1) / (2 * (r : ℝ) + 2) := by
        rw [hstep]
        conv_lhs => rw [hxs]
        conv_rhs => rw [hxs]
        exact fr_x_decrement_even_odd q r hrpos
      rw [hdec]
      have hnum : 2 * fr_x s + 1 < 3 := by linarith
      have hden : (0 : ℝ) < 2 * (r : ℝ) + 2 := by positivity
      have h1 : (2 * fr_x s + 1) / (2 * (r : ℝ) + 2) <
          3 / (2 * (r : ℝ) + 2) :=
        div_lt_div_of_pos_right hnum hden
      have h2 : (3 : ℝ) / (2 * (r : ℝ) + 2) < 3 / (s.R : ℝ) := by
        rw [hReq]
        push_cast
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hRreal]
      exact lt_trans h1 h2

/-- Crossed states have `Q < R`. -/
theorem p2_Q_lt_R_of_fr_x_lt_one (s : FRState) (hR : 0 < s.R)
    (hx : fr_x s < 1) : s.Q < s.R :=
  (p2_fr_x_lt_one_iff s hR).mp hx

/-- Lemma 5.11 (layer lower bound on `R`): if `x < 1` and the represented
integer lies in layer `m`, then `2^m < 3 R`. -/
theorem p2_two_pow_lt_three_mul_R (m : Nat) (s : FRState) (hR : 0 < s.R)
    (hx : fr_x s < 1) (hn : p2_inLayer m (n_of s)) :
    2 ^ m < 3 * s.R := by
  have hQR : s.Q < s.R := p2_Q_lt_R_of_fr_x_lt_one s hR hx
  rcases hn with ⟨hlo, _⟩
  unfold n_of at hlo
  omega

theorem p2_two_pow_div_three_lt_R (m : Nat) (s : FRState) (hR : 0 < s.R)
    (hx : fr_x s < 1) (hn : p2_inLayer m (n_of s)) :
    (2 : ℝ) ^ m / 3 < (s.R : ℝ) := by
  have hnat := p2_two_pow_lt_three_mul_R m s hR hx hn
  have hcast : ((2 : ℝ) ^ m) < 3 * (s.R : ℝ) := by
    have hnat' : ((2 : Nat) ^ m : ℝ) < 3 * (s.R : ℝ) := by exact_mod_cast hnat
    simpa using hnat'
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- Lemma 5.12 (per-layer drop bound): a step taken from a state in layer `m`
with `x < 1` lowers `x` by strictly less than `9 / 2^m`. -/
theorem p2_layer_drop_bound {m : Nat} {s : FRState} (hR : 0 < s.R)
    (hx : fr_x s < 1) (hn : p2_inLayer m (n_of s)) :
    fr_x s - fr_x (fr_step s) < 9 / (2 : ℝ) ^ m := by
  have h1 := p2_x_drop_lt_three_div_R s hR hx
  have hRreal : (0 : ℝ) < (s.R : ℝ) := by exact_mod_cast hR
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hRlower := p2_two_pow_div_three_lt_R m s hR hx hn
  have h2 : (3 : ℝ) / (s.R : ℝ) < 9 / (2 : ℝ) ^ m := by
    rw [div_lt_div_iff₀ hRreal hpow]
    nlinarith
  exact lt_trans h1 h2

/-- Iterated FR states satisfy the one-step recursion. -/
@[simp] theorem p2_fr_iter_succ (s : FRState) (t : Nat) :
    fr_iter s (t + 1) = fr_step (fr_iter s t) := rfl

/-- The potential telescopes along any finite FR orbit prefix. -/
theorem p2_sum_drops_eq (s : FRState) (H : Nat) :
    ∑ t ∈ Finset.range H,
        (fr_x (fr_iter s t) - fr_x (fr_iter s (t + 1))) =
      fr_x s - fr_x (fr_iter s H) := by
  simpa [fr_iter] using (Finset.sum_range_sub' (fun t : Nat => fr_x (fr_iter s t)) H)

/-- A state representing a positive integer stays positive, and its successor
represents one Collatz step. -/
theorem p2_n_of_pos (s : FRState) (hR : 0 < s.R) : 0 < n_of s := by
  unfold n_of
  omega

theorem p2_n_of_fr_step (s : FRState) (hR : 0 < s.R) :
    n_of (fr_step s) = collatz (n_of s) := by
  have hdecomp : fr_decomp (n_of s) s := by
    constructor
    · rfl
    · exact hR
  have h := fr_equivalence (n_of s) s hdecomp
  rcases h with ⟨heq, _⟩
  unfold n_of at heq ⊢
  exact Eq.symm heq

/-- Potential drop along the first `H` steps is bounded by the sum of the
per-layer weights `9 / 2^(log2 n_t)`. -/
theorem p2_prefix_drop_le_weightSum (s : FRState) (hR : 0 < s.R)
    (hx : fr_x s < 1) (H : Nat) :
    fr_x s - fr_x (fr_iter s H) ≤
      ∑ t ∈ Finset.range H,
        9 / (2 : ℝ) ^ (n_of (fr_iter s t)).log2 := by
  rw [← p2_sum_drops_eq s H]
  apply Finset.sum_le_sum
  intro t ht
  have hs_t : 0 < (fr_iter s t).R := fr_iter_valid s hR t
  have hx_t : fr_x (fr_iter s t) < 1 := by
    have hle := sec6_fr_x_iter_le s hR t
    exact lt_of_le_of_lt hle hx
  have hlog : (fr_iter s (t + 1)) = fr_step (fr_iter s t) := rfl
  rw [hlog]
  have hposn : n_of (fr_iter s t) ≠ 0 := by
    have := p2_n_of_pos (fr_iter s t) hs_t
    omega
  have hlayer : p2_inLayer (n_of (fr_iter s t)).log2 (n_of (fr_iter s t)) :=
    (Nat.log2_eq_iff hposn).mp rfl
  have hlt := p2_layer_drop_bound (m := (n_of (fr_iter s t)).log2)
    hs_t hx_t hlayer
  exact le_of_lt hlt

-- Finite geometric sums used in the paper's estimate.
/-- Identity for partial sums: `∑_{m=0}^{M} m / 2^m = 2 - (M+2)/2^M`. -/
theorem p2_sum_m_div_two_pow (M : Nat) :
    ∑ m ∈ Finset.range (M + 1), (m : ℝ) / (2 : ℝ) ^ m =
      2 - ((M : ℝ) + 2) / (2 : ℝ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hpow : (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M := by rw [pow_succ]; ring
      have hpos : (0 : ℝ) < 2 ^ M := by positivity
      rw [hpow]
      field_simp
      norm_num
      ring

/-- The finite tail from `m = 61` to any `M ≥ 61` (written as a shifted
range sum) is at most `62 / 2^60`. -/
theorem p2_sum_tail_le (M : Nat) (hM : 61 ≤ M) :
    ∑ x ∈ Finset.range (M + 1 - 61),
        ((61 + x : Nat) : ℝ) / (2 : ℝ) ^ (61 + x) ≤
      62 / (2 : ℝ) ^ 60 := by
  let N := M + 1 - 61
  have hNM : 61 + N = M + 1 := by dsimp [N]; omega
  have hsplit : ∑ x ∈ Finset.range N,
        ((61 + x : Nat) : ℝ) / (2 : ℝ) ^ (61 + x) =
      (∑ m ∈ Finset.range (M + 1), (m : ℝ) / (2 : ℝ) ^ m) -
        (∑ m ∈ Finset.range 61, (m : ℝ) / (2 : ℝ) ^ m) := by
    have htot := Finset.sum_range_add (fun m : Nat => (m : ℝ) / (2 : ℝ) ^ m) 61 N
    rw [hNM] at htot
    linarith
  rw [hsplit, p2_sum_m_div_two_pow M, p2_sum_m_div_two_pow 60]
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hfrac : (0 : ℝ) ≤ ((M : ℝ) + 2) / (2 : ℝ) ^ M := by positivity
  have h60 : (((60 : Nat) : ℝ) + 2) / (2 : ℝ) ^ 60 = 62 / (2 : ℝ) ^ 60 := by norm_num
  rw [h60]
  linarith

-- Grouping the individual drop bounds by layer.

theorem p2_inLayer_log2_iff {m n : Nat} (hn : n ≠ 0) :
    p2_inLayer m n ↔ n.log2 = m := by
  constructor
  · intro h
    exact (Nat.log2_eq_iff hn).mpr h
  · intro h
    exact (Nat.log2_eq_iff hn).mp h

theorem p2_log2_mono {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    a.log2 ≤ b.log2 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [Nat.le_log2 (by omega)]
  exact le_trans (Nat.log2_self_le (by omega)) hab

theorem p2_log2_le_self {n : Nat} (hn : 0 < n) : n.log2 ≤ n := by
  by_contra h
  have hlt : n < n.log2 := by omega
  have hmono : 2 ^ n ≤ 2 ^ n.log2 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_lt hlt)
  have hle : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by omega)
  have hself : n < 2 ^ n := Nat.lt_two_pow_self
  omega

theorem p2_collatz_pos {n : Nat} (hn : 0 < n) : 0 < collatz n := by
  unfold collatz
  split_ifs <;> omega

theorem p2_collatz_iter_pos {n : Nat} (hn : 0 < n) :
    ∀ k : Nat, 0 < collatz_iter n k := by
  intro k
  induction k with
  | zero => simpa [collatz_iter] using hn
  | succ k ih =>
      rw [collatz_iter]
      exact p2_collatz_pos ih

/-- A single Collatz step raises `⌊log₂ n⌋` by at most `2`. -/
theorem p2_log2_collatz_le {n : Nat} (hn : 0 < n) :
    (collatz n).log2 ≤ n.log2 + 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · have hc : collatz n = n / 2 := by
      unfold collatz
      rw [ite_eq_left heven]
    rw [hc]
    have hhalfpos : 0 < n / 2 := by omega
    have hhalfle : n / 2 ≤ n := Nat.div_le_self n 2
    have h1 := p2_log2_mono hhalfpos hhalfle
    omega
  · have hc : collatz n = 3 * n + 1 := by
      unfold collatz
      rw [ite_eq_right (by omega)]
    rw [hc]
    have hcpos : 0 < 3 * n + 1 := by omega
    have hbounds : 2 ^ n.log2 ≤ n ∧ n < 2 ^ (n.log2 + 1) :=
      (Nat.log2_eq_iff (by omega : n ≠ 0)).mp rfl
    have hlt : 3 * n + 1 < 2 ^ (n.log2 + 3) := by
      have hpow : 2 ^ (n.log2 + 3) = 4 * 2 ^ (n.log2 + 1) := by
        rw [show n.log2 + 3 = (n.log2 + 1) + 2 by omega, pow_add]
        ring
      rw [hpow]
      omega
    have hloglt : (3 * n + 1).log2 < n.log2 + 3 :=
      (Nat.log2_lt (by omega : 3 * n + 1 ≠ 0)).mpr hlt
    omega

/-- After `k` Collatz steps, `⌊log₂ n_k⌋ ≤ ⌊log₂ n_0⌋ + 2k`. -/
theorem p2_log2_collatz_iter_le (n : Nat) (hn : 0 < n) :
    ∀ k : Nat, (collatz_iter n k).log2 ≤ n.log2 + 2 * k := by
  intro k
  induction k with
  | zero => simp [collatz_iter]
  | succ k ih =>
      rw [collatz_iter_succ]
      have hpos := p2_collatz_iter_pos hn k
      have hstep := p2_log2_collatz_le hpos
      omega

/-- The per-layer weight `9 / 2^m`. -/
@[expose]
noncomputable def p2_weight (m : Nat) : ℝ := 9 / (2 : ℝ) ^ m

/-- Weighted sum of the residence counts of all layers up to `M`. -/
@[expose]
noncomputable def p2_weightedVisits (M n H : Nat) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), (p2_visits m n H : ℝ) * p2_weight m

/-- Weighted sum of the per-step layer bounds along a finite orbit prefix. -/
@[expose]
noncomputable def p2_orbitWeight (n H : Nat) : ℝ :=
  ∑ t ∈ Finset.range H, p2_weight (collatz_iter n t).log2

/-- A single positive integer belongs to exactly one layer, so the sum of
layer indicators against the weights selects the weight of its own layer. -/
theorem p2_indicator_weight_sum {n M : Nat} (hn : 0 < n) (hM : n.log2 ≤ M) :
    ∑ m ∈ Finset.range (M + 1),
        (((if p2_inLayer m n then (1 : Nat) else 0) : Nat) : ℝ) * p2_weight m =
      p2_weight n.log2 := by
  rw [Finset.sum_eq_single n.log2]
  · have htrue : p2_inLayer n.log2 n := (Nat.log2_eq_iff (by omega : n ≠ 0)).mp rfl
    simp [htrue]
  · intro m hm hne
    have hnot : ¬ p2_inLayer m n := by
      intro hcon
      exact hne ((p2_inLayer_log2_iff (by omega : n ≠ 0)).mp hcon).symm
    simp [hnot]
  · intro hnot
    exfalso
    apply hnot
    exact Finset.mem_range.mpr (by omega)

/-- The orbit weight equals the weighted sum of the layer residence counts. -/
theorem p2_orbitWeight_eq_weightedVisits {n M H : Nat} (hn : 0 < n)
    (hM : ∀ t : Nat, t < H → (collatz_iter n t).log2 ≤ M) :
    p2_orbitWeight n H = p2_weightedVisits M n H := by
  induction H with
  | zero =>
      simp [p2_orbitWeight, p2_weightedVisits]
  | succ H ih =>
      have hprev : ∀ t : Nat, t < H → (collatz_iter n t).log2 ≤ M :=
        fun t ht => hM t (Nat.lt_succ_of_lt ht)
      have ih' := ih hprev
      have hHle : (collatz_iter n H).log2 ≤ M := hM H (Nat.lt_succ_self H)
      have hHpos : 0 < collatz_iter n H := p2_collatz_iter_pos hn H
      have hWsucc : p2_weightedVisits M n (H + 1) =
          p2_weightedVisits M n H + p2_weight (collatz_iter n H).log2 := by
        unfold p2_weightedVisits
        simp_rw [p2_visits_succ]
        have hterm : ∀ m : Nat,
            (((p2_visits m n H +
                (if p2_inLayer m (collatz_iter n H) then 1 else 0) : Nat) : ℝ) *
                p2_weight m) =
              (p2_visits m n H : ℝ) * p2_weight m +
                (((if p2_inLayer m (collatz_iter n H) then (1 : Nat) else 0) : Nat) : ℝ) *
                  p2_weight m := by
          intro m
          push_cast
          ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        congr 1
        have hind := p2_indicator_weight_sum hHpos hHle
        -- `hind` sums over `m` with the same summand.
        simpa [p2_weightedVisits] using hind
      rw [p2_orbitWeight, Finset.sum_range_succ]
      change p2_orbitWeight n H + p2_weight (collatz_iter n H).log2 =
        p2_weightedVisits M n (H + 1)
      rw [hWsucc, ih']

/-- Under the residence conjecture, every layer `m ≥ 3` contributes at most
`C m` visits to any finite orbit prefix, regardless of the starting layer. -/
theorem p2_visits_le_of_residenceBound {C : Nat} (hC : p2_residenceBound C)
    {m n H : Nat} (hm : 3 ≤ m) (_hn : 0 < n) :
    p2_visits m n H ≤ C * m := by
  by_cases hpos : 0 < p2_visits m n H
  · have hex : ∃ t : Nat, p2_inLayer m (collatz_iter n t) := by
      by_contra hno
      push Not at hno
      have hz : p2_visits m n H = 0 :=
        p2_visits_eq_zero_of_no_visit (fun k hk => hno k)
      omega
    let t0 := Nat.find hex
    have ht0 : p2_inLayer m (collatz_iter n t0) := Nat.find_spec hex
    have ht0first : ∀ k : Nat, k < t0 → ¬ p2_inLayer m (collatz_iter n k) := by
      intro k hk hP
      have hle : t0 ≤ k := Nat.find_min' hex hP
      omega
    exact p2_global_visits_bound hC hm t0 ht0 ht0first H
  · omega

/-- The weighted residence counts are bounded by the finite geometric tail. -/
theorem p2_weightedVisits_le {C M n H : Nat} (hC : p2_residenceBound C)
    (hn : 0 < n)
    (hlower : ∀ t : Nat, t < H → 61 ≤ (collatz_iter n t).log2)
    (_hM : ∀ t : Nat, t < H → (collatz_iter n t).log2 ≤ M) (hM61 : 61 ≤ M) :
    p2_weightedVisits M n H ≤ (9 * (C : ℝ)) * (62 / (2 : ℝ) ^ 60) := by
  let N := M + 1 - 61
  have hNM : 61 + N = M + 1 := by dsimp [N]; omega
  have hcancel : ∀ m : Nat, m < 61 → p2_visits m n H = 0 := by
    intro m hm
    apply p2_visits_eq_zero_of_no_visit
    intro t ht hmem
    have hnz : collatz_iter n t ≠ 0 := by
      have hp := p2_collatz_iter_pos hn t
      omega
    have hlog : (collatz_iter n t).log2 = m :=
      (p2_inLayer_log2_iff hnz).mp hmem
    have hl := hlower t ht
    omega
  have hdecomp : p2_weightedVisits M n H =
      ∑ x ∈ Finset.range N,
        (p2_visits (61 + x) n H : ℝ) * p2_weight (61 + x) := by
    unfold p2_weightedVisits
    have htot := Finset.sum_range_add
      (fun m : Nat => (p2_visits m n H : ℝ) * p2_weight m) 61 N
    rw [hNM] at htot
    rw [htot]
    have hzero : ∑ m ∈ Finset.range 61, (p2_visits m n H : ℝ) * p2_weight m = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      rw [hcancel m (Finset.mem_range.mp hm)]
      simp
    rw [hzero, zero_add]
  rw [hdecomp]
  have hterm : ∀ x ∈ Finset.range N,
      (p2_visits (61 + x) n H : ℝ) * p2_weight (61 + x) ≤
        (C : ℝ) * ((61 + x : Nat) : ℝ) * p2_weight (61 + x) := by
    intro x hx
    have hxN : x < N := Finset.mem_range.mp hx
    have hmle : 61 + x ≤ M := by dsimp [N] at hxN; omega
    have hmge : 3 ≤ 61 + x := by omega
    have hvis : p2_visits (61 + x) n H ≤ C * (61 + x) :=
      p2_visits_le_of_residenceBound hC hmge hn
    have hvisR : (p2_visits (61 + x) n H : ℝ) ≤ (C : ℝ) * ((61 + x : Nat) : ℝ) := by
      exact_mod_cast hvis
    have hw : 0 ≤ p2_weight (61 + x) := by
      unfold p2_weight
      positivity
    exact mul_le_mul_of_nonneg_right hvisR hw
  have hsum := Finset.sum_le_sum hterm
  refine le_trans hsum ?_
  have hfactor : ∑ x ∈ Finset.range N,
        (C : ℝ) * ((61 + x : Nat) : ℝ) * p2_weight (61 + x) =
      (9 * (C : ℝ)) *
        ∑ x ∈ Finset.range N,
          ((61 + x : Nat) : ℝ) / (2 : ℝ) ^ (61 + x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    unfold p2_weight
    field_simp
  rw [hfactor]
  have htail : ∑ x ∈ Finset.range N,
        ((61 + x : Nat) : ℝ) / (2 : ℝ) ^ (61 + x) ≤ 62 / (2 : ℝ) ^ 60 :=
    p2_sum_tail_le M hM61
  have hcoef : 0 ≤ 9 * (C : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left htail hcoef
  simpa [mul_assoc] using this

/-- The main analytic estimate of Section 5: over any finite orbit prefix
which stays at or above layer `61`, the potential drop is at most
`558 C / 2^60`. -/
theorem p2_prefix_drop_le_of_residenceBound {C M : Nat}
    (hC : p2_residenceBound C) (s : FRState) (hR : 0 < s.R)
    (hx : fr_x s < 1) (H : Nat)
    (hlower : ∀ t : Nat, t < H → 61 ≤ (n_of (fr_iter s t)).log2)
    (hM : ∀ t : Nat, t < H → (n_of (fr_iter s t)).log2 ≤ M) (hM61 : 61 ≤ M) :
    fr_x s - fr_x (fr_iter s H) ≤ (558 * (C : ℝ)) / (2 : ℝ) ^ 60 := by
  have hdecomp : fr_decomp (n_of s) s := ⟨rfl, hR⟩
  have hiter : ∀ t : Nat, n_of (fr_iter s t) = collatz_iter (n_of s) t :=
    fun t => n_of_fr_iter s (n_of s) hdecomp t
  have hnpos : 0 < n_of s := p2_n_of_pos s hR
  have hdrop := p2_prefix_drop_le_weightSum s hR hx H
  have hiterR : ∀ t : Nat, n_of (fr_iter s t) = collatz_iter (n_of s) t := hiter
  have hdrop' : fr_x s - fr_x (fr_iter s H) ≤ p2_orbitWeight (n_of s) H := by
    unfold p2_orbitWeight
    refine le_trans hdrop (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro t ht
    rw [hiterR t]
    unfold p2_weight
    rfl
  have hlow' : ∀ t : Nat, t < H → 61 ≤ (collatz_iter (n_of s) t).log2 := by
    intro t ht
    simpa [hiter t] using hlower t ht
  have hM' : ∀ t : Nat, t < H → (collatz_iter (n_of s) t).log2 ≤ M := by
    intro t ht
    simpa [hiter t] using hM t ht
  have heq := p2_orbitWeight_eq_weightedVisits hnpos hM'
  have hw := p2_weightedVisits_le hC hnpos hlow' hM' hM61
  have hfinal : fr_x s - fr_x (fr_iter s H) ≤ (9 * (C : ℝ)) * (62 / (2 : ℝ) ^ 60) := by
    calc
      fr_x s - fr_x (fr_iter s H) ≤ p2_orbitWeight (n_of s) H := hdrop'
      _ = p2_weightedVisits M (n_of s) H := heq
      _ ≤ (9 * (C : ℝ)) * (62 / (2 : ℝ) ^ 60) := hw
  have hrewrite : (9 * (C : ℝ)) * (62 / (2 : ℝ) ^ 60) =
      (558 * (C : ℝ)) / (2 : ℝ) ^ 60 := by ring
  linarith

-- ============================================================================
-- Truncation times and the large-number synchronization lemma (Section 5)
-- ============================================================================

/-- `t` is the first time at which `Q` drops below `2^60`. -/
@[expose]
def p2_isFirstBelow (s : FRState) (t : Nat) : Prop :=
  (fr_iter s t).Q < 2 ^ 60 ∧ ∀ j : Nat, j < t → 2 ^ 60 ≤ (fr_iter s j).Q

theorem p2_exists_firstBelow {s : FRState} (hex : ∃ t : Nat, (fr_iter s t).Q < 2 ^ 60) :
    ∃ t : Nat, p2_isFirstBelow s t := by
  let P : Nat → Prop := fun t => (fr_iter s t).Q < 2 ^ 60
  have : DecidablePred P := fun t => by unfold P; infer_instance
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro j hj
  by_contra hlt
  push Not at hlt
  have hle : Nat.find hex ≤ j := Nat.find_min' hex hlt
  omega

set_option maxRecDepth 12000 in
/-- The real-valued synchronization estimate: if the crossing potential is
`1 - 1/r` with `r > 2^66`, and the potential loses at most `558 C / 2^60`
up to the truncation point, then the truncation state satisfies `n < 2^68`. -/
theorem p2_sync_real_estimate {C : Nat} (hCpos : 0 < C)
    (hCsmall : 559 * C < 2 ^ 59)
    {Q R : Nat}
    (hQlt : Q < 2 ^ 60)
    (hRpos : (0 : ℝ) < (R : ℝ))
    (hx_lower : 1 - 559 * (C : ℝ) / (2 : ℝ) ^ 60 ≤ (Q : ℝ) / (R : ℝ)) :
    n_of ⟨Q, R⟩ < 2 ^ 68 := by
  set Tr : ℝ := (2 : ℝ) ^ 60 with hTrdef
  have hTrpos : 0 < Tr := by dsimp [Tr]; positivity
  have hpowcast60 : ((2 ^ 60 : Nat) : ℝ) = (2 : ℝ) ^ 60 := by
    push_cast
    norm_num
  have hCrealpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCpos
  have hδpos : 0 < 559 * (C : ℝ) / Tr := by positivity
  have hδlt : 559 * (C : ℝ) / Tr < 1 / 2 := by
    apply (div_lt_iff₀ hTrpos).mpr
    have hsmall : ((559 * C : Nat) : ℝ) < ((2 ^ 59 : Nat) : ℝ) :=
      Nat.cast_lt.mpr hCsmall
    have hpow : ((2 ^ 59 : Nat) : ℝ) = Tr / 2 := by
      have hcast : ((2 ^ 59 : Nat) : ℝ) = (2 : ℝ) ^ 59 := by push_cast; norm_num
      rw [hcast]
      rw [hTrdef]
      rw [show (60 : Nat) = 59 + 1 by omega, pow_succ]
      ring
    rw [hpow] at hsmall
    push_cast at hsmall
    linarith
  set D : ℝ := 1 - 559 * (C : ℝ) / Tr with hDdef
  have hDpos : 0 < D := by rw [hDdef]; linarith
  have hx_lower' : D ≤ (Q : ℝ) / (R : ℝ) := by simpa [D] using hx_lower
  have hDR : D * (R : ℝ) ≤ (Q : ℝ) := by
    have := (le_div_iff₀ hRpos).mp hx_lower'
    linarith
  have hQcast : (Q : ℝ) < Tr := by
    rw [hTrdef, ← hpowcast60]
    exact Nat.cast_lt.mpr hQlt
  have hDRlt : D * (R : ℝ) < Tr := lt_of_le_of_lt hDR hQcast
  have hRbound : (R : ℝ) < Tr / D := by
    rw [lt_div_iff₀ hDpos]
    linarith
  have hInv : 1 / D ≤ 1 + 2 * (559 * (C : ℝ) / Tr) := by
    rw [div_le_iff₀ hDpos]
    rw [hDdef]
    have hTrne : Tr ≠ 0 := ne_of_gt hTrpos
    field_simp [hTrne]
    nlinarith [hδpos, hδlt]
  have hRbound2 : (R : ℝ) < Tr + 2 * (559 * (C : ℝ)) := by
    have h1 : Tr / D ≤ Tr * (1 + 2 * (559 * (C : ℝ) / Tr)) := by
      rw [div_eq_mul_one_div Tr D]
      exact mul_le_mul_of_nonneg_left hInv hTrpos.le
    have h2 : Tr * (1 + 2 * (559 * (C : ℝ) / Tr)) =
        Tr + 2 * (559 * (C : ℝ)) := by
      have hTrne : Tr ≠ 0 := ne_of_gt hTrpos
      field_simp [hTrne]
    linarith
  have hsmallR : 2 * (559 * (C : ℝ)) < Tr := by
    have hsmall : ((1118 * C : Nat) : ℝ) < ((2 ^ 60 : Nat) : ℝ) := by
      have hnat : 1118 * C < 2 ^ 60 := by
        have hpow2 : (2 : Nat) ^ 60 = 2 * 2 ^ 59 := by
          rw [show (60 : Nat) = 59 + 1 by omega, pow_succ]
          ring
        omega
      exact Nat.cast_lt.mpr hnat
    have hpow : ((2 ^ 60 : Nat) : ℝ) = Tr := by rw [hTrdef, hpowcast60]
    rw [hpow] at hsmall
    push_cast at hsmall
    linarith
  have hQRsum : 2 * (Q : ℝ) + (R : ℝ) < 3 * Tr + 2 * (559 * (C : ℝ)) := by
    linarith
  have hltTr : 3 * Tr + 2 * (559 * (C : ℝ)) < 4 * Tr := by linarith
  have h4Tr : 4 * Tr < (2 : ℝ) ^ 68 := by
    rw [hTrdef]
    have hpow : (2 : ℝ) ^ 68 = (2 : ℝ) ^ 8 * (2 : ℝ) ^ 60 := by
      rw [show (68 : Nat) = 8 + 60 by omega, pow_add]
    rw [hpow]
    have h8 : (2 : ℝ) ^ 8 = 256 := by norm_num
    rw [h8]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ 60 := by positivity
    linarith
  have hreal : (n_of ⟨Q, R⟩ : ℝ) < (2 : ℝ) ^ 68 := by
    have hncast : (n_of ⟨Q, R⟩ : ℝ) = 2 * (Q : ℝ) + (R : ℝ) := by
      unfold n_of
      push_cast
      ring
    rw [hncast]
    linarith
  have hpowcast68 : ((2 ^ 68 : Nat) : ℝ) = (2 : ℝ) ^ 68 := by
    push_cast
    norm_num
  rw [← hpowcast68] at hreal
  exact Nat.cast_lt.mp hreal

set_option maxRecDepth 12000 in
/-- Quantitative form of Lemma 5.13 (large-number synchronization): for a
standard initial odd integer `n ≥ 5`, if the first crossing has `r > 2^66`
and `t_s > t_c` is the first time after crossing that `Q < 2^60`, then under
the residence bound `u_m ≤ C m` (with `559 C < 2^59`), the truncation value
is below `2^68`. -/
theorem p2_large_crossing_sync (n : Nat) (hn : n % 2 = 1) (hn5 : 5 ≤ n)
    {C : Nat} (hC : p2_residenceBound C) (hCsmall : 559 * C < 2 ^ 59)
    (tc ts : Nat) (htcts : tc < ts)
    (hcross : isFirstCross (fr_init n hn) tc)
    (hr : 2 ^ 66 < (fr_iter (fr_init n hn) tc).R)
    (hpre : ∀ t : Nat, t < ts → 2 ^ 60 ≤ (fr_iter (fr_init n hn) t).Q)
    (hQts : (fr_iter (fr_init n hn) ts).Q < 2 ^ 60) :
    n_of (fr_iter (fr_init n hn) ts) < 2 ^ 68 := by
  let s0 : FRState := fr_init n hn
  let sC : FRState := fr_iter s0 tc
  let H : Nat := ts - tc
  have hR0 : 0 < s0.R := by simp [s0, fr_init]
  have hRodd : s0.R % 2 = 1 := by simp [s0, fr_init]
  have htcpos : 0 < tc := by
    rcases Nat.eq_zero_or_pos tc with h0 | hp
    · exfalso
      rw [h0] at hr
      simp [fr_iter, fr_init] at hr
    · exact hp
  have hsucc : sC.Q + 1 = sC.R := by
    dsimp [sC]
    exact sec6_firstCross_fr_init_succ n hn hn5 tc hcross
  have hrval : sC.R = (fr_iter s0 tc).R := rfl
  have hrpos : 0 < sC.R := by omega
  have hQC : sC.Q < sC.R := by omega
  have hx_tc : fr_x sC < 1 := (p2_fr_x_lt_one_iff sC hrpos).mpr hQC
  have hbaseR : 0 < sC.R := hrpos
  have hbasepos : 0 < n_of sC := p2_n_of_pos sC hbaseR
  have hHpos : 0 < H := by dsimp [H]; omega
  -- Every state from `tc` up to (but excluding) `ts` is in a layer `m ≥ 61`.
  have hlow : ∀ k : Nat, k < H → 61 ≤ (n_of (fr_iter sC k)).log2 := by
    intro k hk
    have htcK : tc + k < ts := by dsimp [H] at hk; omega
    have hstate : fr_iter sC k = fr_iter s0 (tc + k) := by
      dsimp [sC]
      exact (fr_iter_add s0 tc k).symm
    rw [hstate]
    have hvalid : 0 < (fr_iter s0 (tc + k)).R := fr_iter_valid s0 hR0 (tc + k)
    have hkC : 0 < tc + k := by omega
    have hxle : fr_x (fr_iter s0 (tc + k)) ≤ fr_x sC := by
      have hk' : fr_x (fr_iter sC k) ≤ fr_x sC := sec6_fr_x_iter_le sC hbaseR k
      rwa [hstate] at hk'
    have hxlt : fr_x (fr_iter s0 (tc + k)) < 1 := lt_of_le_of_lt hxle hx_tc
    have hQR : (fr_iter s0 (tc + k)).Q < (fr_iter s0 (tc + k)).R :=
      p2_Q_lt_R_of_fr_x_lt_one _ hvalid hxlt
    have hQlo : 2 ^ 60 ≤ (fr_iter s0 (tc + k)).Q := hpre (tc + k) htcK
    have hpow : (2 : Nat) ^ 61 = 2 * 2 ^ 60 := by norm_num
    have hnlower : 2 ^ 61 ≤ n_of (fr_iter s0 (tc + k)) := by
      unfold n_of
      omega
    have hnne : n_of (fr_iter s0 (tc + k)) ≠ 0 := by omega
    exact (Nat.le_log2 hnne).mpr hnlower
  -- An explicit finite upper bound on the layer index along the segment.
  let M : Nat := n_of sC + 2 * H
  have hM : ∀ k : Nat, k < H → (n_of (fr_iter sC k)).log2 ≤ M := by
    intro k hk
    let nbase := n_of sC
    have hiter : n_of (fr_iter sC k) = collatz_iter nbase k := by
      have hdecomp : fr_decomp nbase sC := ⟨rfl, hbaseR⟩
      exact n_of_fr_iter sC nbase hdecomp k
    rw [hiter]
    have hlog := p2_log2_collatz_iter_le nbase hbasepos k
    have hle := p2_log2_le_self hbasepos
    dsimp [M, nbase] at hlog ⊢
    omega
  have hM61 : 61 ≤ M := by
    have h0 := hlow 0 hHpos
    have hlogself : (n_of sC).log2 ≤ n_of sC := p2_log2_le_self hbasepos
    exact le_trans h0 (le_trans hlogself (Nat.le_add_right (n_of sC) (2 * H)))
  have hprefix := p2_prefix_drop_le_of_residenceBound hC sC hbaseR hx_tc H hlow hM hM61
  have hiterH : fr_iter sC H = fr_iter s0 ts := by
    dsimp [sC, H]
    rw [← fr_iter_add]
    congr 1
    omega
  rw [hiterH] at hprefix
  -- Extract the real inequality `1 - 559 C / 2^60 ≤ Q_ts / R_ts`.
  have hRts : 0 < (fr_iter s0 ts).R := fr_iter_valid s0 hR0 ts
  have hRtsreal : (0 : ℝ) < ((fr_iter s0 ts).R : ℝ) := by exact_mod_cast hRts
  have hQtsR : ((fr_iter s0 ts).Q : ℝ) < (2 : ℝ) ^ 60 := by
    have hcast : ((2 ^ 60 : Nat) : ℝ) = (2 : ℝ) ^ 60 := by push_cast; norm_num
    rw [← hcast]
    exact Nat.cast_lt.mpr hQts
  have hrreal : (2 : ℝ) ^ 66 < (sC.R : ℝ) := by
    have hr' : ((2 ^ 66 : Nat) : ℝ) < (sC.R : ℝ) := by
      have : sC.R = (fr_iter s0 tc).R := rfl
      rw [this]
      exact Nat.cast_lt.mpr hr
    have hcast : ((2 ^ 66 : Nat) : ℝ) = (2 : ℝ) ^ 66 := by push_cast; norm_num
    rwa [hcast] at hr'
  have hrposreal : (0 : ℝ) < (sC.R : ℝ) := Nat.cast_pos.mpr hrpos
  have hx_tc_eq : fr_x sC = 1 - 1 / (sC.R : ℝ) := by
    rw [fr_x]
    have hQcast : (sC.Q : ℝ) = (sC.R : ℝ) - 1 := by
      have : ((sC.Q + 1 : Nat) : ℝ) = (sC.R : ℝ) := by rw [hsucc]
      push_cast at this
      linarith
    rw [hQcast]
    have hne : (sC.R : ℝ) ≠ 0 := ne_of_gt hrposreal
    field_simp [hne]
  let B : ℝ := 558 * (C : ℝ) / (2 : ℝ) ^ 60
  have hdrop : fr_x sC - fr_x (fr_iter s0 ts) ≤ B := by
    dsimp [B]
    simpa [sC] using hprefix
  have hx_ts_eq : fr_x (fr_iter s0 ts) =
      ((fr_iter s0 ts).Q : ℝ) / ((fr_iter s0 ts).R : ℝ) := rfl
  have hinv_r : 1 / (sC.R : ℝ) ≤ 1 / (2 : ℝ) ^ 66 := by
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ 66 := by positivity
    exact one_div_le_one_div_of_le hpowpos hrreal.le
  let Tr : ℝ := (2 : ℝ) ^ 60
  have hTrpos : 0 < Tr := by dsimp [Tr]; positivity
  have hCpos : 0 < C := hC.1
  have hCrealpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCpos
  have hinv_le : 1 / (2 : ℝ) ^ 66 ≤ (C : ℝ) / Tr := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 66) (by positivity : (0 : ℝ) < (2 : ℝ) ^ 60)]
    have hc1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hCpos
    have hpow66 : (2 : ℝ) ^ 66 = (2 : ℝ) ^ 60 * 64 := by
      rw [show (66 : Nat) = 60 + 6 by omega, pow_add]
      norm_num
    have hTpos : (0 : ℝ) < (2 : ℝ) ^ 60 := by positivity
    have hmul : (2 : ℝ) ^ 60 ≤ (C : ℝ) * (2 : ℝ) ^ 60 := by nlinarith
    rw [hpow66]
    nlinarith
  have hB_inv : B + 1 / (2 : ℝ) ^ 66 ≤ 559 * (C : ℝ) / (2 : ℝ) ^ 60 := by
    dsimp [B]
    have h1 : 1 / (2 : ℝ) ^ 66 ≤ (C : ℝ) / (2 : ℝ) ^ 60 := by simpa [Tr] using hinv_le
    have hrew : 559 * (C : ℝ) / (2 : ℝ) ^ 60 =
        558 * (C : ℝ) / (2 : ℝ) ^ 60 + (C : ℝ) / (2 : ℝ) ^ 60 := by ring
    linarith
  have hx_lower_real : 1 - 559 * (C : ℝ) / (2 : ℝ) ^ 60 ≤
      ((fr_iter s0 ts).Q : ℝ) / ((fr_iter s0 ts).R : ℝ) := by
    rw [← hx_ts_eq]
    have h1 : 1 - 1 / (sC.R : ℝ) - B ≤ fr_x (fr_iter s0 ts) := by
      rw [hx_tc_eq] at hdrop
      linarith
    linarith
  have hbound := p2_sync_real_estimate hCpos hCsmall hQts hRtsreal hx_lower_real
  simpa [s0] using hbound

/-- A bounded standard initial orbit reaches `Q < 2^60`.
This is now a direct corollary of the correct boundedness bridge
`bounded_orbit_reaches_Q_zero`: reaching `Q = 0` in particular reaches
`Q < 2^60`.  Thus the non-divergence assumption is genuinely used here. -/
theorem p2_exists_truncation_of_bounded (n : Nat) (hn : n % 2 = 1)
    (hbounded : fr_bounded (fr_init n hn)) :
    ∃ ts : Nat, p2_isFirstBelow (fr_init n hn) ts := by
  have hR0 : 0 < (fr_init n hn).R := by simp [fr_init]
  obtain ⟨k, hQk⟩ := bounded_orbit_reaches_Q_zero (fr_init n hn) hR0 hbounded
  apply p2_exists_firstBelow
  exact ⟨k, by rw [hQk]; positivity⟩

/-- The finite verification below `2^68` cited as `[barina2021]` in the paper.
It is an explicit hypothesis of the conditional theorem, not an axiom and not
proved by computation in this file. -/
@[expose]
def p2_verifiedBelow (B : Nat) : Prop :=
  ∀ n : Nat, 0 < n → n < B → ∃ t : Nat, collatz_iter n t = 1

set_option maxRecDepth 12000 in
/--
**Main conditional theorem of Paper 2** (Theorem 5.15, convergence form).

Assume:
* the single-layer residence bound `u_m ≤ C m` for `m ≥ 3`
  (`hC : p2_residenceBound C`, a formal version of Conjecture 4.1);
* the explicit quantitative condition `559 C < 2^59` (satisfied by the
  paper's empirical constant `C = 5`);
* every positive integer below `2^68` has been verified to reach `1`
  (`hverify`, Barina's finite computation, not formalized here);
* the orbit of the odd integer `n ≥ 5` is bounded (`hbounded`, i.e. not
  divergent in the first paper's sense).

Then the Collatz orbit of `n` reaches `1` in finitely many steps (and hence
enters the trivial cycle `1 → 4 → 2 → 1`). -/
theorem p2_reaches_one_conditional
    (hverify : p2_verifiedBelow (2 ^ 68))
    {C : Nat} (hC : p2_residenceBound C) (hCsmall : 559 * C < 2 ^ 59)
    (n : Nat) (hn : n % 2 = 1) (hn5 : 5 ≤ n)
    (hbounded : fr_bounded (fr_init n hn)) :
    ∃ t : Nat, collatz_iter n t = 1 := by
  let s0 := fr_init n hn
  have hR0 : 0 < s0.R := by dsimp [s0]; simp [fr_init]
  have hdecomp : fr_decomp n s0 := fr_init_correct n hn
  have hvalue : ∀ t : Nat, n_of (fr_iter s0 t) = collatz_iter n t :=
    fun t => n_of_fr_iter s0 n hdecomp t
  obtain ⟨ts, hQts, hpre⟩ := p2_exists_truncation_of_bounded n hn hbounded
  have hpow61 : (2 : Nat) ^ 61 = 2 * 2 ^ 60 := by
    rw [show (61 : Nat) = 60 + 1 by omega, pow_succ]
    ring
  have hpow68 : (2 : Nat) ^ 68 = 256 * 2 ^ 60 := by
    rw [show (68 : Nat) = 8 + 60 by omega, pow_add]
    norm_num
  have hpow67 : (2 : Nat) ^ 67 = 128 * 2 ^ 60 := by
    rw [show (67 : Nat) = 7 + 60 by omega, pow_add]
    norm_num
  -- Values below `2^68` reach `1` by the finite-verification hypothesis.
  have reach_small : ∀ t : Nat, n_of (fr_iter s0 t) < 2 ^ 68 →
      ∃ u : Nat, collatz_iter n u = 1 := by
    intro t ht
    have hpos : 0 < n_of (fr_iter s0 t) :=
      p2_n_of_pos _ (fr_iter_valid s0 hR0 t)
    obtain ⟨k, hk⟩ := hverify (n_of (fr_iter s0 t)) hpos ht
    refine ⟨t + k, ?_⟩
    rw [collatz_iter_add, ← hvalue t, hk]
  have htsval : n_of (fr_iter s0 ts) = collatz_iter n ts := hvalue ts
  have hQts_s : (fr_iter s0 ts).Q < 2 ^ 60 := by simpa [s0] using hQts
  by_cases hcrossEx : ∃ t : Nat, (fr_iter s0 t).Q ≤ (fr_iter s0 t).R
  · let tc := Nat.find hcrossEx
    have htcQle : (fr_iter s0 tc).Q ≤ (fr_iter s0 tc).R := Nat.find_spec hcrossEx
    have htcfirst : isFirstCross s0 tc := by
      refine ⟨htcQle, ?_⟩
      intro j hj
      by_contra hle
      push Not at hle
      have : tc ≤ j := Nat.find_min' hcrossEx hle
      omega
    have htcpos : 0 < tc := by
      rcases Nat.eq_zero_or_pos tc with h0 | hp
      · exfalso
        rw [h0] at htcQle
        simp [s0, fr_iter, fr_init] at htcQle
        omega
      · exact hp
    have hsucc : (fr_iter s0 tc).Q + 1 = (fr_iter s0 tc).R := by
      have h := sec6_firstCross_fr_init_succ n hn hn5 tc htcfirst
      simpa [s0] using h
    let r := (fr_iter s0 tc).R
    have hrpos : 0 < r := by
      dsimp [r]
      have := fr_iter_valid s0 hR0 tc
      omega
    have hntc : n_of (fr_iter s0 tc) = 3 * r - 2 := by
      unfold n_of
      dsimp [r] at hsucc ⊢
      omega
    by_cases hrle : r ≤ 2 ^ 66
    · apply reach_small tc
      have hpow68' : (2 : Nat) ^ 68 = 4 * 2 ^ 66 := by
        rw [show (68 : Nat) = 2 + 66 by omega, pow_add]
        norm_num
      omega
    · push Not at hrle
      by_cases htsle : ts ≤ tc
      · rcases lt_or_eq_of_le htsle with hlt | heq
        · -- Truncation happened before the first crossing: then `Q > R`.
          apply reach_small ts
          have hnot : ¬ (fr_iter s0 ts).Q ≤ (fr_iter s0 ts).R := by
            intro hle
            have hle' : tc ≤ ts := Nat.find_min' hcrossEx hle
            omega
          have hQR : (fr_iter s0 ts).R < (fr_iter s0 ts).Q := by omega
          unfold n_of
          omega
        · -- `ts = tc` contradicts `Q_tc = r - 1 > 2^60 > Q_ts`.
          subst ts
          have hrbig : 2 ^ 60 < r := by
            have h1 : (2 : Nat) ^ 66 < r := hrle
            have h2 : (2 : Nat) ^ 60 ≤ 2 ^ 66 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            omega
          have hQt : (fr_iter s0 tc).Q = r - 1 := by
            dsimp [r]
            omega
          omega
      · push Not at htsle
        have hlarge := p2_large_crossing_sync n hn hn5 hC hCsmall tc ts htsle htcfirst hrle hpre hQts
        apply reach_small ts
        simpa [s0] using hlarge
  · -- No crossing occurs before truncation either, so `Q_ts > R_ts`.
    push Not at hcrossEx
    apply reach_small ts
    have hQR : (fr_iter s0 ts).R < (fr_iter s0 ts).Q := hcrossEx ts
    unfold n_of
    omega

/-- The same conditional convergence theorem with the paper's empirical
constant `C = 5` (Conjecture 4.1 with the bound `u_m ≤ 5m`). -/
theorem p2_reaches_one_conditional_five
    (hverify : p2_verifiedBelow (2 ^ 68))
    (h5 : p2_residenceBound 5)
    (n : Nat) (hn : n % 2 = 1) (hn5 : 5 ≤ n)
    (hbounded : fr_bounded (fr_init n hn)) :
    ∃ t : Nat, collatz_iter n t = 1 := by
  exact p2_reaches_one_conditional hverify h5 (by norm_num) n hn hn5 hbounded

end
