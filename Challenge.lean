module

public import Mathlib

public section

/-!
# FR–Collatz: statements submitted for independent verification

This is the small statement surface for the FR (Function-of-R) decoupling
framework and its layer-topology continuation.  It contains definitions only,
with `sorry` proofs for the two advertised conditional theorems.  The proofs
live in `Solution.lean` and are checked against these exact statements by
Lean's Comparator.

Nothing here asserts that the Collatz conjecture, or either of its named
conditional inputs, has been proved unconditionally.  The hypotheses are
explicit arguments of the theorems.
-/

/-- A state `(Q, R)` of the FR two-coordinate representation. -/
structure FRState where
  Q : Nat
  R : Nat
deriving BEq, Repr

/-- The Collatz map used throughout the development. -/
@[expose]
def collatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Iteration of `collatz`, with `collatz_iter n 0 = n`. -/
@[expose]
def collatz_iter (n : Nat) (k : Nat) : Nat :=
  match k with
  | 0 => n
  | k + 1 => collatz (collatz_iter n k)

/-- The three-branch FR state transition rule on raw coordinates. -/
@[expose]
def fr_step_raw (Q R : Nat) : FRState :=
  if R % 2 = 1 then
    { Q := 3 * Q, R := 3 * R + 1 }
  else if Q % 2 = 0 then
    { Q := Q / 2, R := R / 2 }
  else
    { Q := (Q - 1) / 2, R := R / 2 + 1 }

/-- The FR state transition packaged on `FRState`. -/
@[expose]
def fr_step (s : FRState) : FRState := fr_step_raw s.Q s.R

/-- Iteration of the FR transition. -/
@[expose]
def fr_iter (s : FRState) (k : Nat) : FRState :=
  match k with
  | 0 => s
  | k + 1 => fr_step (fr_iter s k)

/-- Initial FR state of an odd integer: `Q = (n-1)/2` and `R = 1`. -/
@[expose]
def fr_init (n : Nat) (_h_n_odd : n % 2 = 1) : FRState :=
  { Q := (n - 1) / 2, R := 1 }

/-- The FR potential `x = Q/R`, viewed as a real number. -/
@[expose]
noncomputable def fr_x (s : FRState) : ℝ :=
  (s.Q : ℝ) / (s.R : ℝ)

/-- `t` is the first index at which the FR orbit satisfies `Q ≤ R`. -/
@[expose]
def isFirstCross (s : FRState) (t : Nat) : Prop :=
  (fr_iter s t).Q ≤ (fr_iter s t).R ∧
    ∀ j : Nat, j < t → (fr_iter s j).R < (fr_iter s j).Q

/-- The parity-sensitive arithmetic bound appearing in the Concavity Conjecture. -/
@[expose]
def fr_concavity_bound (r : Nat) : Prop :=
  (r % 2 = 0 ∧ r ≤ 14) ∨ (r % 2 = 1 ∧ r ≤ 9)

/--
**the Concavity Conjecture for the FR Phase‑Transition Function**
(Conjecture 6.10): at the first crossing of every odd initial value `n ≥ 5`,
the parameter `R` satisfies `fr_concavity_bound`.
-/
@[expose]
def concavityConjecture : Prop :=
  ∀ (n : Nat) (hn : n % 2 = 1), 5 ≤ n →
    ∀ t : Nat, isFirstCross (fr_init n hn) t →
      fr_concavity_bound ((fr_iter (fr_init n hn) t).R)

/-- A positive limit `L` of the potential which is inconsistent with the
discrete dynamics: convergence to `L > 0` implies some iterate already has
potential strictly below `L`. -/
@[expose]
noncomputable def fr_unstable_limit_candidate (s : FRState) (L : ℝ) : Prop :=
  0 < L ∧ (Filter.Tendsto (fun t : Nat => fr_x (fr_iter s t)) Filter.atTop (nhds L) →
    ∃ t : Nat, fr_x (fr_iter s t) < L)

/-- FR limit truncation: every positive limit candidate is unstable and the
potential reaches `x = 0` in finitely many steps. -/
@[expose]
noncomputable def fr_limit_truncation (s : FRState) : Prop :=
  (∀ L : ℝ, 0 < L → fr_unstable_limit_candidate s L) ∧
    ∃ t : Nat, (fr_iter s t).Q = 0 ∧ fr_x (fr_iter s t) = 0

/--
**the conjecture on Limit Truncation of FR Potential Function x = Q/R**
(Conjecture 8.3): every standard initial orbit with odd `n ≥ 5` has the
FR limit-truncation property.
-/
@[expose]
noncomputable def limitTruncationConjecture : Prop :=
  ∀ (n : Nat) (hn : n % 2 = 1), 5 ≤ n →
    fr_limit_truncation (fr_init n hn)

/-- The Collatz conjecture: every positive integer reaches `1`. -/
@[expose]
def collatzConjecture : Prop :=
  ∀ n : Nat, 0 < n → ∃ t : Nat, collatz_iter n t = 1

/--
**Conditional finale of Part I.**  If the Concavity Conjecture for the FR
Phase‑Transition Function and the conjecture on Limit Truncation of FR
Potential Function x = Q/R both hold, then the Collatz conjecture follows.
-/
theorem collatzConjecture_of_conjectures
    (hConc : concavityConjecture) (hLimit : limitTruncationConjecture) :
    collatzConjecture := by
  sorry

/-- Membership of `n` in the dyadic layer `[2^m, 2^(m+1))`. -/
@[expose]
def p2_inLayer (m n : Nat) : Prop :=
  2 ^ m ≤ n ∧ n < 2 ^ (m + 1)

instance (m n : Nat) : Decidable (p2_inLayer m n) := by
  unfold p2_inLayer
  infer_instance

/-- Number of visits to layer `m` among the first `T` orbit values. -/
@[expose]
def p2_visits (m n : Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => p2_visits m n T +
      if p2_inLayer m (collatz_iter n T) then 1 else 0

/-- The FR size `Q + R`. -/
@[expose]
def fr_size (s : FRState) : Nat := s.Q + s.R

/-- An FR orbit is bounded when `Q + R` is bounded along the whole orbit. -/
@[expose]
def fr_bounded (s : FRState) : Prop :=
  ∃ M : Nat, 0 < M ∧ ∀ t : Nat, fr_size (fr_iter s t) ≤ M

/-- Quantitative form of the Level-wise maximum residence count conjecture
with constant `C`. -/
@[expose]
def p2_residenceBound (C : Nat) : Prop :=
  0 < C ∧ ∀ m : Nat, 3 ≤ m → ∀ n : Nat, p2_inLayer m n →
    ∀ T : Nat, p2_visits m n T ≤ C * m

/-- Finite verification below `B`: every positive `n < B` reaches `1`. -/
@[expose]
def p2_verifiedBelow (B : Nat) : Prop :=
  ∀ n : Nat, 0 < n → n < B → ∃ t : Nat, collatz_iter n t = 1

/--
**Conditional convergence theorem of Part II.**  Assume a specific
quantitative residence bound `p2_residenceBound C` with `559 C < 2^59`,
the finite-verification hypothesis below `2^68`, and boundedness of the
orbit.  Then every odd `n ≥ 5` reaches `1` in finitely many Collatz steps.
-/
theorem p2_reaches_one_conditional
    (hverify : p2_verifiedBelow (2 ^ 68))
    {C : Nat} (hC : p2_residenceBound C) (hCsmall : 559 * C < 2 ^ 59)
    (n : Nat) (hn : n % 2 = 1) (hn5 : 5 ≤ n)
    (hbounded : fr_bounded (fr_init n hn)) :
    ∃ t : Nat, collatz_iter n t = 1 := by
  sorry
