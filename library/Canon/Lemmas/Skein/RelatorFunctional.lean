/-
Linear functionals on a free module modulo relators, from weights on the generators.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Functionals on a module of classes modulo relators

Let `X` be a type of generators (in the applications: isotopy classes of framed links or tangles),
`R` a commutative ring and `S` a set of relators in the free module `X →₀ R`.  A weight function
`w : X → R` whose linear extension vanishes on every relator induces a linear functional on the
quotient `(X →₀ R) ⧸ span S`.  Such functionals show that classes are non-zero in the quotient.

For relators of Kauffman type, `x - a • y - b • z` for the triples of a relation and
`y - d • x` for the pairs of another relation, three weights need nothing about the generators:

* the constant weight `1` kills the relators as soon as `a + b = 1` and `d = 1`
  (`Skein.RelatorFunctional.linearCombination_one_triple`, `linearCombination_one_pair`);
* the indicator of one generator `e` kills them as soon as `d = 0` and `e` occurs in no triple
  and is not the second member of a pair (`linearCombination_indicator_triple`,
  `linearCombination_indicator_pair`);
* a power `c ^ n x` of a counting function is computed by `linearCombination_pow_triple` and
  `linearCombination_pow_pair`.

## Main definitions

* `Skein.RelatorFunctional.lift`: the functional induced by a weight function.
-/

open Finsupp

namespace Skein.RelatorFunctional

variable {R : Type*} [CommRing R] {X : Type*}

/-- The linear functional on `(X →₀ R) ⧸ span S` induced by a weight function `w : X → R` whose
linear extension vanishes on the relators `S`. -/
noncomputable def lift (S : Set (X →₀ R)) (w : X → R)
    (hw : ∀ r ∈ S, linearCombination R w r = 0) :
    ((X →₀ R) ⧸ Submodule.span R S) →ₗ[R] R :=
  (Submodule.span R S).liftQ (linearCombination R w) (Submodule.span_le.2 hw)

variable {S : Set (X →₀ R)} {w : X → R}

/-- The induced functional is the linear extension of the weight function. -/
@[simp]
theorem lift_mk (hw : ∀ r ∈ S, linearCombination R w r = 0) (v : X →₀ R) :
    lift S w hw (Submodule.Quotient.mk v) = linearCombination R w v :=
  rfl

/-- The induced functional takes the value `c * w x` on `c` times the class of `x`. -/
theorem lift_mk_single (hw : ∀ r ∈ S, linearCombination R w r = 0) (x : X) (c : R) :
    lift S w hw (Submodule.Quotient.mk (single x c)) = c * w x := by
  simp

/-- A generator of non-zero weight has a non-zero class in the quotient. -/
theorem mk_single_ne_zero (hw : ∀ r ∈ S, linearCombination R w r = 0) {x : X} (hx : w x ≠ 0) :
    (Submodule.Quotient.mk (single x 1) : (X →₀ R) ⧸ Submodule.span R S) ≠ 0 := by
  intro h
  have := congrArg (lift S w hw) h
  simp at this
  exact hx this

/-- If a scalar multiple of the class of `x` vanishes in the quotient, the scalar kills the
weight of `x`. -/
theorem mul_eq_zero_of_smul_mk_single_eq_zero (hw : ∀ r ∈ S, linearCombination R w r = 0)
    {x : X} {c : R}
    (h : c • (Submodule.Quotient.mk (single x 1) : (X →₀ R) ⧸ Submodule.span R S) = 0) :
    c * w x = 0 := by
  have := congrArg (lift S w hw) h
  simpa using this

/-- Two elements of the free module with different weighted sums have different classes. -/
theorem mk_ne_mk (hw : ∀ r ∈ S, linearCombination R w r = 0) {u v : X →₀ R}
    (h : linearCombination R w u ≠ linearCombination R w v) :
    (Submodule.Quotient.mk u : (X →₀ R) ⧸ Submodule.span R S) ≠ Submodule.Quotient.mk v := by
  intro he
  exact h (by simpa using congrArg (lift S w hw) he)

/-! ### Weighted sums of relators of Kauffman type -/

/-- The weighted sum of a relator `x - a • y - b • z`. -/
theorem linearCombination_triple (w : X → R) (x y z : X) (a b : R) :
    linearCombination R w (single x 1 - a • single y 1 - b • single z 1)
      = w x - a * w y - b * w z := by
  simp

/-- The weighted sum of a relator `y - d • x`. -/
theorem linearCombination_pair (w : X → R) (x y : X) (d : R) :
    linearCombination R w (single y 1 - d • single x 1) = w y - d * w x := by
  simp

/-- The constant weight kills `x - a • y - b • z` when `a + b = 1`. -/
theorem linearCombination_one_triple (x y z : X) {a b : R} (h : a + b = 1) :
    linearCombination R (fun _ : X => (1 : R)) (single x 1 - a • single y 1 - b • single z 1)
      = 0 := by
  rw [linearCombination_triple]
  linear_combination -h

/-- The constant weight kills `y - d • x` when `d = 1`. -/
theorem linearCombination_one_pair (x y : X) :
    linearCombination R (fun _ : X => (1 : R)) (single y 1 - (1 : R) • single x 1) = 0 := by
  rw [linearCombination_pair]
  ring

/-- The indicator weight of a generator `e` kills `x - a • y - b • z` when `e` is none of
`x`, `y`, `z`. -/
theorem linearCombination_indicator_triple [DecidableEq X] (e x y z : X) (a b : R)
    (hx : x ≠ e) (hy : y ≠ e) (hz : z ≠ e) :
    linearCombination R (fun u : X => if u = e then (1 : R) else 0)
      (single x 1 - a • single y 1 - b • single z 1) = 0 := by
  rw [linearCombination_triple]
  simp [hx, hy, hz]

/-- The indicator weight of a generator `e` kills `y - 0 • x` when `y` is not `e`. -/
theorem linearCombination_indicator_pair [DecidableEq X] (e x y : X) (hy : y ≠ e) :
    linearCombination R (fun u : X => if u = e then (1 : R) else 0)
      (single y 1 - (0 : R) • single x 1) = 0 := by
  rw [linearCombination_pair]
  simp [hy]

/-- The weighted sum of `x - a • y - b • z` for the weight `c ^ n u`. -/
theorem linearCombination_pow_triple (n : X → ℕ) (c : R) (x y z : X) (a b : R) :
    linearCombination R (fun u : X => c ^ n u) (single x 1 - a • single y 1 - b • single z 1)
      = c ^ n x - a * c ^ n y - b * c ^ n z :=
  linearCombination_triple _ x y z a b

/-- The weighted sum of `y - d • x` for the weight `c ^ n u`. -/
theorem linearCombination_pow_pair (n : X → ℕ) (c : R) (x y : X) (d : R) :
    linearCombination R (fun u : X => c ^ n u) (single y 1 - d • single x 1)
      = c ^ n y - d * c ^ n x :=
  linearCombination_pair _ x y d

/-! ### Arithmetic of the component-count weight

Here `a` stands for the parameter `A` and `b` for its inverse. -/

/-- If `a * b = 1` and `a ^ 3 = -1` then `b = -a ^ 2`. -/
theorem inv_eq_neg_sq {a b : R} (hab : a * b = 1) (ha : a ^ 3 = -1) : b = -a ^ 2 := by
  linear_combination (-a ^ 2) * hab + b * ha

/-- The weight `(a + b) ^ n` kills a Kauffman relator `x - a • y - b • z` whose three terms have
`n + 2`, `n + 1`, `n + 1` components. -/
theorem pow_triple_merge (a b : R) (n : ℕ) :
    (a + b) ^ (n + 2) - a * (a + b) ^ (n + 1) - b * (a + b) ^ (n + 1) = 0 := by
  ring

/-- For `a * b = 1` and `a ^ 3 = -1` the weight `(a + b) ^ n` kills a Kauffman relator
`x - a • y - b • z` whose three terms have `n + 1`, `n + 2`, `n + 1` components. -/
theorem pow_triple_split_left {a b : R} (hab : a * b = 1) (ha : a ^ 3 = -1) (n : ℕ) :
    (a + b) ^ (n + 1) - a * (a + b) ^ (n + 2) - b * (a + b) ^ (n + 1) = 0 := by
  have hb := inv_eq_neg_sq hab ha
  subst hb
  have h : 1 - a * (a + -a ^ 2) - -a ^ 2 = 0 := by linear_combination ha
  linear_combination (a + -a ^ 2) ^ (n + 1) * h

/-- For `a * b = 1` and `a ^ 3 = -1` the weight `(a + b) ^ n` kills a Kauffman relator
`x - a • y - b • z` whose three terms have `n + 1`, `n + 1`, `n + 2` components. -/
theorem pow_triple_split_right {a b : R} (hab : a * b = 1) (ha : a ^ 3 = -1) (n : ℕ) :
    (a + b) ^ (n + 1) - a * (a + b) ^ (n + 1) - b * (a + b) ^ (n + 2) = 0 := by
  have hb := inv_eq_neg_sq hab ha
  subst hb
  have h : 1 - a - -a ^ 2 * (a + -a ^ 2) = 0 := by linear_combination (1 - a) * ha
  linear_combination (a + -a ^ 2) ^ (n + 1) * h

/-- For `a * b = 1` and `a ^ 3 = -1` the loop value `-(a² + b²)` equals `a + b`. -/
theorem loop_value_eq {a b : R} (hab : a * b = 1) (ha : a ^ 3 = -1) :
    -(a ^ 2 + b ^ 2) = a + b := by
  have hb := inv_eq_neg_sq hab ha
  subst hb
  linear_combination (-a) * ha

/-- For `a * b = 1` and `a + b = 1` the loop value `-(a² + b²)` is `1`. -/
theorem loop_value_eq_one {a b : R} (hab : a * b = 1) (h : a + b = 1) :
    -(a ^ 2 + b ^ 2) = 1 := by
  linear_combination (-a - b - 1) * h + 2 * hab

end Skein.RelatorFunctional
