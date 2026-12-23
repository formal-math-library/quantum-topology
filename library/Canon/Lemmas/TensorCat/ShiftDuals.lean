/-
Natural numbers as a rigid monoidal category in which duality is a shift.
-/
import Canon.Lemmas.TensorCat.GradedPoint
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# A category in which repeated duals are different objects

`TensorCat.ShiftPt` has the natural numbers as objects, tensor product `+` and one rational
scalar as a morphism between any two objects, so all objects are isomorphic. Any two objects are
in exact pairing; with the choice `x + 1` for the dual of `x`, on either side, the `n`-fold dual
of `x` is the object `x + n`. So it tells apart the double, the quadruple and the sixfold dual.

* `TensorCat.ShiftPt`, `TensorCat.ShiftPt.of`, `TensorCat.ShiftPt.pairing`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The natural numbers as graded points, all of the same degree. -/
abbrev ShiftPt : Type := GradedPt ℚ (1 : Multiplicative ℕ →* Multiplicative Unit)

namespace ShiftPt

/-- The object with number `n`. -/
def of (n : ℕ) : ShiftPt := Multiplicative.ofAdd n

/-- The number of an object. -/
def num (x : ShiftPt) : ℕ := Multiplicative.toAdd (show Multiplicative ℕ from x)

/-- Any two objects are in exact pairing, with all scalars one. -/
@[instance_reducible]
def pairing (x y : ShiftPt) : ExactPairing x y where
  coevaluation' := GradedPt.scalarHom rfl 1
  evaluation' := GradedPt.scalarHom rfl 1
  coevaluation_evaluation' := GradedPt.hom_ext (by
    change (1 : ℚ) * (((1 : ℚˣ)⁻¹ : ℚˣ).1 * 1) = 1 * ((1 : ℚˣ)⁻¹ : ℚˣ).1
    simp)
  evaluation_coevaluation' := GradedPt.hom_ext (by
    change (1 : ℚ) * (1 * 1) = 1 * ((1 : ℚˣ)⁻¹ : ℚˣ).1
    simp)

/-- The right dual of `x` is `x + 1`. -/
instance rightRigid : RightRigidCategory ShiftPt where
  rightDual x := { rightDual := of (num x + 1), exact := pairing _ _ }

/-- The left dual of `x` is `x + 1`. -/
instance leftRigid : LeftRigidCategory ShiftPt where
  leftDual x := { leftDual := of (num x + 1), exact := pairing _ _ }

end ShiftPt

end TensorCat
