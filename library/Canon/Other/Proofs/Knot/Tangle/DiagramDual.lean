import Canon.Other.Proofs.Knot.Tangle.DiagramCategory
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals in the category of sliced diagrams

The dual of a line of ends has the reversed order and the opposite directions, paired with it by
nested minima and maxima, which straighten one another.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe u v

namespace SlicedTangle.DiagramCategory

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The dual object: the ends in reverse order with opposite directions. -/
def dualObj (X : DiagramCategory κ Coupon) : DiagramCategory κ Coupon :=
  ⟨dualEnds X.ends⟩

@[simp]
theorem ends_dualObj (X : DiagramCategory κ Coupon) : (dualObj X).ends = dualEnds X.ends := rfl

/-- Nested minima and maxima pair an object with its dual. -/
@[instance_reducible]
def pairing (X : DiagramCategory κ Coupon) : ExactPairing X (dualObj X) where
  coevaluation' := homMk ⟨cupsWord X.ends, isPath_cupsWord X.ends⟩
  evaluation' := homMk ⟨capsWord (dualEnds X.ends), isPath_capsWord_dual X.ends⟩
  coevaluation_evaluation' := by
    simp only [associator_inv_eq, rightUnitor_hom_eq, eqToHom_eq_homMk,
      whiskerLeft_homMk, homMk_whiskerRight, homMk_comp]
    refine homMk_eq_of_wordIsotopic ?_
    simpa [SlicedTangle.copy, SlicedTangle.id] using
      (wordIsotopic_cups_caps_left (Coupon := Coupon) X.ends).cast (by simp) (by simp)
  evaluation_coevaluation' := by
    simp only [associator_hom_eq, rightUnitor_inv_eq, eqToHom_eq_homMk,
      whiskerLeft_homMk, homMk_whiskerRight, homMk_comp]
    refine homMk_eq_of_wordIsotopic ?_
    simpa [SlicedTangle.copy, SlicedTangle.id] using
      (wordIsotopic_cups_caps_right (Coupon := Coupon) X.ends).cast (by simp) (by simp)

/-- The duals of the category of tangles: the dual of a line of ends is the same line with the
directions flipped and the order reversed, evaluated by nested maxima and coevaluated by nested
minima.


-/
instance rightRigidCategory : RightRigidCategory (DiagramCategory κ Coupon) where
  rightDual X := { rightDual := dualObj X, exact := pairing X }

/-- The dual of a line of ends is the turned line. -/
theorem rightDual_eq (X : DiagramCategory κ Coupon) : Xᘁ = dualObj X := rfl

/-- The double dual of a line of ends is the line itself. -/
theorem rightDual_rightDual (X : DiagramCategory κ Coupon) : (Xᘁ)ᘁ = X :=
  DiagramCategory.ext (dualEnds_dualEnds X.ends)

end SlicedTangle.DiagramCategory

end Canon
