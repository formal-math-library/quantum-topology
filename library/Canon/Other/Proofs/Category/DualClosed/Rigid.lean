import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Duals in full subcategories closed under duals

A class of objects of a right rigid monoidal category which contains the unit and is closed under
tensor products and duals spans a full subcategory which is again right rigid monoidal.
-/

open CategoryTheory MonoidalCategory ExactPairing ObjectProperty

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A class of objects is closed under right duals if it contains `Xᘁ` with each of its objects
`X`.


-/
class IsClosedUnderRightDuals (P : ObjectProperty C) : Prop where
  /-- The dual of an object of the class is in the class. -/
  prop_rightDual : ∀ X : C, P X → P Xᘁ

namespace DualClosed

variable (P : ObjectProperty C) [P.IsMonoidal] [IsClosedUnderRightDuals P]

/-- The dual of an object of the subcategory. -/
abbrev dualObj (X : P.FullSubcategory) : P.FullSubcategory :=
  ⟨X.objᘁ, IsClosedUnderRightDuals.prop_rightDual _ X.property⟩

/-- An object of the subcategory and its dual are paired as in the ambient category. -/
@[implicit_reducible]
def exactPairing (X : P.FullSubcategory) : ExactPairing X (dualObj P X) where
  evaluation' := homMk (ε_ X.obj X.objᘁ)
  coevaluation' := homMk (η_ X.obj X.objᘁ)
  evaluation_coevaluation' := by
    ext; exact ExactPairing.evaluation_coevaluation X.obj X.objᘁ
  coevaluation_evaluation' := by
    ext; exact ExactPairing.coevaluation_evaluation X.obj X.objᘁ

/-- The full subcategory of a class closed under duals is right rigid, with the duals of the
ambient category.


-/
@[implicit_reducible]
def rightRigidCategory : RightRigidCategory P.FullSubcategory where
  rightDual X :=
    letI := exactPairing P X
    ⟨dualObj P X⟩

end DualClosed

end Canon
