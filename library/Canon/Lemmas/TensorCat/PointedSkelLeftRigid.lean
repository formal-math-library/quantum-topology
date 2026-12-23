/-
Left duals in the skeletal pointed category of a group.
-/
import Canon.Lemmas.TensorCat.PointedSkel
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Left duals in the skeletal pointed category of a group

In the category `TensorCat.PointedSkel k A` of the lines graded by a group `A`, the line of
degree `g⁻¹` is a left dual of the line of degree `g`, with evaluation and coevaluation of
scalar `1`. The structure `TensorCat.PointedSkel.leftRigidCategory` is a definition and not an
instance: a file that needs left duals makes it a local instance.
-/

namespace TensorCat.PointedSkel

open CategoryTheory MonoidalCategory

universe w u

variable {k : Type w} [CommRing k] {A : Type u} [Group A]

/-- The pointed category of a group has left duals: the left dual of an object is labelled by
the inverse element, with evaluation and coevaluation of scalar `1`. -/
@[reducible] def leftRigidCategory : LeftRigidCategory (PointedSkel k A) where
  leftDual X :=
    { leftDual := ⟨X.as⁻¹⟩
      exact :=
        { coevaluation' := ofScalar (by simp) 1
          evaluation' := ofScalar (by simp) 1
          coevaluation_evaluation' := hom_ext (by simp)
          evaluation_coevaluation' := hom_ext (by simp) } }

attribute [local instance] leftRigidCategory

/-- The left dual of an object of the pointed category of a group is labelled by the inverse of its
label. -/
@[simp] theorem leftDual_as (X : PointedSkel k A) : (ᘁX : PointedSkel k A).as = X.as⁻¹ := rfl

end TensorCat.PointedSkel
