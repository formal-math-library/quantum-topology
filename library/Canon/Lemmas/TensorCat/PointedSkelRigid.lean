import Canon.Lemmas.TensorCat.PointedSkel
import Canon.Lemmas.TensorCat.VecTrace
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.ZMod.Basic

namespace TensorCat

namespace PointedSkel

open CategoryTheory MonoidalCategory

universe w u

variable {k : Type w} [CommRing k] {A : Type u} [Group A]

/-- The object labelled by the inverse element is a right dual: evaluation and coevaluation
have scalar `1`. -/
instance exactPairing (X : PointedSkel k A) : ExactPairing X (⟨X.as⁻¹⟩ : PointedSkel k A) where
  coevaluation' := ofScalar (by simp) 1
  evaluation' := ofScalar (by simp) 1
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

/-- The pointed category of a group has right duals: the dual of an object is labelled by the
inverse element. -/
instance : RightRigidCategory (PointedSkel k A) where
  rightDual X := { rightDual := ⟨X.as⁻¹⟩ }

@[simp] theorem rightDual_as (X : PointedSkel k A) : (Xᘁ : PointedSkel k A).as = X.as⁻¹ := rfl

@[simp] theorem coevaluation_val (X : PointedSkel k A) : (η_ X (Xᘁ : PointedSkel k A)).1 = 1 := rfl

@[simp] theorem evaluation_val (X : PointedSkel k A) : (ε_ X (Xᘁ : PointedSkel k A)).1 = 1 := rfl

/-- The dual of a morphism has the same scalar. -/
@[simp] theorem rightAdjointMate_val {X Y : PointedSkel k A} (f : X ⟶ Y) : (fᘁ).1 = f.1 := by
  simp [rightAdjointMate]

theorem tensor_evaluation_val (X Y : PointedSkel k A) :
    (ε_ (X ⊗ Y) ((Yᘁ : PointedSkel k A) ⊗ (Xᘁ : PointedSkel k A))).1 = 1 := by
  rw [tensor_evaluation_eq]
  simp

@[simp] theorem rightDualTensorIso_inv_val (X Y : PointedSkel k A) :
    (rightDualTensorIso X Y).inv.1 = 1 := by
  rw [rightDualTensorIso_inv_eq]
  simp [tensor_evaluation_val]

@[simp] theorem rightDualTensorIso_hom_val (X Y : PointedSkel k A) :
    (rightDualTensorIso X Y).hom.1 = 1 := by
  have h := congrArg Subtype.val (rightDualTensorIso X Y).hom_inv_id
  rw [comp_val, rightDualTensorIso_inv_val, mul_one] at h
  exact h

end PointedSkel

end TensorCat
