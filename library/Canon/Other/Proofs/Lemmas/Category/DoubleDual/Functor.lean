import Canon.Other.Proofs.Lemmas.Category.DoubleDual.Tensor
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The double dual as a monoidal functor

`X ↦ Xᘁᘁ` is a monoidal functor, with the comparisons `doubleDualTensorIso` and
`unitDoubleDualIso`.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

-- the dual of the unit is the chosen one, not the unit itself
attribute [local instance 10000] unitChosenDual

/-- The double dual functor `X ↦ Xᘁᘁ`, the left duality of the books applied twice. -/
@[simps, implicit_reducible]
def doubleDualFunctor : C ⥤ C where
  obj X := (Xᘁ)ᘁ
  map f := (fᘁ)ᘁ
  map_id X := by simp
  map_comp f g := by simp only [comp_rightAdjointMate]

/-- The double dual is monoidal. -/
noncomputable def doubleDualFunctorCoreMonoidal : (doubleDualFunctor C).CoreMonoidal where
  εIso := (unitDoubleDualIso (C := C)).symm
  μIso X Y := (doubleDualTensorIso X Y).symm
  μIso_hom_natural_left {X Y} f X' := by
    have h := doubleDualTensorIso_naturality f (𝟙 X')
    simp only [tensorHom_id, rightAdjointMate_id] at h
    simp only [doubleDualFunctor_obj, doubleDualFunctor_map, Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, h]
  μIso_hom_natural_right {X Y} X' f := by
    have h := doubleDualTensorIso_naturality (𝟙 X') f
    simp only [id_tensorHom, rightAdjointMate_id] at h
    simp only [doubleDualFunctor_obj, doubleDualFunctor_map, Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, h]
  associativity X Y Z := by
    simp only [doubleDualFunctor_obj, doubleDualFunctor_map, Iso.symm_hom]
    rw [← cancel_mono (doubleDualTensorIso X (Y ⊗ Z)).hom,
      ← cancel_mono (((Xᘁ)ᘁ : C) ◁ (doubleDualTensorIso Y Z).hom)]
    simp only [Category.assoc, doubleDualTensorIso_associativity]
    simp
  left_unitality X := by
    simp only [doubleDualFunctor_obj, doubleDualFunctor_map, Iso.symm_hom]
    rw [← doubleDualTensorIso_leftUnitality X]
    simp
  right_unitality X := by
    simp only [doubleDualFunctor_obj, doubleDualFunctor_map, Iso.symm_hom]
    rw [← doubleDualTensorIso_rightUnitality X]
    simp

noncomputable instance : (doubleDualFunctor C).Monoidal :=
  (doubleDualFunctorCoreMonoidal C).toMonoidal

variable {C}

end Canon
