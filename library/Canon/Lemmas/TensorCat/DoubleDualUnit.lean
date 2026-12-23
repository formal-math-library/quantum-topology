/-
The double dual functor of a right rigid monoidal category: evaluations and coevaluations.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.TensorCat.DoubleDualMonoidal

/-!
# The double dual of evaluations and coevaluations

In a right rigid monoidal category the double dual `X ↦ Xᘁᘁ` is a monoidal functor through the
comparison `CategoryTheory.doubleDualTensorHom` of double duals of tensor products and the
comparison `TensorCat.doubleDualUnitIso` of the double dual of the unit object with the unit
object. This file proves that it carries the evaluation and the coevaluation of an object `X`
to those of `Xᘁᘁ` (`TensorCat.doubleDualTensorHom_comp_evaluation`,
`TensorCat.doubleMate_coevaluation_comp_doubleDualTensorHom`).

A consequence for a natural family of isomorphisms `g_X : X ≅ Xᘁᘁᘁᘁ` compatible with the tensor
product, with no further hypothesis on the category: it is compatible with duals
(`TensorCat.hom_rightDual_comp_rightAdjointMate_hom`).

Throughout, the dual `𝟙ᘁ` of the unit object is the one chosen by the rigid structure, as for
every other object, and not the unit object itself; the local instance priority below makes the
statements of this file read `𝟙ᘁ` in that way.
-/

universe v u

namespace TensorCat

open CategoryTheory Category MonoidalCategory ExactPairing

section

attribute [local instance 2000] RightRigidCategory.rightDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The dual of the evaluation of `X` is the coevaluation of `Xᘁ`, through the comparisons of
duals of the unit object and of a tensor product. -/
theorem unitIsoRightDual_hom_comp_rightAdjointMate_evaluation (X : C) :
    (unitIsoRightDual (C := C)).hom ≫ (ε_ X (Xᘁ : C))ᘁ =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (rightDualTensorIso (Xᘁ : C) X).inv := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := (Xᘁ : C) ⊗ X)
  rw [comp_whiskerRight, assoc, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    unitIsoRightDual_hom_whiskerRight_evaluation, comp_whiskerRight, assoc,
    rightDualTensorIso_inv_whiskerRight_evaluation]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Xᘁ : C) ⊗≫
          (Xᘁ : C) ◁ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ▷ X ⊗≫ ε_ X (Xᘁ : C) := by monoidal
    _ = _ := by
      rw [evaluation_coevaluation'']
      monoidal

/-- The dual of the coevaluation of `Y` is the evaluation of `Yᘁ`, through the comparisons of
duals of the unit object and of a tensor product. -/
theorem rightDualTensorIso_inv_comp_rightAdjointMate_coevaluation (Y : C) :
    (rightDualTensorIso Y (Yᘁ : C)).inv ≫ (η_ Y (Yᘁ : C))ᘁ =
      ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (unitIsoRightDual (C := C)).hom := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := 𝟙_ C)
  rw [comp_whiskerRight, assoc, rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    rightDualTensorIso_inv_whiskerRight_evaluation, comp_whiskerRight, assoc,
    unitIsoRightDual_hom_whiskerRight_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ ((Yᘁ : C)ᘁ : C) ◁ ((Yᘁ : C) ◁ η_ Y (Yᘁ : C) ⊗≫ ε_ Y (Yᘁ : C) ▷ (Yᘁ : C)) ⊗≫
          ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) := by monoidal
    _ = _ := by
      rw [coevaluation_evaluation'']
      monoidal

variable (C) in
/-- The comparison of the double dual of the unit object with the unit object. -/
def doubleDualUnitIso : (((𝟙_ C)ᘁ : C)ᘁ : C) ≅ 𝟙_ C where
  hom := (unitIsoRightDual (C := C)).homᘁ ≫ (unitIsoRightDual (C := C)).inv
  inv := (unitIsoRightDual (C := C)).hom ≫ (unitIsoRightDual (C := C)).invᘁ
  hom_inv_id := by
    rw [assoc, Iso.inv_hom_id_assoc, ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by
    rw [assoc, ← comp_rightAdjointMate_assoc, Iso.hom_inv_id, rightAdjointMate_id, id_comp,
      Iso.hom_inv_id]

/-- The double dual of the evaluation of `X` is the evaluation of `Xᘁᘁ`, through the comparisons
of double duals of a tensor product and of the unit object. -/
theorem doubleDualTensorHom_comp_evaluation (X : C) :
    doubleDualTensorHom (Xᘁ : C) X ≫ ε_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) =
      ((ε_ X (Xᘁ : C))ᘁ)ᘁ ≫ (doubleDualUnitIso C).hom := by
  have hB : (rightDualTensorIso (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).hom ≫
        ε_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) =
      (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C))ᘁ ≫ (unitIsoRightDual (C := C)).inv := by
    rw [Iso.eq_comp_inv, assoc,
      ← rightDualTensorIso_inv_comp_rightAdjointMate_coevaluation (Xᘁ : C), Iso.hom_inv_id_assoc]
  have hA := congrArg rightAdjointMate (unitIsoRightDual_hom_comp_rightAdjointMate_evaluation X)
  rw [comp_rightAdjointMate, comp_rightAdjointMate] at hA
  dsimp only [doubleDualTensorHom, doubleDualUnitIso]
  rw [assoc, hB, ← reassoc_of% hA]

/-- The double dual of the coevaluation of `X` is the coevaluation of `Xᘁᘁ`, through the
comparisons of double duals of the unit object and of a tensor product. -/
theorem doubleMate_coevaluation_comp_doubleDualTensorHom (X : C) :
    ((η_ X (Xᘁ : C))ᘁ)ᘁ ≫ doubleDualTensorHom X (Xᘁ : C) =
      (doubleDualUnitIso C).hom ≫ η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) := by
  have hB := congrArg rightAdjointMate (rightDualTensorIso_inv_comp_rightAdjointMate_coevaluation X)
  rw [comp_rightAdjointMate, comp_rightAdjointMate] at hB
  have hA : (ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C))ᘁ ≫ (rightDualTensorIso ((Xᘁ : C)ᘁ : C) (Xᘁ : C)).hom =
      (unitIsoRightDual (C := C)).inv ≫ η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) := by
    rw [Iso.eq_inv_comp, ← assoc, unitIsoRightDual_hom_comp_rightAdjointMate_evaluation (Xᘁ : C),
      assoc, Iso.inv_hom_id, comp_id]
  dsimp only [doubleDualTensorHom, doubleDualUnitIso]
  rw [reassoc_of% hB, hA, assoc]

variable {g : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)}

/-- A natural family of isomorphisms `g_X : X ≅ Xᘁᘁᘁᘁ` compatible with the tensor product is
compatible with duals: the component at `Vᘁ` is the inverse of the dual of the component at
`V`. -/
theorem hom_rightDual_comp_rightAdjointMate_hom
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (htensor : ∀ X Y : C,
      (g (X ⊗ Y)).hom ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
          doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) =
        (g X).hom ⊗ₘ (g Y).hom)
    (V : C) : (g (Vᘁ : C)).hom ≫ ((g V).hom)ᘁ = 𝟙 (Vᘁ : C) := by
  have hu : (doubleDualUnitIso C).inv ≫ (((doubleDualUnitIso C).inv)ᘁ)ᘁ = (g (𝟙_ C)).hom :=
    comp_doubleDual_eq_of_left_unitality hnat htensor (doubleDualUnitIso C).symm
      (doubleDualTensorHom_left_unitality rfl)
  have h0 : (g (𝟙_ C)).hom ≫ (((doubleDualUnitIso C).hom)ᘁ)ᘁ ≫ (doubleDualUnitIso C).hom =
      𝟙 (𝟙_ C) := by
    have h3 : (((doubleDualUnitIso C).inv)ᘁ)ᘁ ≫ (((doubleDualUnitIso C).hom)ᘁ)ᘁ = 𝟙 _ := by
      rw [← doubleDual_comp, Iso.inv_hom_id, doubleDual_id]
    rw [← hu, assoc, reassoc_of% h3, Iso.inv_hom_id]
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := V)
  have h1 := doubleDualTensorHom_comp_evaluation ((Vᘁ : C)ᘁ : C)
  have h2 := congrArg (fun t => rightAdjointMate (rightAdjointMate t))
    (doubleDualTensorHom_comp_evaluation V)
  simp only [doubleDual_comp] at h2
  rw [comp_whiskerRight, assoc, rightAdjointMate_comp_evaluation, id_whiskerRight, id_comp,
    ← tensorHom_def_assoc, ← htensor, assoc, assoc, h1, reassoc_of% h2, ← reassoc_of% hnat,
    h0, comp_id]

end

end TensorCat
