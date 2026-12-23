/-
Evaluations, coevaluations and duals of isomorphisms between objects and their double duals.
-/
import Canon.Lemmas.TensorCat.DoubleDualMonoidal
import Canon.Lemmas.TensorCat.DoubleDualUnit

/-!
# Isomorphisms with the double dual and the duality pairings

Let `C` be a monoidal category with right duals and `ψ : V ≅ Vᘁᘁ` an isomorphism of an object
with its double dual. The dual `Vᘁ` has the isomorphism `(ψᘁ)⁻¹ : Vᘁ ≅ Vᘁᘁᘁ`, the comparison of
double duals turns `ψ ⊗ (ψᘁ)⁻¹` and `(ψᘁ)⁻¹ ⊗ ψ` into isomorphisms of `V ⊗ Vᘁ` and `Vᘁ ⊗ V` with
their double duals, and the unit object has a canonical isomorphism with its double dual.

* `TensorCat.tensorHom_comp_tensorHom_comp_inv_doubleDualTensorHom`: tensor products of
  morphisms that intertwine such isomorphisms intertwine their tensor products.
* `TensorCat.coevaluation_comp_tensorHom_comp_inv_doubleDualTensorHom`,
  `TensorCat.evaluation_comp_doubleDualUnitIso_inv`: the coevaluation `𝟙 ⟶ V ⊗ Vᘁ` and the
  evaluation `Vᘁ ⊗ V ⟶ 𝟙` intertwine these isomorphisms, `f ≫ φ = ψ ≫ fᘁᘁ`.
* `TensorCat.rightAdjointMate_inv_comp_eq`: if `ψ ≫ ψᘁᘁ` is the component at `V` of a natural
  family of isomorphisms `g_X : X ≅ Xᘁᘁᘁᘁ` compatible with the tensor product, then `(ψᘁ)⁻¹`
  has the same property at `Vᘁ`.

In this file the dual of the unit object is the dual chosen by the right rigid structure, as
for every other object.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section

attribute [local instance 2000] RightRigidCategory.rightDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The tensor product of two morphisms that intertwine morphisms to the double duals
intertwines the morphisms that the comparison of double duals makes of their tensor
products. -/
theorem tensorHom_comp_tensorHom_comp_inv_doubleDualTensorHom {X X' Y Y' : C}
    {a : X ⟶ ((Xᘁ : C)ᘁ : C)} {a' : X' ⟶ ((X'ᘁ : C)ᘁ : C)} {b : Y ⟶ ((Yᘁ : C)ᘁ : C)}
    {b' : Y' ⟶ ((Y'ᘁ : C)ᘁ : C)} {f : X ⟶ X'} {h : Y ⟶ Y'} (hf : f ≫ a' = a ≫ (fᘁ)ᘁ)
    (hh : h ≫ b' = b ≫ (hᘁ)ᘁ) :
    (f ⊗ₘ h) ≫ (a' ⊗ₘ b') ≫ inv (doubleDualTensorHom X' Y') =
      ((a ⊗ₘ b) ≫ inv (doubleDualTensorHom X Y)) ≫ ((f ⊗ₘ h)ᘁ)ᘁ := by
  rw [tensorHom_def f h, Category.assoc,
    whiskerLeft_comp_tensorHom_comp_inv_doubleDualTensorHom a' hh, ← Category.assoc (f ▷ Y),
    ← Category.assoc (f ▷ Y), Category.assoc (f ▷ Y),
    whiskerRight_comp_tensorHom_comp_inv_doubleDualTensorHom hf b, Category.assoc,
    ← doubleDual_comp]

/-- The coevaluation of `V` intertwines the canonical isomorphism of the unit object with its
double dual and the isomorphism of `V ⊗ Vᘁ` with its double dual made of `ψ` and the inverse of
its dual. -/
theorem coevaluation_comp_tensorHom_comp_inv_doubleDualTensorHom {V : C}
    (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) :
    η_ V (Vᘁ : C) ≫ (ψ.hom ⊗ₘ ψ.invᘁ) ≫ inv (doubleDualTensorHom V (Vᘁ : C)) =
      (doubleDualUnitIso C).inv ≫ ((η_ V (Vᘁ : C))ᘁ)ᘁ := by
  have h : η_ V (Vᘁ : C) ≫ (ψ.hom ⊗ₘ ψ.invᘁ) =
      η_ ((Vᘁ : C)ᘁ : C) (((Vᘁ : C)ᘁ : C)ᘁ : C) := by
    rw [tensorHom_def', coevaluation_comp_rightAdjointMate_assoc, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  rw [← cancel_mono (doubleDualTensorHom V (Vᘁ : C)), Category.assoc, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, h, Category.assoc,
    doubleMate_coevaluation_comp_doubleDualTensorHom, Iso.inv_hom_id_assoc]

/-- The evaluation of `V` intertwines the isomorphism of `Vᘁ ⊗ V` with its double dual made of
the inverse of the dual of `ψ` and `ψ`, and the canonical isomorphism of the unit object with
its double dual. -/
theorem evaluation_comp_doubleDualUnitIso_inv {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) :
    ε_ V (Vᘁ : C) ≫ (doubleDualUnitIso C).inv =
      ((ψ.invᘁ ⊗ₘ ψ.hom) ≫ inv (doubleDualTensorHom (Vᘁ : C) V)) ≫
        ((ε_ V (Vᘁ : C))ᘁ)ᘁ := by
  have h : (ψ.invᘁ ⊗ₘ ψ.hom) ≫ ε_ ((Vᘁ : C)ᘁ : C) (((Vᘁ : C)ᘁ : C)ᘁ : C) = ε_ V (Vᘁ : C) := by
    rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  rw [← cancel_mono (doubleDualUnitIso C).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, Category.assoc, ← doubleDualTensorHom_comp_evaluation,
    IsIso.inv_hom_id_assoc, h]

/-- Let `g` be a natural family of isomorphisms `X ≅ Xᘁᘁᘁᘁ` compatible with the tensor
product. If `ψ : V ≅ Vᘁᘁ` satisfies `ψ ≫ ψᘁᘁ = g`, then the dual `(ψ⁻¹)ᘁ : Vᘁ ⟶ Vᘁᘁᘁ` of its
inverse satisfies the same equation at `Vᘁ`. -/
theorem rightAdjointMate_inv_comp_eq {g : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)}
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (htensor : ∀ X Y : C, (g (X ⊗ Y)).hom ≫ ((doubleDualTensorHom X Y)ᘁ)ᘁ ≫
        doubleDualTensorHom ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C) = (g X).hom ⊗ₘ (g Y).hom)
    {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) (hψ : ψ.hom ≫ (ψ.homᘁ)ᘁ = (g V).hom) :
    ψ.invᘁ ≫ ((ψ.invᘁ)ᘁ)ᘁ = (g (Vᘁ : C)).hom := by
  have h := hom_rightDual_comp_rightAdjointMate_hom hnat htensor V
  rw [← hψ, comp_rightAdjointMate] at h
  have h1 : ψ.homᘁ ≫ ψ.invᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, ψ.inv_hom_id, rightAdjointMate_id]
  have h2 : (ψ.invᘁ)ᘁ ≫ (ψ.homᘁ)ᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, h1, rightAdjointMate_id]
  have h3 : ((ψ.homᘁ)ᘁ)ᘁ ≫ ((ψ.invᘁ)ᘁ)ᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, h2, rightAdjointMate_id]
  calc ψ.invᘁ ≫ ((ψ.invᘁ)ᘁ)ᘁ
      = ((g (Vᘁ : C)).hom ≫ ((ψ.homᘁ)ᘁ)ᘁ ≫ ψ.homᘁ) ≫ ψ.invᘁ ≫ ((ψ.invᘁ)ᘁ)ᘁ := by
        rw [h, Category.id_comp]
    _ = (g (Vᘁ : C)).hom := by
        rw [Category.assoc, Category.assoc, ← Category.assoc (ψ.homᘁ), h1, Category.id_comp, h3,
          Category.comp_id]

end

end TensorCat
