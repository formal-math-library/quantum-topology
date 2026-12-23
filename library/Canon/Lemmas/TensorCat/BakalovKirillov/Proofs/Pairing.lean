/-
Pairings of the objects of a ribbon category.
-/
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.BakalovKirillov.Basic
import Canon.Lemmas.TensorCat.Shadow.Caps
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Gluing

/-!
# Pairings of objects

A pairing `Y ⊗ X ⟶ 𝟙` is the same as a morphism from `Y` to the dual of `X`.  So a simple object has
pairings with the simple object of the class of its dual only, and these are the multiples of one.

## Main definitions

* `TensorCat.BakalovKirillov.dualHom X Y`: pairings of `Y` and `X` as morphisms from `Y` to `Xᘁ`.

## Main results

* `TensorCat.BakalovKirillov.whiskerRight_dualHom`: the pairing is the evaluation after this
  morphism.
* `TensorCat.BakalovKirillov.pairing_eq_zero`, `TensorCat.BakalovKirillov.exists_eq_smul_pairing`:
  the pairings of simple objects.
* `TensorCat.BakalovKirillov.turnCap_comp`: pairings are turned to the other side naturally.
-/

universe v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory
open BordismPresentation.ModularFunctor (contractPair dualOutIso pairing)
open BordismPresentation.ModularFunctor.Labels (eq_zero_of_ne exists_eq_smul_id)

noncomputable section

namespace TensorCat.BakalovKirillov

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}

/-- The contraction of two neighbours of a word by a pairing. -/
theorem pairWord_eq_contractPair (p : Y ⊗ X ⟶ 𝟙_ C) (A B : List C) :
    pairWord p A B = contractPair A p B := by
  induction A with
  | nil => rfl
  | cons U A ih => exact congrArg (fun f => (α_ U _ _).hom ≫ U ◁ f) ih

/-- Turning pairings to the other side is natural. -/
theorem turnCap_comp [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) {X' Y' : C} (c : X ⊗ X' ⟶ 𝟙_ C)
    (f : Y ⟶ X) (g : Y' ⟶ X') :
    (g ⊗ₘ f) ≫ Shadow.turnCap θ c = Shadow.turnCap θ ((f ⊗ₘ g) ≫ c) := by
  have h := θ.hom.naturality g
  simp only [Functor.id_map] at h
  rw [Shadow.turnCap, Shadow.turnCap, ← BraidedCategory.braiding_naturality_assoc, ← tensorHom_id,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h,
    Category.comp_id, Category.id_comp]

variable [RightRigidCategory C]

/-- Every pairing of `Y` and `X` is the evaluation of `X` after a morphism from `Y` to the dual. -/
theorem exists_whiskerRight_evaluation (p : Y ⊗ X ⟶ 𝟙_ C) :
    ∃ s : Y ⟶ Xᘁ, s ▷ X ≫ ε_ X Xᘁ = p := by
  refine ⟨tensorRightHomEquiv _ _ _ _ p ≫ (λ_ _).hom,
    (tensorRightHomEquiv _ _ Xᘁ _).injective ?_⟩
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

variable [Preadditive C] [Linear ℂ C]

section

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Pairings of `Y` and `X` as morphisms from `Y` to the dual of `X`. -/
def dualHom (X Y : C) : (Y ⊗ X ⟶ 𝟙_ C) ≃ₗ[ℂ] (Y ⟶ Xᘁ) :=
  (tensorRightHomLinearEquiv Y X Xᘁ (𝟙_ C)).trans (Linear.homCongr ℂ (Iso.refl _) (λ_ _))

/-- The morphism of the evaluation after `s` is `s`. -/
theorem dualHom_whiskerRight (s : Y ⟶ Xᘁ) : dualHom X Y (s ▷ X ≫ ε_ X Xᘁ) = s := by
  have h : dualHom X Y (s ▷ X ≫ ε_ X Xᘁ) =
      tensorRightHomEquiv Y X Xᘁ (𝟙_ C) (s ▷ X ≫ ε_ X Xᘁ) ≫ (λ_ Xᘁ).hom := by
    simp [dualHom, Linear.homCongr, tensorRightHomLinearEquiv]
  rw [h, tensorRightHomEquiv_whiskerRight_comp_evaluation, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- A pairing is the evaluation after its morphism. -/
theorem whiskerRight_dualHom (p : Y ⊗ X ⟶ 𝟙_ C) : dualHom X Y p ▷ X ≫ ε_ X Xᘁ = p := by
  obtain ⟨s, rfl⟩ := exists_whiskerRight_evaluation p
  rw [dualHom_whiskerRight]

end

variable [IsFusion ℂ C]

/-- A morphism to the dual of a simple object from a simple object of another class is zero. -/
theorem eq_zero_of_ne_dual {i j : SimpleClass C} (h : j ≠ SimpleClass.dual ℂ i)
    (f : j.out ⟶ (i.out)ᘁ) : f = 0 := by
  have := congrArg (· ≫ (dualOutIso i).inv) (eq_zero_of_ne h (f ≫ (dualOutIso i).hom))
  simpa using this

/-- The morphisms to the dual of a simple object from the simple object of its class are the
multiples of one. -/
theorem exists_eq_smul_inv {i : SimpleClass C} (f : (SimpleClass.dual ℂ i).out ⟶ (i.out)ᘁ) :
    ∃ c : ℂ, f = c • (dualOutIso i).inv := by
  obtain ⟨c, hc⟩ := exists_eq_smul_id _ (f ≫ (dualOutIso i).hom)
  exact ⟨c, by simpa using congrArg (· ≫ (dualOutIso i).inv) hc⟩

/-- A simple object has no pairings but zero with the simple objects outside the class of its
dual. -/
theorem pairing_eq_zero {i j : SimpleClass C} (h : j ≠ SimpleClass.dual ℂ i)
    (p : j.out ⊗ i.out ⟶ 𝟙_ C) : p = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  obtain ⟨f, rfl⟩ := exists_whiskerRight_evaluation p
  rw [eq_zero_of_ne_dual h f, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]

/-- The pairings of a simple object and the simple object of the class of its dual are the multiples
of one. -/
theorem exists_eq_smul_pairing {i : SimpleClass C}
    (p : (SimpleClass.dual ℂ i).out ⊗ i.out ⟶ 𝟙_ C) : ∃ c : ℂ, p = c • pairing i := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨f, rfl⟩ := exists_whiskerRight_evaluation p
  obtain ⟨c, rfl⟩ := exists_eq_smul_inv f
  exact ⟨c, by rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, pairing]⟩

end TensorCat.BakalovKirillov
