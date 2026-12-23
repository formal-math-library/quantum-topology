import Canon.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.Complex.Basic

/-!
# Bending a morphism out of the unit object

Let a fusion category `C` act on a category `M`, let `S` be a simple object of `C` and
`v : 𝟙 ⟶ B ⊗ S` a nonzero morphism. Then a morphism `η : S ⊙ₗ Y ⟶ m` of `M` is determined by the
composite `v ⊵ₗ Y ≫ αₗ ≫ B ⊴ₗ η : 𝟙 ⊙ₗ Y ⟶ B ⊙ₗ m`.

The proof bends `v` down: with a right dual `D` of `B`, the morphism `v` is
`η_ B D ≫ B ◁ v'` for a nonzero `v' : D ⟶ S`, which has a section since `S` is simple and `C` is
semisimple; the composite is then the image of `v' ⊵ₗ Y ≫ η` under the bijection of the
adjunction between the actions of `D` and of `B`.

## Main results

* `TensorCat.exists_section_of_ne_zero_to_simple`: a nonzero morphism to a simple object of a
  locally finite semisimple category has a section.
* `TensorCat.exists_coevaluation_comp_whiskerLeft_eq_and_ne_zero`: bending `v : 𝟙 ⟶ B ⊗ S`.
* `TensorCat.eq_zero_of_actionHomLeft_comp_actionHomRight_eq_zero`: the injectivity.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

namespace TensorCat

section Section

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- In a locally finite semisimple category a nonzero morphism to a simple object has a
section. -/
theorem exists_section_of_ne_zero_to_simple [IsLocallyFinite k C] [IsSemisimple C] {X S : C}
    [Simple S] {f : X ⟶ S} (hf : f ≠ 0) : ∃ s : S ⟶ X, s ≫ f = 𝟙 S := by
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f
  have hne : g ≫ f ≠ 0 := fun h0 => hf (by rw [← hg, h0, comp_zero])
  have hiso : IsIso (g ≫ f) :=
    SemisimpleAbelian.isIso_of_simple_of_isLocallyFinite k ‹Simple S› ‹Simple S› _ hne
  exact ⟨inv (g ≫ f) ≫ g, by rw [Category.assoc, IsIso.inv_hom_id]⟩

end Section

section Bend

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- Bending a morphism `v : 𝟙 ⟶ B ⊗ S` along an exact pairing of `B` with `D`: it is
`η_ B D ≫ B ◁ v'` for a morphism `v' : D ⟶ S`, and `v'` is nonzero when `v` is. -/
theorem exists_coevaluation_comp_whiskerLeft_eq_and_ne_zero (B D : C) [ExactPairing B D] {S : C}
    (v : 𝟙_ C ⟶ B ⊗ S) : ∃ v' : D ⟶ S, v = η_ B D ≫ B ◁ v' ∧ (v ≠ 0 → v' ≠ 0) := by
  refine ⟨(ρ_ D).inv ≫ (tensorLeftHomEquiv (𝟙_ C) B D S).symm v, ?_, ?_⟩
  · have h1 : v = tensorLeftHomEquiv (𝟙_ C) B D S ((tensorLeftHomEquiv (𝟙_ C) B D S).symm v) :=
      (Equiv.apply_symm_apply _ _).symm
    have h2 : ∀ w : D ⊗ 𝟙_ C ⟶ S, tensorLeftHomEquiv (𝟙_ C) B D S w =
        η_ B D ≫ B ◁ ((ρ_ D).inv ≫ w) := by
      intro w
      change (λ_ (𝟙_ C)).inv ≫ η_ B D ▷ 𝟙_ C ≫ (α_ B D (𝟙_ C)).hom ≫ B ◁ w = _
      rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc (η_ B D)]
      have h3 : (λ_ (𝟙_ C)).inv ≫ η_ B D ▷ 𝟙_ C ≫ (α_ B D (𝟙_ C)).hom =
          η_ B D ≫ B ◁ (ρ_ D).inv := by
        monoidal
      rw [← h3]
      simp only [Category.assoc]
    rw [← h2]
    exact h1
  · intro hv h0
    apply hv
    have h4 : (tensorLeftHomEquiv (𝟙_ C) B D S).symm v = 0 := by
      have h5 := congrArg (fun f => (ρ_ D).hom ≫ f) h0
      simpa using h5
    have h6 : v = tensorLeftHomEquiv (𝟙_ C) B D S 0 := by
      rw [← h4, Equiv.apply_symm_apply]
    rw [h6]
    change (λ_ (𝟙_ C)).inv ≫ η_ B D ▷ 𝟙_ C ≫ (α_ B D (𝟙_ C)).hom ≫ B ◁ (0 : D ⊗ 𝟙_ C ⟶ S) = 0
    rw [MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero, comp_zero]

end Bend

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]

/-- **Bending.** For a simple object `S` of a fusion category acting on `M` and a nonzero
`v : 𝟙 ⟶ B ⊗ S`, the map `η ↦ v ⊵ₗ Y ≫ αₗ ≫ B ⊴ₗ η` on the morphisms `S ⊙ₗ Y ⟶ m` is
injective: a morphism `η` that it sends to zero is zero.

With a right dual `D` of `B` one has `v = η_ B D ≫ B ◁ v'` for a nonzero `v' : D ⟶ S`, which
has a section `s`. The composite is `η_ B D ⊵ₗ Y ≫ αₗ ≫ B ⊴ₗ (v' ⊵ₗ Y ≫ η)`, the image of
`v' ⊵ₗ Y ≫ η` under the bijection of the adjunction between the actions of `D` and `B`; so
`v' ⊵ₗ Y ≫ η = 0` and `η = s ⊵ₗ Y ≫ v' ⊵ₗ Y ≫ η = 0`. -/
theorem eq_zero_of_actionHomLeft_comp_actionHomRight_eq_zero [ActionLinear ℂ C M]
    {B S : C} [Simple S] {v : 𝟙_ C ⟶ B ⊗ S}
    (hv : v ≠ 0) {Y m : M} (η : S ⊙ₗ Y ⟶ m)
    (h : v ⊵ₗ Y ≫ (αₗ B S Y).hom ≫ B ⊴ₗ η = 0) : η = 0 := by
  obtain ⟨hr⟩ := IsMultitensor.rigid (k := ℂ) (C := C)
  have hadd : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  obtain ⟨v', hv', hne⟩ := exists_coevaluation_comp_whiskerLeft_eq_and_ne_zero B Bᘁ v
  obtain ⟨s, hs⟩ := exists_section_of_ne_zero_to_simple ℂ (hne hv)
  -- the composite is the image of `v' ⊵ₗ Y ≫ η` under the adjunction
  have h1 : v ⊵ₗ Y ≫ (αₗ B S Y).hom ≫ B ⊴ₗ η =
      η_ B Bᘁ ⊵ₗ Y ≫ (αₗ B Bᘁ Y).hom ≫ B ⊴ₗ (v' ⊵ₗ Y ≫ η) := by
    rw [hv', comp_actionHomLeft, whiskerLeft_actionHomLeft, actionHomRight_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h2 : (actionLeftAdjunction M B Bᘁ).homEquiv Y m (v' ⊵ₗ Y ≫ η) =
      (actionLeftAdjunction M B Bᘁ).homEquiv Y m 0 := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    change ((λₗ Y).inv ≫ η_ B Bᘁ ⊵ₗ Y ≫ (αₗ B Bᘁ Y).hom) ≫ B ⊴ₗ (v' ⊵ₗ Y ≫ η) =
      ((λₗ Y).inv ≫ η_ B Bᘁ ⊵ₗ Y ≫ (αₗ B Bᘁ Y).hom) ≫ B ⊴ₗ (0 : Bᘁ ⊙ₗ Y ⟶ m)
    rw [ActionLinear.actionHomRight_zero ℂ, comp_zero]
    simp only [Category.assoc]
    rw [← h1, h, comp_zero]
  have h3 : v' ⊵ₗ Y ≫ η = 0 := ((actionLeftAdjunction M B Bᘁ).homEquiv Y m).injective h2
  calc η = (s ≫ v') ⊵ₗ Y ≫ η := by rw [hs, id_actionHomLeft, Category.id_comp]
    _ = s ⊵ₗ Y ≫ v' ⊵ₗ Y ≫ η := by rw [comp_actionHomLeft, Category.assoc]
    _ = 0 := by rw [h3, comp_zero]

end TensorCat
