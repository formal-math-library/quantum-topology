/-
The classes of minimal non-degenerate extensions in all universes.
-/
import Canon.Lemmas.ModularExtension.Minimal.Model
import Canon.Lemmas.TensorCat.FPdimCatOne

/-!
# Minimal extensions with objects and morphisms in any universes

The elements of `TensorCat.MinimalMext B` are the equivalence classes of all minimal non-degenerate
extensions of `B`, whatever the universes of their objects and morphisms.

## Main results

* `TensorCat.IsMinimalExtension.existsUnique_mk_eq_iff`
-/

universe v v₂ u u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **The classes of minimal extensions do not depend on universes.** Every minimal non-degenerate
extension `ι : B ⥤ M` has exactly one class in `MinimalMext B`, that of the members of
`MinimalExtension B` which are equivalent to it. -/
theorem IsMinimalExtension.existsUnique_mk_eq_iff {B : Type u} [Category.{v} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] {M : Type u₂} [Category.{v₂} M]
    [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M] {ι : B ⥤ M} [ι.Braided]
    (h : IsMinimalExtension ι) :
    ∃! c : MinimalMext B, ∀ E : MinimalExtension B,
      MinimalMext.mk E = c ↔ IsEquivalentExtension E.ι ι := by
  have hM := h.isFusion
  have : IsLocallyFinite ℂ M := hM.toIsLocallyFinite
  have : LocallySmall.{v} M := ⟨fun X Y =>
    haveI := IsLocallyFinite.finite_hom (k := ℂ) X Y
    Module.Finite.small.{v} ℂ (X ⟶ Y)⟩
  obtain ⟨D, iD, iP, iL, iM, hD⟩ := exists_isTensorEquivalent_of_locallySmall.{0, v, v₂, u₂} ℂ M
  obtain ⟨G, hGm, hGt, hGe⟩ := hD.symm
  let _ : BraidedCategory D := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  let a : D ≌ M := G.asEquivalence
  let _ : a.functor.Braided := ‹G.Braided›
  let _ : a.inverse.Braided := inverseBraided a
  have : a.functor.Additive := hGt.1
  have : a.functor.Linear ℂ := hGt.2.1
  obtain ⟨E, hE⟩ :=
    (h.comp_equivalence a.inverse).exists_minimalExtension_isEquivalentExtension
  have hE' : IsEquivalentExtension E.ι ι :=
    hE.trans (IsEquivalentExtension.comp_equivalence ι a.inverse).symm
  have key (E₁ E₂ : MinimalExtension B) :
      MinimalMext.mk E₁ = MinimalMext.mk E₂ ↔ IsEquivalentExtension E₁.ι E₂.ι :=
    ⟨fun h => (Equivalence.eqvGen_iff ⟨fun E : MinimalExtension B => IsEquivalentExtension.refl E.ι,
      fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩).1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩
  refine ⟨MinimalMext.mk E, fun E' => (key E' E).trans
    ⟨fun h => h.trans hE', fun h => h.trans hE'.symm⟩, fun c hc => ((hc E).2 hE').symm⟩

end TensorCat
