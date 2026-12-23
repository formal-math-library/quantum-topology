import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.TensorCat.SmallModel
import Canon.Lemmas.TensorCat.WittGroup.SmallModels
import Canon.ModularExtension.MinimalClasses

/-!
# Minimal extensions in any universe

A minimal extension of `B` whose objects form a type of any universe is equivalent to one whose
objects lie in the universe of those of `B`, a member of `TensorCat.MinimalExtension B`.
-/

universe v u u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A minimal extension with objects in any universe is equivalent to a
`TensorCat.MinimalExtension`. -/
theorem IsMinimalExtension.exists_minimalExtension_isEquivalentExtension {B : Type u}
    [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]
    {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M] {ι : B ⥤ M} [ι.Braided] (h : IsMinimalExtension ι) :
    ∃ E : MinimalExtension B, IsEquivalentExtension E.ι ι := by
  have := h.isFusion
  obtain ⟨D, iD, iP, iL, iM, hF, G, hGm, hGt, hGe⟩ :=
    exists_small_isFusion_isTensorEquivalent.{0, v, u} ℂ M
  let _ : BraidedCategory D := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  let a : D ≌ M := G.asEquivalence
  let _ : a.functor.Braided := ‹G.Braided›
  let _ : a.inverse.Braided := inverseBraided a
  have : a.functor.Additive := hGt.1
  have : a.functor.Linear ℂ := hGt.2.1
  exact ⟨⟨D, ι ⋙ a.inverse, h.comp_equivalence a.inverse⟩,
    (IsEquivalentExtension.comp_equivalence ι a.inverse).symm⟩

end TensorCat
