import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus

/-!
# Reindexed and homotopic categorical equivalences

A categorical equivalence stays one after replacing it by an equivalent map, and one into a product
after reindexing the product and replacing its factors by isomorphic ones.
-/

open CategoryTheory Limits

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- A map equivalent to a categorical equivalence is a categorical equivalence. -/
theorem IsCategoricalEquivalence_o.congr_areEquivalentMaps [Quasicategory X] [Quasicategory Y]
    {f g : X ⟶ Y} (hf : IsCategoricalEquivalence_o f) (h : AreEquivalentMaps f g) :
    IsCategoricalEquivalence_o g := by
  obtain ⟨r, ⟨η, hη⟩, ε, hε⟩ := hf
  exact isCategoricalEquivalence_of_areEquivalentMaps r
    ((h.symm.postcomp r).trans (AreEquivalentMaps.of_homotopy η hη).symm)
    ((h.symm.precomp r).trans (AreEquivalentMaps.of_homotopy ε hε))

/-- A categorical equivalence into a product stays one after reindexing. -/
theorem IsCategoricalEquivalence_o.lift_reindex {ι κ : Type} {A : κ → SSet.{u}} {B : ι → SSet.{u}}
    {f : ∀ c, X ⟶ A c} (h : IsCategoricalEquivalence_o (Pi.lift f)) (e : ι ≃ κ)
    (w : ∀ i, A (e i) ≅ B i) :
    IsCategoricalEquivalence_o (Pi.lift fun i ↦ f (e i) ≫ (w i).hom) := by
  have key : (Pi.lift fun i ↦ f (e i) ≫ (w i).hom) =
      Pi.lift f ≫ (Pi.whiskerEquiv e w).inv :=
    Pi.hom_ext _ _ fun i ↦ by simp [Pi.whiskerEquiv]
  rw [key]
  exact h.comp_isIso _

end SSet
