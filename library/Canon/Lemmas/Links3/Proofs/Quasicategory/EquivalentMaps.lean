/-
Maps joined by a zigzag of invertible homotopies and naturally equivalent functors.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.InfinityCat.EquivalentFunctors
import Canon.Lemmas.FoundationalLemmas.Joyal.RestrictionBijective
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMaps

/-!
# Equivalent maps into an infinity-category

Two maps of simplicial sets are `SSet.AreEquivalentMaps` when a zigzag of homotopies with invertible
tracks joins them.  When the target is an infinity-category, one homotopy suffices, and the relation
is natural equivalence of functors, `InfinityCat.AreEquivalentFunctors`.

## Main results

* `Published3.Links.EquivalentMaps.areEquivalentMaps_iff`: the two relations agree.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace Published3.Links.EquivalentMaps

variable {X Y : SSet.{u}} [Quasicategory Y] {f g : X ⟶ Y}

/-- **Equivalent maps.** Two maps from a simplicial set to an infinity-category are joined by a
zigzag of invertible homotopies exactly when they are naturally equivalent. -/
theorem areEquivalentMaps_iff :
    AreEquivalentMaps f g ↔ InfinityCat.AreEquivalentFunctors f g := by
  have key : ∀ f g : X ⟶ Y, (∃ H : Homotopy f g, H.IsInvertible) ↔
      InfinityCat.AreEquivalentFunctors f g := fun f g =>
    InfinityCat.areNaturallyEquivalent_iff.symm.trans
      FoundationalLemmas.Joyal.natEquiv_iff_areNaturallyEquivalent.symm
  refine ⟨fun H => ?_, fun H => Relation.EqvGen.rel _ _ ((key f g).2 H)⟩
  induction H with
  | rel f g h => exact (key f g).1 h
  | refl f => exact ⟨Iso.refl _⟩
  | symm f g _ ih => exact ⟨ih.some.symm⟩
  | trans f g h _ _ ih ih' => exact ⟨ih.some ≪≫ ih'.some⟩

end Published3.Links.EquivalentMaps
