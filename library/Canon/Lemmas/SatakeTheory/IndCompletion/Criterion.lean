import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.SatakeTheory.CardinalIndCompletion

/-!
# The three conditions of the recognition of completions under `κ`-filtered colimits

Between infinity-categories whose target has small `κ`-filtered colimits, a map exhibits a
completion under these exactly when it is fully faithful, has `κ`-compact values, and these generate
the target under small `κ`-filtered colimits.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.11 (2).

## Main result

* `SatakeTheory.IndCompletion.isCardinalIndCompletion_iff`
-/

universe w u

open CategoryTheory SSet Simplicial

namespace SatakeTheory.IndCompletion

/-- For a map `f` to an infinity-category with small `κ`-filtered colimits, `f` exhibits a
completion under these if and only if `f` is fully faithful, takes `κ`-compact values, and its
values generate the target under small `κ`-filtered colimits. -/
theorem isCardinalIndCompletion_iff {κ : Cardinal.{w}} {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] (hD : HasCardinalFilteredColimits κ D) (f : C ⟶ D) :
    IsCardinalIndCompletion κ f ↔
      InfinityCat.IsFullyFaithful f ∧ (∀ c, IsCardinalCompact κ (f.app _ c)) ∧
        GeneratesUnderCardinalFilteredColimits κ
          (Set.range fun c ↦ f.app (Opposite.op ⦋0⦌) c) := by
  rw [← FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨inferInstance, inferInstance, hD, h⟩⟩

end SatakeTheory.IndCompletion
