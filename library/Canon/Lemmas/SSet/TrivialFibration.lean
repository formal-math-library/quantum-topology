import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.Lemmas.ComplementaryLemmas.KanQuillenModel
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Trivial fibrations of simplicial sets

A map of simplicial sets has the right lifting property against all injective maps if and only if
it has this property against the boundary of each simplex. These maps are the Kan fibrations that
are weak equivalences.

## Main results

* `SSet.trivialFibrations_iff_boundary`
* `SSet.trivialFibrations_iff_fibration_and_isWeakEquivalence`
-/

universe u

open CategoryTheory HomotopicalAlgebra MorphismProperty Simplicial SSet.modelCategoryQuillen

namespace SSet

variable {X Y : SSet.{u}} (p : X ⟶ Y)

/-- A map is a trivial fibration if and only if each simplex of its target whose boundary lifts
has a lift with that boundary. -/
theorem trivialFibrations_iff_boundary :
    trivialFibrations p ↔ ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : Δ[n].Subcomplex).ι p := by
  rw [trivialFibrations, rlp_monomorphisms]
  refine ⟨fun h n => h _ (boundary_ι_mem_I n), fun h A B i hi => ?_⟩
  obtain ⟨n⟩ := hi
  exact h n

/-- The trivial fibrations are the Kan fibrations that are weak equivalences. -/
theorem trivialFibrations_iff_fibration_and_isWeakEquivalence :
    trivialFibrations p ↔ Fibration p ∧ IsWeakEquivalence p := by
  rw [Ulift.isWeakEquivalence_iff_higherCat, trivialFibrations,
    ← ComplementaryLemmas.trivialFibrations_eq_rlp]
  exact ⟨fun h => ⟨⟨h.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

end SSet
