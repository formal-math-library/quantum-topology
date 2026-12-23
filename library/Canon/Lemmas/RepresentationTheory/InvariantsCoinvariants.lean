/-
The invariants and the coinvariants of a finite group.
-/
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Invariants

/-!
# Invariants and coinvariants

In characteristic zero the average over a finite group is an inverse of the map from the invariants
of a representation to its coinvariants.

## Main results

* `Representation.bijective_mk_invariants`: the map is bijective.
-/

noncomputable section

namespace Representation

variable {k G V : Type*} [Field k] [CharZero k] [Group G] [Finite G] [AddCommGroup V] [Module k V]

/-- The invariants of a finite group in characteristic zero map bijectively to the coinvariants. -/
theorem bijective_mk_invariants (ρ : Representation k G V) :
    Function.Bijective fun v : ρ.invariants => Coinvariants.mk ρ v.1 := by
  have := Fintype.ofFinite G
  have := invertibleOfNonzero (Nat.cast_ne_zero (R := k).2 (Fintype.card_ne_zero (α := G)))
  have hρ x : averageMap ρ x = ⅟(Fintype.card G : k) • ∑ g, ρ g x := by
    simp [averageMap, GroupAlgebra.average]
  have hg g : averageMap ρ ∘ₗ ρ g = averageMap ρ := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, hρ, hρ, ← Equiv.sum_comp (Equiv.mulRight g) fun h => ρ h x]
    simp
  refine ⟨fun v w h => Subtype.ext ?_, fun x => ?_⟩
  · have h := congrArg (Coinvariants.lift ρ (averageMap ρ) hg) h
    simpa only [Coinvariants.lift_mk, averageMap_id ρ _ v.2, averageMap_id ρ _ w.2] using h
  · obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective ρ x
    refine ⟨⟨averageMap ρ x, averageMap_invariant ρ x⟩, ?_⟩
    dsimp only
    rw [hρ, map_smul, map_sum, invOf_smul_eq_iff]
    simp [Coinvariants.mk_self_apply, Nat.cast_smul_eq_nsmul k]

end Representation
