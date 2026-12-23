/-
The ends along which the proofs on rational surgery glue spaces.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.EndGluing
import Canon.Published3.Topology.CollarAtInfinity

/-!
# Ends in the proofs on rational surgery

The ends along which these proofs glue two spaces are the collars at infinity.

## Main results

* `Published3.Links.RationalSurgery.isCylinderEnd_iff`
-/

namespace Published3.Links.RationalSurgery

/-- A map of a cylinder is an end in the proofs on rational surgery exactly when it is a collar at
infinity. -/
theorem isCylinderEnd_iff {L A : Type} [TopologicalSpace L] [TopologicalSpace A] (c : L × ℝ → A) :
    FurtherProofs.RationalSurgery.CassonGordon.IsCylinderEnd c ↔ IsCollarAtInfinity c := by
  have hS (S : Set ℝ) : (Set.univ : Set L) ×ˢ S = {p | p.2 ∈ S} := by
    ext
    simp
  exact ⟨fun h => ⟨h.1, fun t => hS (Set.Ici t) ▸ h.2 t, fun t => hS (Set.Ioi t) ▸ h.3 t⟩,
    fun h => ⟨h.1, fun t => (hS (Set.Ici t)).symm ▸ h.2 t, fun t => (hS (Set.Ioi t)).symm ▸ h.3 t⟩⟩

end Published3.Links.RationalSurgery
