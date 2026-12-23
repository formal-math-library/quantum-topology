import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.NeutralNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LayeredSetting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDisc

/-!
# Curves off the lower system of a setting

A curve missing the lower system of a setting is null-homotopic in the closed lower side, so it
bounds a smooth disc in the side.

## Main results

* `LayeredSetting.boundsDiscIn_of_disjoint`, `LayeredSetting.boundsDiscBelow_of_disjoint`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.LayeredSetting

variable {g : ℕ} (s : LayeredSetting g) {γ : SimpleClosedCurve (𝓡 2) s.surface.carrier}

/-- A curve missing the lower system bounds a smooth disc in the lower side. -/
theorem boundsDiscIn_of_disjoint (hγ : ∀ i, Disjoint (s.low.curve i).range γ.range) :
    BoundsSmoothDiscIn s.lowSide ((fun p => s.collar.toFun (p, 0)) '' γ.range) := by
  have := s.connectedSpace
  have h := s.isSideCollar
  obtain ⟨D, hD, hDs, hDt⟩ := s.low.exists_disc_of_disjoint
    (f := fun p => s.collar.toFun (p, 0)) (s := closure s.lowSide)
    (h.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    (fun p => frontier_subset_closure (h.frontier_eq.symm ▸ ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩))
    (fun i => h.exists_coreDisc s.surface.orientation _ (s.boundsDiscIn_low i)) hγ
  exact h.boundsSmoothDiscIn_of_singularDisc s.surface.orientation γ hD hDs hDt

/-- A curve missing the lower system bounds a disc below the collar. -/
theorem boundsDiscBelow_of_disjoint (hγ : ∀ i, Disjoint (s.low.curve i).range γ.range) :
    s.collar.BoundsDiscBelow γ :=
  s.boundsDiscBelow_of_boundsDiscIn (s.boundsDiscIn_of_disjoint hγ)

end Canon.LayeredSetting

end
