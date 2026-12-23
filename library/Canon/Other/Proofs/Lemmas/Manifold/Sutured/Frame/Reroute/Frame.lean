import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Regions

/-!
# The frame after a rerouting

The smoothed map with the old cores is a frame.

## Main definitions

* `Canon.Sutured.Frame.Smoothed.frame`

## Main results

* `Canon.Sutured.Frame.Smoothed.mem_regionSet_iff`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N}

/-- The rerouted frame. -/
def Smoothed.frame (σ : F.Smoothed b s D B G X) (h : F.IsReroute b s D B G X) : Frame O P :=
  { F with
    disc := σ.disc
    contMDiff := σ.contMDiff
    norm_eq_one := σ.norm_eq_one
    regular := fun _ hx => σ.regular hx
    transverse_edge := fun _ hx h0 => σ.transverse_edge hx h0
    transverse_sutures := fun _ hx h0 hs => σ.transverse_sutures hx h0 hs
    transverse_core := fun i _ hx hi => σ.transverse_core i hx hi
    transverse_mouth := fun i _ hx h0 hi => σ.transverse_mouth i hx h0 hi
    isDisc := fun _ hx => σ.isDisc h hx
    simplyConnected := fun x h0 hk h1 => by
      have e : σ.shift '' {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ σ.disc y ≠ 1} =
          F.openedSet D B G := by
        ext z
        rw [σ.shift.image_eq_preimage_symm, mem_preimage, mem_ofPred_eq, σ.mem_region_iff h,
          σ.shift.apply_symm_apply]
      have hsc := h.isSimplyConnected_component_opened ((σ.mem_region_iff h).1 ⟨h0, hk, h1⟩)
      rw [← e, ← σ.shift.image_connectedComponentIn (show x ∈ {y | 0 < P.height y ∧
        (∀ i, F.core i y < 0) ∧ σ.disc y ≠ 1} from ⟨h0, hk, h1⟩)] at hsc
      have := hsc.simplyConnectedSpace
      exact (σ.shift.image _).toHomotopyEquiv.simplyConnectedSpace
    isPreconnected_collar := fun i => by
      rw [σ.collar_eq h i]
      exact F.isPreconnected_collar i
    isPreconnected_bottom := fun _ hx => σ.isPreconnected_bottom h hx
    two_le_crossings := fun _ hx hd => σ.two_le_crossings h hx hd }

/-- The shift carries the new region set to the opened set. -/
theorem Smoothed.mem_regionSet_iff (σ : F.Smoothed b s D B G X) (h : F.IsReroute b s D B G X)
    {y : N} : y ∈ (σ.frame h).regionSet ↔ σ.shift y ∈ F.openedSet D B G :=
  σ.mem_region_iff h

end Canon.Sutured.Frame

end
