import Canon.Other.Proofs.Lemmas.Manifold.Aspherical.ExteriorCover
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.EdgeCircleMap
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageCut

/-!
# Knot exteriors have hierarchies

Every stage can be cut along a surface, so once chains of stages are finite the universal covers
of all knot exteriors are exhausted by balls, and knot complements are aspherical.

## Main results

* `Canon.Chartwise.IsStage.hasSurfaceCut`
* `Canon.knot_complement_aspherical_of_finite_chains`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

open Chartwise

/-- Every stage has a map to the circle without lift on the edge. -/
theorem Chartwise.IsStage.exists_circleMap {O : Set (EuclideanSpace ℝ (Fin 3))}
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hs : IsStage O h) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → Circle, ContinuousOn g {x | 0 ≤ h x} ∧
      ¬ ∃ θ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContinuousOn θ {x | h x = 0} ∧ ∀ x, h x = 0 → Circle.exp (θ x) = g x := by
  exact hs.isCompactSide.exists_circleMap_no_lift_edge (standardOrientation 3) hs.isConnected
    hs.nonempty_edge hs.not_sphere

/-- Every stage has a surface cut. -/
theorem Chartwise.IsStage.hasSurfaceCut {O : Set (EuclideanSpace ℝ (Fin 3))}
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hs : IsStage O h) : HasSurfaceCut h :=
  let ⟨_, hg, hno⟩ := hs.exists_circleMap
  hs.hasSurfaceCut_of_circleMap hg hno

/-- If chains of stages in open sets in which spheres bound balls are finite, then knot
complements are aspherical and universally covered by space. -/
theorem knot_complement_aspherical_of_finite_chains {K : Set SphereThree} (hK : IsSmoothKnot K)
    (hchain : ∀ O : Set (EuclideanSpace ℝ (Fin 3)), IsOpen O → SpheresBoundBalls O →
      ∀ s g, ¬ ∀ n, IsStageChain O s g n) :
    (∀ x : ↥Kᶜ, IsEilenbergMacLaneSpaceOne (FundamentalGroup ↥Kᶜ x) ↥Kᶜ) ∧
      ∃ p : EuclideanSpace ℝ (Fin 3) → ↥Kᶜ, IsUniversalCover p := by
  obtain ⟨f, O, hf, hfK, hO, hOb, hext⟩ := hK.exists_compactSide_exterior
  refine knot_complement_aspherical_of_exterior_covers hf hfK fun r hr V _ g hg => ?_
  obtain ⟨h, hh, hc, -, hsub, hb, ⟨ρ, hρ⟩, ⟨Φ⟩⟩ := hext r hr
  have hball := hasBallCovers_of_cut_of_chains (fun _ hk => hk.hasSurfaceCut) (hchain O hO hOb)
    hh hb hsub (.of_retraction ρ hρ) fun hu => noncompact_univ _ (hu ▸ hh.isCompact)
  obtain ⟨x, hx⟩ := hc.nonempty
  exact hball x hx V _ (isUniversalCover_homeomorph_comp hg (Φ.symm.trans (Homeomorph.setCongr
    ((hc.isPreconnected.subset_connectedComponentIn hx subset_rfl).antisymm
      (connectedComponentIn_subset _ _)))))

end Canon

end
