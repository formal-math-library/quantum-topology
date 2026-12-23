import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InteriorDiscStep
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SideDisc

/-!
# A labelled surface that is not π₁-injective can be simplified

The singular disc on one side of such a surface is turned by the loop theorem into a smooth
embedded disc with essential rim, along which the surface is compressed.

## Main results

* `Canon.IsLabelledSurface.exists_lt_of_not_isPi1Injective`: a smaller labelled surface.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A surface that is not π₁-injective has a compression chart along which it gets smaller: by
the loop theorem it has an essential compressing disc. -/
theorem IsSmoothTwoSidedSurface.exists_compressionChart_of_not_isPi1Injective [T2Space M]
    [CompactSpace M] {S : Set M} (hS : IsSmoothTwoSidedSurface S) (hinj : ¬ IsPi1Injective S) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M, IsCompressionChart S e ∧
      IsSmoothTwoSidedSurface (compressed S e) ∧
      surfaceMeasure (compressed S e) < surfaceMeasure S := by
  obtain ⟨N, _, _, _, _, ι, W, H, F, hι, he, hrange, hW, hH, hzero, hreg, hF, hFW, γ, hγ, hγn⟩ :=
    hS.exists_sideDisc_boundaryless hinj
  obtain ⟨O, G, φ, δ, hO, hOW, hG, hφ, hφi, hφr, hrim, hdG, hind, hδ, hδn⟩ :=
    exists_smooth_levelDisc hW hH hreg hF hFW γ hγ hγn
  refine hS.exists_compressionChart_of_interiorDisc hι he hrange hH hzero hO hOW hG hφ hφi hφr hrim hdG
    (fun y hy h0 => ?_) hind δ hδ hδn
  by_contra h
  push Not at h
  exact hreg y (hOW (hφr.le hy).1) h0 (ContinuousLinearMap.ext h)

/-- A labelled surface that is not π₁-injective has a smaller one, with the same trace on the
boundary. -/
theorem IsLabelledSurface.exists_lt_of_not_isPi1Injective [T2Space M] [CompactSpace M] {S : Set M}
    {x₀ : M} {V E : Type*} {actV : FundamentalGroup M x₀ → V → V}
    {actE : FundamentalGroup M x₀ → E → E} (hL : IsLabelledSurface actV actE S)
    (hinj : ¬ IsPi1Injective S) :
    ∃ S', IsLabelledSurface actV actE S' ∧
      S' ∩ manifoldBoundary 3 M = S ∩ manifoldBoundary 3 M ∧
      surfaceMeasure S' < surfaceMeasure S := by
  obtain ⟨e, he, hS', hlt⟩ := hL.smooth.exists_compressionChart_of_not_isPi1Injective hinj
  obtain ⟨Lc⟩ := hL.complement
  obtain ⟨Ls⟩ := hL.surface
  exact ⟨compressed S e, ⟨hS', he.nonempty_labelling_compl Lc, he.nonempty_labelling Ls⟩,
    he.compressed_inter_boundary, hlt⟩

end Canon

end
