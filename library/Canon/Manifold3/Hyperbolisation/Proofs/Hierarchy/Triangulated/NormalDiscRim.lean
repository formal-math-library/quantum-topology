/-
The rim of a least copy of a disc.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.BandOfCircle
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.DiscLeast
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.DiscStage

/-!
# The rim of a least copy of a disc

A circle of the boundary that is null-homotopic in the level and not in the boundary gives a banded
disc crossing the frontier of the cusp part no more often. So a least copy of a least disc crosses
it no more often than any such circle: it is a stage without shortcuts.

## Main results

* `Manifold3.Hyperbolisation.IsCopy.exists_rimStage_disc`
-/

noncomputable section

open Set Function Topology Metric
open NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- **A least copy of a least disc is a stage without shortcuts.** -/
theorem IsCopy.exists_rimStage_disc (oN : Canon.ManifoldOrientation (𝓡 3) N) {k : N → ℝ}
    [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}]
    [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}]
    (hk : Canon.Chartwise.IsCompactSide k)
    (hbd : TopManifold.boundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0})
    {d : LevelDatum towerInvariant {x // 0 ≤ k x}} {S₀ : Set {x // 0 ≤ k x}} {S H : Set d.E}
    (h : IsCopy d S₀ S H) (hsub : S₀ ⊆ connectedComponent d.point)
    (hdisc : Nonempty (S₀ ≃ₜ closedBall (0 : ℂ) 1))
    (hess : ¬ Canon.BoundsDiscIn (TopManifold.boundary 3 {x // 0 ≤ k x})
      (S₀ ∩ TopManifold.boundary 3 {x // 0 ≤ k x}))
    (hmin : copyComplexity d S₀ = (cutWeight d.carrier d.cusp d.sides S : WithTop (ℕ ×ₗ ℕ)))
    (hleast : ∀ e : OpenPartialHomeomorph (ℂ × ℝ) N, Canon.Chartwise.IsMeridianChart k e →
      ¬ Canon.BoundsDiscIn {x | k x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1) →
      copyComplexity d S₀ ≤
        copyComplexity d (Subtype.val ⁻¹' ((fun z : ℂ => e (z, (0 : ℝ))) '' closedBall 0 1))) :
    ∃ T : Canon.TwoSidedCut d.carrier, T.surface = Subtype.val ⁻¹' S ∧
      IsRimStage T (TopManifold.boundary 3 d.carrier) (Subtype.val ⁻¹' d.cusp)
        (Subtype.val ⁻¹' (d.cusp ∩ outerBoundary d.carrier d.cusp))
        (Subtype.val ⁻¹' d.sides) := by
  have hs := d.property.1
  obtain ⟨ψ⟩ := h.nonempty_disc hsub hdisc
  have hrim : ¬ Canon.BoundsDiscIn (setBoundary d.carrier) (S ∩ setBoundary d.carrier) :=
    fun hr => h.not_boundsDiscIn hsub hess (boundsDiscIn_boundary_iff.2 hr)
  refine hs.exists_discStage d.level h.band h.transverse_frontier ⟨ψ⟩ hrim
    fun k' D hk' hn hD hDA hDk hfin => ?_
  obtain ⟨S', H', hb', ht', hQ', hL', hθ, hrim', hcard⟩ := exists_band_of_circle
    d.level.isCompactPolyhedron d.level.isManifold d.level.graph d.level.graph_subset
    d.level.isCompactPolyhedron_frontier d.level.frontier_subset d.level.sides
    (hs.sides_subset_frontier d.level.sides_subset)
    (hs.exists_frontier_circle d.level) k' hk' hn hD hDA hDk hfin
  exact (h.ncard_frontier_le oN hk hbd hsub hdisc hess hmin hleast hb' ht' hQ' hL' hθ hrim').trans hcard

end Manifold3.Hyperbolisation

end
