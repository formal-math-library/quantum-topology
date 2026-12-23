/-
Arc systems about every disc of a closed surface.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.ArcAlign
import Canon.Lemmas.Manifold3.SeifertIsotopy.PolygonLayout
import Canon.Lemmas.Manifold3.SeifertIsotopy.PolygonTypes

/-!
# Arc systems exist

## Main results

* `Manifold3.SeifertIsotopy.exists_arcSystem`: on a closed connected surface every disc has an arc
  system about it, with any finite set of marked points off it and the ends off any finite set.
-/

open Set Function Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- **Arc systems exist.** On a closed connected surface a chart, finitely many marked points off
its closed unit disc and finitely many points to avoid have an arc system. -/
theorem exists_arcSystem {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [ConnectedSpace B] [ChartedSpace ℂ B] {J : ℂ → B} (hJ : IsOpenEmbedding J) {C : Set B}
    (hC : C.Finite) (hd : Disjoint (J '' closedBall 0 1) C) {Q : Set B} (hQ : Q.Finite) :
    ∃ A : ArcSystem J C, Disjoint A.endSet Q := by
  have hB : ∀ x : B, Surface.IsPlanarAt x := fun x =>
    ⟨(chartAt ℂ x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph,
      mem_chart_source ℂ x⟩
  obtain ⟨n, F, ⟨P⟩⟩ := exists_polygonGluing B
  obtain ⟨G, R, C₀, hG, hR, hcard, hC₀, ⟨A⟩⟩ := P.exists_arcSystem hB hC.toFinset.card
  have h := A.exists_align hB hG hJ hR (C := hC.toFinset) hC₀ (by rwa [hC.coe_toFinset]) hcard hQ
  rwa [hC.coe_toFinset] at h

end Manifold3.SeifertIsotopy

end
