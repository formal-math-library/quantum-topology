/-
Smooth relative multicurves and smooth isotopy relative to the boundary, as relative multicurves
and ambient isotopies fixing the boundary.
-/
import Canon.Surface.RelMulticurve
import Canon.Lemmas.Surface.SmoothRelMulticurve
import Canon.Lemmas.Surface.SmoothCurveTopology

/-!
# Smooth relative multicurves are relative multicurves

The smooth notions of `Canon.Surface.SmoothRelMulticurve` compared with the topological ones of
`Canon.Surface.RelMulticurve`.

## Main results

* `Surface.SmoothIsotopicRelBoundary.ambientIsotopic`: a smooth isotopy relative to the boundary
  is an ambient isotopy that fixes the boundary.
* `Surface.IsSmoothRelMulticurve.isRelMulticurve`: a smooth relative multicurve none of whose
  closed curves bounds a disc is a relative multicurve with the same end points.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

open Skein Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Subsets that are smoothly isotopic relative to the boundary are ambient isotopic by an
isotopy that fixes every boundary point: the time-`t` maps of the smooth isotopy, for
`0 ≤ t ≤ 1`, are homeomorphisms of the surface that depend continuously on `t`. -/
theorem SmoothIsotopicRelBoundary.ambientIsotopic {C D : Set F}
    (h : SmoothIsotopicRelBoundary C D) :
    MarkedSurface.AmbientIsotopic ((𝓡∂ 2).boundary F) C D := by
  obtain ⟨Φ, h1, h0, hb, him⟩ := h
  refine ⟨fun t => timeMap Φ.toHomeomorph h1 (t : ℝ), ?_, ?_, fun t x hx => ?_, ?_⟩
  · exact continuous_snd.comp (Φ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  · refine Homeomorph.ext fun p => ?_
    show (Φ (((0 : unitInterval) : ℝ), p)).2 = p
    rw [Icc.coe_zero, h0]
  · show (Φ ((t : ℝ), x)).2 = x
    rw [hb (t : ℝ) x hx]
  · show (fun p => (Φ (((1 : unitInterval) : ℝ), p)).2) '' C = D
    rw [Icc.coe_one]
    exact him

/-- A smooth relative multicurve is a relative multicurve with the same end points, provided
that none of the smooth simple closed curves in it bounds a disc: its closed curves are simple
closed curves off the boundary, and its arcs are embedded arcs that meet the boundary exactly in
their two ends. -/
theorem IsSmoothRelMulticurve.isRelMulticurve {P C : Set F} (h : IsSmoothRelMulticurve P C)
    (hd : ∀ c ⊆ C, IsSmoothSimpleClosedCurve c → ¬ BoundsDisk c) :
    IsRelMulticurve (𝓡∂ 2) P C := by
  obtain ⟨n, m, c, γ, hc, hγ, hcdis, hγdis, hcγ, rfl, rfl⟩ := h
  have hrange : ∀ j, range (fun t : unitInterval => γ j t) = γ j '' Icc 0 1 := fun j => by
    rw [← Subtype.range_val (s := Icc (0 : ℝ) 1), ← range_comp]
    rfl
  refine ⟨n, m, c, fun j t => γ j t, fun i => ⟨(hc i).1.isSimpleClosedCurve, ?_, ?_⟩,
    fun j => ⟨?_, fun t => ?_⟩, hcdis, ?_, fun i j => ?_, ?_, rfl⟩
  · exact hd (c i) ((subset_iUnion c i).trans subset_union_left) (hc i).1
  · rw [disjoint_left]
    intro x hx hxb
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1
      ((hc i).1.isInteriorPoint hx) hxb
  · have hcont : Continuous fun t : unitInterval => γ j t :=
      continuousOn_iff_continuous_domRestrict.1 (hγ j).1.continuousOn
    exact (hcont.isClosedEmbedding fun t t' e =>
      Subtype.ext ((hγ j).2.2.1 t.2 t'.2 e)).isEmbedding
  · refine ((hγ j).2.2.2.1 (t : ℝ) t.2).trans ?_
    rw [Icc.coe_eq_zero, Icc.coe_eq_one]
  · intro j j' hjj
    show Disjoint (range fun t : unitInterval => γ j t) (range fun t : unitInterval => γ j' t)
    rw [hrange, hrange]
    exact hγdis hjj
  · rw [hrange]
    exact hcγ i j
  · simp only [hrange]

end Surface
