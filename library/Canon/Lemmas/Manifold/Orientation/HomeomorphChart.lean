/-
Orientation-preserving homeomorphisms, read in chart coordinates.
-/
import Canon.Manifold.OrientedHomeomorphic

/-!
# `Manifold.Orientation.HomeomorphPreserves` in chart coordinates

The deformation in the definition of `Manifold.Orientation.HomeomorphPreserves` lives on a
neighbourhood of the point in the manifold.  Composed with the inverse of the preferred chart it
becomes a deformation on a neighbourhood of the image of the point in the model vector space, and
conversely.  The second form is the one in which the condition is checked and used.

## Main statements

* `Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart`: the two forms agree.
-/

open scoped Manifold Topology
open Module Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A homeomorphism `h` preserves orientation exactly when, at every interior point `x`, the map
`h` read in the preferred charts at `x` and at `h x` is deformed, on a neighbourhood `U` of the
image `p` of `x` in the model vector space, to an affine isomorphism whose linear part carries the
one orientation to the other, through maps which send only `p` to the image of `h x`. -/
theorem Orientation.homeomorphPreserves_iff_forall_exists_chart {o : Orientation I M}
    {o' : Orientation I' M'} {h : M ≃ₜ M'} :
    o.HomeomorphPreserves o' h ↔ ∀ x : M, I.IsInteriorPoint x →
      ∃ (A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' (h x)) (U : Set E) (G : E × ℝ → E'),
        _root_.Orientation.reindex ℝ (TangentSpace I' (h x)) (finCongr A.finrank_eq)
            (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x)) = o'.toFun (h x) ∧
          U ∈ 𝓝 (extChartAt I x x) ∧ ContinuousOn G (U ×ˢ Icc (0 : ℝ) 1) ∧
          ∀ v ∈ U,
            G (v, 0) = extChartAt I' (h x) (h ((extChartAt I x).symm v)) ∧
            G (v, 1) - extChartAt I' (h x) (h x) = A (v - extChartAt I x x) ∧
            ∀ t ∈ Icc (0 : ℝ) 1, G (v, t) = extChartAt I' (h x) (h x) ↔ v = extChartAt I x x := by
  constructor
  · intro hh x hx
    obtain ⟨A, U, G, hA, hU, -, -, hG, hv⟩ := hh x hx
    have htarget : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
      mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)
    refine ⟨A, (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U,
      fun z => G ((extChartAt I x).symm z.1, z.2), hA,
      Filter.inter_mem htarget (extChartAt_preimage_mem_nhds hU), ?_, ?_⟩
    · have h1 : ContinuousOn (fun z : E × ℝ => ((extChartAt I x).symm z.1, z.2))
          (((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) ×ˢ Icc (0 : ℝ) 1) :=
        ((continuousOn_extChartAt_symm x).comp continuousOn_fst (fun z hz => hz.1.1)).prodMk
          continuousOn_snd
      exact hG.comp h1 (fun z hz => ⟨hz.1.2, hz.2⟩)
    · intro v hv'
      obtain ⟨h0, h1, h2⟩ := hv _ hv'.2
      refine ⟨h0, ?_, fun t ht => ?_⟩
      · rw [(extChartAt I x).right_inv hv'.1] at h1
        exact h1
      · refine (h2 t ht).trans ⟨fun hy => ?_, fun hp => ?_⟩
        · rw [← (extChartAt I x).right_inv hv'.1, hy]
        · rw [hp]
          exact (extChartAt I x).left_inv (mem_extChartAt_source x)
  · intro hc x hx
    obtain ⟨A, U, G, hA, hU, hG, hv⟩ := hc x hx
    refine ⟨A, ((extChartAt I x).source ∩ extChartAt I x ⁻¹' U) ∩
        h ⁻¹' (extChartAt I' (h x)).source,
      fun z => G (extChartAt I x z.1, z.2), hA, ?_, fun y hy => hy.1.1, fun y hy => hy.2, ?_, ?_⟩
    · exact Filter.inter_mem
        (Filter.inter_mem (extChartAt_source_mem_nhds x)
          ((continuousAt_extChartAt x).preimage_mem_nhds hU))
        (h.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (h x)))
    · have h1 : ContinuousOn (fun z : M × ℝ => (extChartAt I x z.1, z.2))
          ((((extChartAt I x).source ∩ extChartAt I x ⁻¹' U) ∩
            h ⁻¹' (extChartAt I' (h x)).source) ×ˢ Icc (0 : ℝ) 1) :=
        ((continuousOn_extChartAt x).comp continuousOn_fst (fun z hz => hz.1.1.1)).prodMk
          continuousOn_snd
      exact hG.comp h1 (fun z hz => ⟨hz.1.1.2, hz.2⟩)
    · intro y hy
      obtain ⟨h0, h1, h2⟩ := hv _ hy.1.2
      refine ⟨?_, h1, fun t ht => ?_⟩
      · rw [(extChartAt I x).left_inv hy.1.1] at h0
        exact h0
      · exact (h2 t ht).trans
          ⟨fun hp => (extChartAt I x).injOn hy.1.1 (mem_extChartAt_source x) hp,
            fun hyx => by rw [hyx]⟩

end Manifold
