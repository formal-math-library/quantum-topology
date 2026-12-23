import Canon.Other.Proofs.Lemmas.Manifold.EmbeddedRetraction
import Canon.Other.Proofs.Lemmas.Manifold.ImmersionCompactSet
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.IsMesh
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Mesh

/-!
# Existence of meshes around compact sets of three-manifolds

The map of a smooth complex covering a compact set of a smooth 3-manifold extends to a map into the
manifold that is smooth near the space of the complex: its coordinates in an immersion that is
injective on the image extend smoothly and are retracted onto the manifold.

## Main results

* `Canon.exists_isMesh`
-/

noncomputable section

open Set Filter Function Geometry
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] in
/-- A smooth complex whose map is smooth near the space is a mesh. -/
theorem IsSmoothComplex.isMesh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {φ : E → M} (hh : IsSmoothComplex K φ)
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) (hφ : ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ φ U) :
    IsMesh K φ := by
  refine ⟨hh.finite, hh.injOn, ⟨U, hU, hKU, hφ⟩, fun s hs x hx w hw h0 => ?_⟩
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) (φ x)
  have hxc : φ x ∈ c.source := mem_chart_source _ _
  obtain ⟨C, hC, r, hr, hlip⟩ := hh.exists_antilipschitz_chart (φ := c) contMDiffOn_chart
    contMDiffOn_chart_symm hs hx hxc
  have hxU : x ∈ U := hKU (K.convexHull_subset_space hs hx)
  have hV : IsOpen (U ∩ φ ⁻¹' c.source) :=
    hφ.continuousOn.isOpen_inter_preimage hU c.open_source
  have hG : ContDiffOn ℝ ∞ (c ∘ φ) (U ∩ φ ⁻¹' c.source) := contMDiffOn_iff_contDiffOn.1
    (contMDiffOn_chart.comp (hφ.mono inter_subset_left) fun y hy => hy.2)
  refine eq_zero_of_antilipschitz
    ((hG.contDiffAt (hV.mem_nhds ⟨hxU, hxc⟩)).hasStrictFDerivAt (by simp)) hx hC ?_ hw ?_
  · filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds x hr) (Metric.ball_mem_nhds x hr)]
      with p hp h1 h2 using hlip p.1 ⟨h1, hp.1⟩ p.2 ⟨h2, hp.2⟩
  · rw [← mfderiv_eq_fderiv, mfderiv_comp x ((mdifferentiable_chart _).mdifferentiableAt hxc)
      ((hφ.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))]
    exact (congrArg (mfderiv (𝓡 3) (𝓡 3) c (φ x)) h0).trans (map_zero _)

/-- A compact set of a smooth 3-manifold lies in the interior of the image of a mesh. -/
theorem exists_isMesh [SigmaCompactSpace M] [Nonempty M] {C : Set M} (hC : IsCompact C) :
    ∃ (n : ℕ) (K : SimplicialComplex ℝ (Fin n → ℝ)) (φ : (Fin n → ℝ) → M),
      IsMesh K φ ∧ C ⊆ interior (φ '' K.space) := by
  obtain ⟨k₀, K₀, h₀, hh₀, hC₀⟩ := exists_isSmoothComplex_covering hC
  obtain ⟨k, K, h, hh, himg, hunit⟩ := hh₀.exists_isSmoothComplex_unitVertex
  obtain ⟨m, ι, hι, hinj, hd⟩ := exists_immersion_injOn (I := 𝓡 3) hh.isCompact_image
  choose F hF hFeq using fun i : Fin m => hh.exists_contDiff_eqOn_space hunit (f := fun y => ι y i)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp hι)
  let G : (Fin k → ℝ) → EuclideanSpace ℝ (Fin m) := fun x => WithLp.toLp 2 fun i => F i x
  have hG : ContDiff ℝ ∞ G := (contDiff_euclidean).2 hF
  have hGι : EqOn G (ι ∘ h) K.space := fun x hx => PiLp.ext fun i => (hFeq i hx).symm
  obtain ⟨r, V, hV, hιV, hr, hrι⟩ :=
    exists_retraction_of_injective_immersion hh.isCompact_image hι hinj hd
  have hfac : EqOn (r ∘ G) h K.space := fun x hx => by
    simp only [comp_apply, hGι hx, hrι (h x) (mem_image_of_mem h hx)]
  have hsc : IsSmoothComplex K (r ∘ G) := by
    refine ⟨hh.finite, hh.injOn.congr hfac.symm, fun s hs => ?_⟩
    obtain ⟨g, O, hO, hsO, hg, heq, hgd⟩ := hh.smooth s hs
    exact ⟨g, O, hO, hsO, hg,
      fun x hx => (hfac (K.convexHull_subset_space hs hx)).trans (heq hx), hgd⟩
  exact ⟨k, K, r ∘ G, hsc.isMesh (hV.preimage hG.continuous)
    (fun x hx => show G x ∈ V from hιV ⟨h x, mem_image_of_mem h hx, (hGι hx).symm⟩)
    (hr.comp hG.contMDiff.contMDiffOn fun x hx => hx),
    by rwa [image_congr hfac, himg]⟩

end Canon
