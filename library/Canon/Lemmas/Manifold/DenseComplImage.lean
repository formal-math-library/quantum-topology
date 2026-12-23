/-
Images of manifolds under continuously differentiable maps into spaces of larger dimension.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Smooth images in spaces of larger dimension

* `Manifold.dense_compl_image_of_contMDiffOn`: the image of an open subset of a second countable
  manifold, possibly with boundary, under a continuously differentiable map into a vector space of
  larger dimension has dense complement.
-/

open Set Module
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The image of an open subset of a manifold under a continuously differentiable map into a
vector space of larger dimension has dense complement. -/
theorem dense_compl_image_of_contMDiffOn {f : M → F} {s : Set M} (hs : IsOpen s)
    (hf : ContMDiffOn I 𝓘(ℝ, F) 1 f s) (hdim : finrank ℝ E < finrank ℝ F) :
    Dense (f '' s)ᶜ := by
  have hball : ∀ x ∈ s, ∃ r > (0 : ℝ), Metric.ball (extChartAt I x x) r ∩ range I ⊆
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s := by
    intro x hx
    refine Metric.mem_nhdsWithin_iff.1 (Filter.inter_mem (extChartAt_target_mem_nhdsWithin x) ?_)
    refine mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds ?_)
    rw [extChartAt_to_inv]
    exact hs.mem_nhds hx
  choose! r hr hsub using hball
  let K : M → Set E := fun x => Metric.ball (extChartAt I x x) (r x) ∩ range I
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => (extChartAt I x).source ∩
      extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) (r x)) (s := s) fun x hx =>
    mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ (hr x hx))))
  refine dense_compl_of_dimH_lt_finrank ?_
  have himg : f '' s ⊆ ⋃ x ∈ t, (f ∘ (extChartAt I x).symm) '' K x := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hys, hyb⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨x, hx, extChartAt I x y, ⟨hyb, extChartAt_target_subset_range x
      ((extChartAt I x).map_source hys)⟩, congrArg f ((extChartAt I x).left_inv hys)⟩
  refine ((dimH_mono himg).trans ?_).trans_lt (Nat.cast_lt.2 hdim)
  rw [dimH_bUnion htc]
  refine iSup₂_le fun x hx => ?_
  have hK : ContDiffOn ℝ 1 (f ∘ (extChartAt I x).symm) (K x) :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp ((contMDiffOn_extChartAt_symm x).mono
      fun z hz => (hsub x (hts hx) hz).1) fun z hz => (hsub x (hts hx) hz).2)
  exact ((hK.dimH_image_le ((convex_ball _ _).inter I.convex_range) subset_rfl).trans
    (dimH_mono (subset_univ _))).trans_eq (Real.dimH_univ_eq_finrank E)

end Manifold
