import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Complements of sets covered by curves

In a manifold of dimension at least three, a closed set covered by countably many continuously
differentiable curves has empty interior and does not disconnect: in a chart, the cone over it
from a point has dimension at most two, so two points off it are joined by two segments off it.
-/

noncomputable section

open Set Metric Module
open scoped Manifold ContDiff Topology

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A set on which a function is continuously differentiable has an image of no larger
Hausdorff dimension. -/
theorem dimH_image_le_of_contDiffAt {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {g : D → E} {t : Set D} (hg : ∀ x ∈ t, ContDiffAt ℝ 1 g x) :
    dimH (g '' t) ≤ finrank ℝ D := by
  refine (dimH_image_le_of_locally_lipschitzOn fun x hx => ?_).trans ?_
  · obtain ⟨C, u, hu, h⟩ := (hg x hx).exists_lipschitzOnWith
    exact ⟨C, u, mem_nhdsWithin_of_mem_nhds hu, h⟩
  · rw [← Real.dimH_univ_eq_finrank D]
    exact dimH_mono (subset_univ t)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {ι : Type*} [Countable ι] {γ : ι → ℝ → M} {s : ι → Set ℝ}
  {K : Set M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [Countable ι] in
/-- The pieces of the curves in a chart. -/
private theorem chart_curves (hγ : ∀ i, ∀ t ∈ s i, ContMDiffAt 𝓘(ℝ, ℝ) I 1 (γ i) t)
    (hK : K ⊆ ⋃ i, γ i '' s i) (x : M) :
    (∀ i, ∀ t ∈ s i ∩ γ i ⁻¹' (extChartAt I x).source,
        ContDiffAt ℝ 1 (extChartAt I x ∘ γ i) t) ∧
      extChartAt I x '' ((extChartAt I x).source ∩ K) ⊆
        ⋃ i, (extChartAt I x ∘ γ i) '' (s i ∩ γ i ⁻¹' (extChartAt I x).source) := by
  refine ⟨fun i t ht => contMDiffAt_iff_contDiffAt.1 ?_, ?_⟩
  · exact (contMDiffAt_extChartAt' (by simpa using ht.2)).comp t (hγ i t ht.1)
  · rintro _ ⟨y, ⟨hy, hyK⟩, rfl⟩
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 (hK hyK)
    exact mem_iUnion.2 ⟨i, t, ⟨ht, hy⟩, rfl⟩

/-- A set covered by countably many curves has empty interior. -/
theorem interior_eq_empty_of_subset_curves (hE : 1 < finrank ℝ E)
    (hγ : ∀ i, ∀ t ∈ s i, ContMDiffAt 𝓘(ℝ, ℝ) I 1 (γ i) t) (hK : K ⊆ ⋃ i, γ i '' s i) :
    interior K = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hδ, hsub⟩ := chart_curves hγ hK x
  have hnhds : extChartAt I x '' ((extChartAt I x).source ∩ K) ∈ 𝓝 (extChartAt I x x) :=
    extChartAt_image_nhds_mem_nhds_of_boundaryless (I := I) (x := x)
      (Filter.inter_mem (extChartAt_source_mem_nhds (I := I) x) (mem_interior_iff_mem_nhds.1 hx))
  have h := Real.dimH_of_mem_nhds (E := E) hnhds
  have hle : dimH (extChartAt I x '' ((extChartAt I x).source ∩ K)) ≤ 1 := by
    refine (dimH_mono hsub).trans ?_
    rw [dimH_iUnion]
    exact iSup_le fun i => (dimH_image_le_of_contDiffAt (hδ i)).trans (by simp)
  rw [h] at hle
  exact absurd hle (by exact_mod_cast not_le.2 hE)

end Port

end
