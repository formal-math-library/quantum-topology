import Canon.Other.Proofs.Lemmas.Topology.Flow.Connected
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

namespace Canon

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

/-- A convex open set stays preconnected without a set covered by countably many curves, in
dimension at least three. -/
theorem Convex.isPreconnected_diff_curves {ι : Type*} [Countable ι] (hE : 2 < finrank ℝ E)
    {B K : Set E} (hB : Convex ℝ B) (hBo : IsOpen B) {δ : ι → ℝ → E} {s : ι → Set ℝ}
    (hδ : ∀ i, ∀ t ∈ s i, ContDiffAt ℝ 1 (δ i) t) (hK : K ∩ B ⊆ ⋃ i, δ i '' s i) :
    IsPreconnected (B \ K) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  let cone : E → Set E := fun p =>
    ⋃ i, (fun z : ℝ × ℝ => p + z.2 • (δ i z.1 - p)) '' (s i ×ˢ univ)
  have hcone : ∀ p, dimH (cone p) ≤ 2 := fun p => by
    rw [dimH_iUnion]
    refine iSup_le fun i => (dimH_image_le_of_contDiffAt fun z hz => ?_).trans (by simp)
    exact contDiffAt_const.add
      (contDiffAt_snd.smul (((hδ i z.1 hz.1).comp z contDiffAt_fst).sub contDiffAt_const))
  have hd : Dense (cone a ∪ cone b)ᶜ := dense_compl_of_dimH_lt_finrank <| by
    rw [dimH_union]
    exact (max_le (hcone a) (hcone b)).trans_lt (by exact_mod_cast hE)
  obtain ⟨c, hcB, hc⟩ := hd.inter_open_nonempty B hBo ⟨a, ha.1⟩
  have seg : ∀ p ∈ B \ K, c ∉ cone p → segment ℝ p c ⊆ B \ K := by
    intro p hp hcp x hx
    refine ⟨hB.segment_subset hp.1 hcB hx, fun hxK => ?_⟩
    obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1 (hK ⟨hxK, hB.segment_subset hp.1 hcB hx⟩)
    rw [segment_eq_image'] at hx
    obtain ⟨u, -, rfl⟩ := hx
    rcases eq_or_ne u 0 with rfl | hu0
    · exact hp.2 (by simpa using hxK)
    · refine hcp (mem_iUnion.2 ⟨i, (t, u⁻¹), ⟨ht, trivial⟩, ?_⟩)
      simp only [hit, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hu0, one_smul,
        add_sub_cancel]
  simp only [mem_compl_iff, mem_union, not_or] at hc
  exact ⟨segment ℝ a c ∪ segment ℝ b c, union_subset (seg a ha hc.1) (seg b hb hc.2),
    Or.inl (left_mem_segment ℝ a c), Or.inr (left_mem_segment ℝ b c),
    IsPreconnected.union c (right_mem_segment ℝ a c) (right_mem_segment ℝ b c)
      (convex_segment a c).isPreconnected (convex_segment b c).isPreconnected⟩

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

/-- A closed set covered by countably many curves does not disconnect a manifold of dimension at
least three. -/
theorem isPreconnected_compl_of_subset_curves [PreconnectedSpace M] (hE : 2 < finrank ℝ E)
    (hγ : ∀ i, ∀ t ∈ s i, ContMDiffAt 𝓘(ℝ, ℝ) I 1 (γ i) t) (hKc : IsClosed K)
    (hK : K ⊆ ⋃ i, γ i '' s i) : IsPreconnected Kᶜ := by
  refine isPreconnected_compl_of_locally hKc
    (interior_eq_empty_of_subset_curves (by omega) hγ hK) fun x _ => ?_
  obtain ⟨hδ, hsub⟩ := chart_curves hγ hK x
  set φ := extChartAt I x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target (I := I) x))
  refine ⟨φ.symm '' ball (φ x) r, ?_, ?_⟩
  · rw [φ.symm_image_eq_source_inter_preimage hball]
    exact Filter.inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hr))
  have himage : φ.symm '' ball (φ x) r \ K = φ.symm '' (ball (φ x) r \ φ '' (φ.source ∩ K)) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      rintro ⟨y', ⟨hy's, hy'⟩, rfl⟩
      exact hy (by rwa [φ.left_inv hy's])
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun h => hz' ⟨φ.symm z, ⟨φ.map_target (hball hz), h⟩,
        φ.right_inv (hball hz)⟩⟩
  rw [himage]
  exact (Convex.isPreconnected_diff_curves hE (convex_ball _ r) isOpen_ball hδ
    (inter_subset_left.trans hsub)).image _
    ((continuousOn_extChartAt_symm x).mono (sdiff_subset.trans hball))

/-- A closed set covered by countably many curves leaves a path connected complement in a
connected manifold of dimension at least three. -/
theorem isPathConnected_compl_of_subset_curves [ConnectedSpace M] (hE : 2 < finrank ℝ E)
    (hγ : ∀ i, ∀ t ∈ s i, ContMDiffAt 𝓘(ℝ, ℝ) I 1 (γ i) t) (hKc : IsClosed K)
    (hK : K ⊆ ⋃ i, γ i '' s i) : IsPathConnected Kᶜ := by
  have : LocallyPathConnectedSpace E := inferInstance
  have := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace H M
  refine (hKc.isOpen_compl.isConnected_iff_isPathConnected).1
    ⟨?_, isPreconnected_compl_of_subset_curves hE hγ hKc hK⟩
  exact (interior_eq_empty_iff_dense_compl.1
    (interior_eq_empty_of_subset_curves (by omega) hγ hK)).nonempty

end Canon

end
