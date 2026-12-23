/-
Countably many curves do not disconnect a manifold of dimension at least three.
-/
import Canon.Lemmas.Skein.TwoCores.Generic
import Canon.Lemmas.Topology.Grid.SideFunction
import Mathlib.Analysis.Convex.PathConnected

/-!
# Complements of curves

In a vector space of dimension at least three the points from which a given point is seen past
countably many curves are dense, so two points of a convex open set outside the curves are joined
by two segments.  On a manifold this holds in charts, so countably many curves do not disconnect
an open set of interior points.

## Main results

* `Convex.isPreconnected_sdiff_of_curves`: the statement in a convex open set.
* `Manifold.isPreconnected_sdiff_of_curves`: the statement on a manifold.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Countable ι] {c : ι → ℝ → E} {D : ι → Set ℝ}

omit [FiniteDimensional ℝ E] [Countable ι] in
/-- Outside the cone over the curves from a point outside `G` the segment to that point misses
`G`. -/
theorem segment_subset_sdiff_of_notMem_cone {B G : Set E} (hB : Convex ℝ B)
    (hG : G ∩ B ⊆ ⋃ i, c i '' D i) {p r : E} (hp : p ∈ B \ G) (hr : r ∈ B)
    (h : r ∉ ⋃ i, (fun q : ℝ × ℝ => p + q.1 • (c i q.2 - p)) '' (univ ×ˢ D i)) :
    segment ℝ p r ⊆ B \ G := by
  intro x hx
  refine ⟨hB.segment_subset hp.1 hr hx, fun hxG => ?_⟩
  obtain ⟨i, s, hs, hsx⟩ := mem_iUnion.1 (hG ⟨hxG, hB.segment_subset hp.1 hr hx⟩)
  rw [segment_eq_image'] at hx
  obtain ⟨a, -, rfl⟩ := hx
  rcases eq_or_ne a 0 with rfl | ha
  · exact hp.2 (by simpa using hxG)
  · refine h (mem_iUnion.2 ⟨i, (a⁻¹, s), ⟨mem_univ _, hs⟩, ?_⟩)
    simp only [hsx, add_sub_cancel_left, inv_smul_smul₀ ha, add_sub_cancel]

/-- **Curves do not disconnect a convex open set** in dimension at least three. -/
theorem Convex.isPreconnected_sdiff_of_curves {B : Set E} (hB : Convex ℝ B) (hBo : IsOpen B)
    (hE : 2 < finrank ℝ E) {G : Set E} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContDiffOn ℝ 1 (c i) (D i)) (hG : G ∩ B ⊆ ⋃ i, c i '' D i) :
    IsPreconnected (B \ G) := by
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  have hd : Dense ((⋃ i, (fun u : ℝ × ℝ => p + u.1 • (c i u.2 - p)) '' (univ ×ˢ D i)) ∪
      ⋃ i, (fun u : ℝ × ℝ => q + u.1 • (c i u.2 - q)) '' (univ ×ˢ D i))ᶜ := by
    rw [← iUnion_union_distrib]
    have := Skein.dense_compl_iUnion_image_of_contDiffOn (P := ℝ × ℝ) (F := E)
      (ι := ι ⊕ ι) (f := Sum.elim (fun i u => p + u.1 • (c i u.2 - p))
        fun i u => q + u.1 • (c i u.2 - q))
      (D := Sum.elim (fun i => univ ×ˢ D i) fun i => univ ×ˢ D i)
      (by rintro (i | i) <;> exact isOpen_univ.prod (hD i))
      (by
        rintro (i | i) <;> exact contDiffOn_const.add (contDiff_fst.contDiffOn.smul
          (((hc i).comp contDiff_snd.contDiffOn fun u hu => hu.2).sub contDiffOn_const)))
      (by simpa [finrank_prod] using hE)
    simpa [iUnion_sum, iUnion_union_distrib] using this
  obtain ⟨r, hr, hrn⟩ := hd.inter_open_nonempty B hBo ⟨p, hp.1⟩
  simp only [mem_compl_iff, mem_union, not_or] at hrn
  exact ⟨segment ℝ p r ∪ segment ℝ q r, union_subset
      (segment_subset_sdiff_of_notMem_cone hB hG hp hr hrn.1)
      (segment_subset_sdiff_of_notMem_cone hB hG hq hr hrn.2),
    Or.inl (left_mem_segment ℝ p r), Or.inr (left_mem_segment ℝ q r),
    ((convex_segment p r).isPreconnected).union r (right_mem_segment ℝ p r)
      (right_mem_segment ℝ q r) (convex_segment q r).isPreconnected⟩

end VectorSpace

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Curves do not disconnect.**  In dimension at least three an open preconnected set of
interior points stays preconnected without a set that is covered there by countably many
continuously differentiable curves. -/
theorem isPreconnected_sdiff_of_curves (hE : 2 < finrank ℝ E) {V G : Set M} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hVi : ∀ x ∈ V, I.IsInteriorPoint x) {ι : Type*} [Countable ι]
    {c : ι → ℝ → M} {D : ι → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (c i) (D i)) (hG : G ∩ V ⊆ ⋃ i, c i '' D i) :
    IsPreconnected (V \ G) := by
  refine hVc.sdiff_of_forall_exists_nhds fun z hz U hU => ?_
  have h1 : (extChartAt I z).target ∈ 𝓝 (extChartAt I z z) := by
    have h := extChartAt_target_mem_nhdsWithin (I := I) z
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint (hVi z hz.1))] at h
  have h2 : (extChartAt I z).symm ⁻¹' (U ∩ V) ∈ 𝓝 (extChartAt I z z) :=
    extChartAt_preimage_mem_nhds (inter_mem hU (hV.mem_nhds hz.1))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 h2)
  set B := Metric.ball (extChartAt I z z) r
  set W := (extChartAt I z).symm '' B with hW
  have hWo : IsOpen W := by
    rw [hW, (extChartAt I z).symm_image_eq_source_inter_preimage fun y hy => (hball hy).1]
    exact (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      Metric.isOpen_ball
  have hDo : ∀ i, IsOpen (D i ∩ c i ⁻¹' W) := fun i =>
    (hc i).continuousOn.isOpen_inter_preimage (hD i) hWo
  have hWs : W ⊆ (extChartAt I z).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (extChartAt I z).map_target (hball hy).1
  have hcs : ∀ i, ContDiffOn ℝ 1 (extChartAt I z ∘ c i) (D i ∩ c i ⁻¹' W) := fun i =>
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp ((hc i).mono inter_subset_left)
      fun s hs => by simpa only [extChartAt_source, mem_preimage] using hWs hs.2)
  have hGB : (extChartAt I z).symm ⁻¹' G ∩ B ⊆
      ⋃ i, (extChartAt I z ∘ c i) '' (D i ∩ c i ⁻¹' W) := by
    intro y hy
    obtain ⟨i, s, hs, hsy⟩ := mem_iUnion.1 (hG ⟨hy.1, (hball hy.2).2.2⟩)
    exact mem_iUnion.2 ⟨i, s, ⟨hs, mem_preimage.2 (hsy ▸ mem_image_of_mem _ hy.2)⟩,
      (congrArg (extChartAt I z) hsy).trans ((extChartAt I z).right_inv (hball hy.2).1)⟩
  have hWV : W ∩ V = W := inter_eq_left.2 fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hball hy).2.2
  have himg : W \ G = (extChartAt I z).symm '' (B \ (extChartAt I z).symm ⁻¹' G) := by
    rw [image_sdiff_preimage]
  refine ⟨W, hWo.mem_nhds ⟨_, Metric.mem_ball_self hr, extChartAt_to_inv z⟩,
    fun x ⟨y, hy, h⟩ => h ▸ (hball hy).2.1, ?_, ?_⟩ <;> rw [hWV, himg]
  · exact ((convex_ball _ r).isPreconnected_sdiff_of_curves Metric.isOpen_ball hE hDo hcs
      hGB).image _ ((continuousOn_extChartAt_symm z).mono fun y hy => (hball hy.1).1)
  · obtain ⟨y, hy, hyn⟩ := (Skein.dense_compl_iUnion_image_of_contDiffOn hDo hcs
      (by simpa using lt_trans Nat.one_lt_two hE)).inter_open_nonempty B Metric.isOpen_ball
      ⟨_, Metric.mem_ball_self hr⟩
    exact ⟨_, mem_image_of_mem _ ⟨hy, fun hG' => hyn (hGB ⟨hG', hy⟩)⟩⟩

end Manifold
