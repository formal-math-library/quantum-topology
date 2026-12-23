import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth retractions built chart by chart

A closed subset that charts flatten to linear subspaces is a retract of a neighbourhood by a
smooth map. The retraction is made chart by chart: in a new chart the old retraction is mixed,
affinely in the coordinates, with the linear projection. Any condition on the pairs of a point and
its image that is convex in the coordinates of the image is kept.

## Main results

* `exists_smooth_retraction`: the retraction.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A chart in which a closed set is the fixed set of a linear projection of the half-space, and
in which the condition `R z` on images is a convex one that the projection meets. -/
structure ProjectionChart (T : Set M) (R : M → M → Prop) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph M (EuclideanHalfSpace 3)
  /-- The projection. -/
  proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)
  mem_maximalAtlas : chart ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M
  proj_proj : ∀ q, proj (proj q) = proj q
  proj_mem : ∀ q ∈ upperHalf, proj q ∈ upperHalf
  mem_iff : ∀ z ∈ chart.source, z ∈ T ↔ proj (chart z).val = (chart z).val
  convex_cond : ∀ z ∈ chart.source, ∃ C : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ C ∧
    proj (chart z).val ∈ C ∧ ∀ w ∈ chart.source, R z w ↔ (chart w).val ∈ C

/-- A retraction of an open set onto `T` that keeps `R`. -/
structure IsRetractionOn (T : Set M) (R : M → M → Prop) (r : M → M) (N : Set M) : Prop where
  isOpen : IsOpen N
  smooth : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ r N
  mem : ∀ z ∈ N, r z ∈ T
  eq_self : ∀ z ∈ N ∩ T, r z = z
  cond : ∀ z ∈ N, R z (r z)

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of the half-space, read back in the manifold. -/
theorem chart_symm_model_symm {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    {b : EuclideanSpace ℝ (Fin 3)} (hb : b ∈ upperHalf)
    (ht : (𝓡∂ 3).symm b ∈ e.target) : (e (e.symm ((𝓡∂ 3).symm b))).val = b := by
  rw [e.right_inv ht]
  exact (𝓡∂ 3).right_inv (by rwa [range_modelWithCornersEuclideanHalfSpace])

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The inverse of a chart of the maximal atlas, read on the half-space, is smooth. -/
theorem contMDiffOn_chart_symm_model {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ (e.symm ∘ (𝓡∂ 3).symm)
      ((𝓡∂ 3).symm ⁻¹' e.target ∩ upperHalf) := by
  refine (contMDiffOn_symm_of_mem_maximalAtlas he).comp
    ((𝓡∂ 3).contMDiffOn_symm.mono fun q hq => ?_) fun q hq => hq.1
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact hq.2

/-- One step of the construction: the retraction is extended over a compact part of a chart. -/
theorem IsRetractionOn.extend [T2Space M] [SigmaCompactSpace M] {T : Set M} {R : M → M → Prop}
    {r : M → M} {N : Set M} (h : IsRetractionOn T R r N) (c : ProjectionChart T R) {K K' : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N) (hK'T : K' ⊆ T)
    (hK'c : K' ⊆ c.chart.source) :
    ∃ (r' : M → M) (N' : Set M), IsRetractionOn T R r' N' ∧ K ∪ K' ⊆ N' := by
  classical
  have := (𝓡∂ 3).locallyCompactSpace
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  set e := c.chart
  set P := c.proj
  obtain ⟨L, hL, hKL, hLN⟩ := exists_compact_between hK h.isOpen hKN
  obtain ⟨w, hw1, hw0, hwI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3) (n := ⊤)
    hK.isClosed hKL
  have hwsupp : tsupport w ⊆ N := by
    refine (closure_minimal ?_ hL.isClosed).trans hLN
    intro z hz
    by_contra hzL
    exact hz (hw0 z hzL)
  have hecont : ContinuousOn (fun z => (e z).val) e.source :=
    continuous_subtype_val.comp_continuousOn e.continuousOn
  have hesm : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun z => (e z).val) e.source :=
    (𝓡∂ 3).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas c.mem_maximalAtlas)
  set back : EuclideanSpace ℝ (Fin 3) → M := fun b => e.symm ((𝓡∂ 3).symm b)
  set G : Set (EuclideanSpace ℝ (Fin 3)) := (𝓡∂ 3).symm ⁻¹' e.target
  have hG : IsOpen G := e.open_target.preimage (𝓡∂ 3).continuous_symm
  have hback : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ back (upperHalf ∩ G) :=
    (contMDiffOn_chart_symm_model c.mem_maximalAtlas).mono fun b hb => ⟨hb.2, hb.1⟩
  have hval : ∀ b ∈ upperHalf ∩ G, back b ∈ e.source ∧ (e (back b)).val = b := fun b hb =>
    ⟨e.map_target hb.2, chart_symm_model_symm hb.1 hb.2⟩
  -- the mixed coordinates
  set mix : M → EuclideanSpace ℝ (Fin 3) := fun z =>
    w z • (e (r z)).val + (1 - w z) • P (e z).val
  set pro : M → EuclideanSpace ℝ (Fin 3) := fun z => P (e z).val
  have hproH : ∀ z, pro z ∈ upperHalf := fun z => c.proj_mem _ (e z).2
  have hmixH : ∀ z, mix z ∈ upperHalf := fun z => by
    have h1 : (0 : ℝ) ≤ (e (r z)).val 0 := (e (r z)).2
    have h2 : (0 : ℝ) ≤ P (e z).val 0 := hproH z
    have h3 := (hwI z).1
    have h4 : 0 ≤ 1 - w z := sub_nonneg.2 (hwI z).2
    simp only [mix, upperHalf, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    positivity
  set A := N ∩ interior {z | w z = 1}
  set B := (e.source ∩ pro ⁻¹' G) \ tsupport w
  set D := e.source ∩ N ∩ r ⁻¹' e.source
  have hD : IsOpen D :=
    (h.smooth.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (e.open_source.inter h.isOpen) e.open_source
  have hwc : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ w := w.contMDiff
  have hproSm : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ pro e.source :=
    P.contDiff.contMDiff.comp_contMDiffOn hesm
  have hmixSm : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ mix D :=
    ((hwc.contMDiffOn).smul (hesm.comp (h.smooth.mono fun z hz => hz.1.2) fun z hz => hz.2)).add
      (((contMDiffOn_const (c := (1 : ℝ))).sub hwc.contMDiffOn).smul
        (hproSm.mono fun z hz => hz.1.1))
  set C := D ∩ mix ⁻¹' G
  have hA : IsOpen A := h.isOpen.inter isOpen_interior
  have hB : IsOpen B :=
    (hproSm.continuousOn.isOpen_inter_preimage e.open_source hG).sdiff (isClosed_tsupport w)
  have hC : IsOpen C := hmixSm.continuousOn.isOpen_inter_preimage hD hG
  have hA1 : ∀ z ∈ A, w z = 1 := fun z hz =>
    show z ∈ {z | w z = 1} from interior_subset hz.2
  have hB0 : ∀ z ∈ B, w z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz.2
  set r' : M → M := fun z => if z ∈ A then r z else if z ∈ B then back (pro z) else back (mix z)
  have eA : EqOn r' r A := fun z hz => if_pos hz
  have eB : EqOn r' (fun z => back (pro z)) B := fun z hz => by
    have : z ∉ A := fun h' => zero_ne_one ((hB0 z hz).symm.trans (hA1 z h'))
    simp only [r', if_neg this, if_pos hz]
  have eC : EqOn r' (fun z => back (mix z)) C := fun z hz => by
    by_cases h1 : z ∈ A
    · simp only [r', if_pos h1, mix, hA1 z h1, one_smul, sub_self, zero_smul, add_zero]
      show r z = e.symm ((𝓡∂ 3).symm (e (r z)).val)
      rw [show (𝓡∂ 3).symm (e (r z)).val = e (r z) from (𝓡∂ 3).left_inv _, e.left_inv hz.1.2]
    by_cases h2 : z ∈ B
    · simp only [r', if_neg h1, if_pos h2, mix, hB0 z h2, zero_smul, sub_zero, one_smul,
        zero_add, pro]
    simp only [r', if_neg h1, if_neg h2]
  refine ⟨r', A ∪ B ∪ C, ⟨(hA.union hB).union hC, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    rcases hz with (hz | hz) | hz
    · exact (((h.smooth.mono inter_subset_left).contMDiffAt (hA.mem_nhds hz)).congr_of_eventuallyEq
        (eA.eventuallyEq_of_mem (hA.mem_nhds hz))).contMDiffWithinAt
    · exact (((hback.comp (hproSm.mono fun y (hy : y ∈ B) => hy.1.1)
        fun y hy => ⟨hproH y, hy.1.2⟩).contMDiffAt (hB.mem_nhds hz)).congr_of_eventuallyEq
          (eB.eventuallyEq_of_mem (hB.mem_nhds hz))).contMDiffWithinAt
    · exact (((hback.comp (hmixSm.mono fun y (hy : y ∈ C) => hy.1)
        fun y hy => ⟨hmixH y, hy.2⟩).contMDiffAt (hC.mem_nhds hz)).congr_of_eventuallyEq
          (eC.eventuallyEq_of_mem (hC.mem_nhds hz))).contMDiffWithinAt
  · rintro z ((hz | hz) | hz)
    · exact eA hz ▸ h.mem z hz.1
    · obtain ⟨h1, h2⟩ := hval _ ⟨hproH z, hz.1.2⟩
      rw [eB hz]
      refine (c.mem_iff _ h1).2 ?_
      rw [h2]
      exact c.proj_proj _
    · obtain ⟨h1, h2⟩ := hval _ ⟨hmixH z, hz.2⟩
      rw [eC hz]
      refine (c.mem_iff _ h1).2 ?_
      rw [h2, map_add, map_smul, map_smul, c.proj_proj,
        (c.mem_iff _ hz.1.2).1 (h.mem z hz.1.1.2)]
  · have hself : ∀ z ∈ e.source ∩ T, pro z = (e z).val := fun z hz => (c.mem_iff z hz.1).1 hz.2
    have hbe : ∀ z ∈ e.source, back (e z).val = z := fun z hz => by
      show e.symm ((𝓡∂ 3).symm (e z).val) = z
      rw [show (𝓡∂ 3).symm (e z).val = e z from (𝓡∂ 3).left_inv _, e.left_inv hz]
    rintro z ⟨(hz | hz) | hz, hzT⟩
    · rw [eA hz, h.eq_self z ⟨hz.1, hzT⟩]
    · rw [eB hz]
      show back (pro z) = z
      rw [hself z ⟨hz.1.1, hzT⟩, hbe z hz.1.1]
    · rw [eC hz]
      show back (mix z) = z
      rw [show mix z = (e z).val by
        simp only [mix, h.eq_self z ⟨hz.1.1.2, hzT⟩]
        rw [show P (e z).val = (e z).val from hself z ⟨hz.1.1.1, hzT⟩, ← add_smul,
          add_sub_cancel, one_smul], hbe z hz.1.1.1]
  · rintro z ((hz | hz) | hz)
    · exact eA hz ▸ h.cond z hz.1
    · obtain ⟨S, -, hS, hiff⟩ := c.convex_cond z hz.1.1
      obtain ⟨h1, h2⟩ := hval _ ⟨hproH z, hz.1.2⟩
      rw [eB hz, hiff _ h1, h2]
      exact hS
    · obtain ⟨S, hconv, hS, hiff⟩ := c.convex_cond z hz.1.1.1
      obtain ⟨h1, h2⟩ := hval _ ⟨hmixH z, hz.2⟩
      rw [eC hz, hiff _ h1, h2]
      exact hconv ((hiff _ hz.1.2).1 (h.cond z hz.1.1.2)) hS (hwI z).1 (sub_nonneg.2 (hwI z).2)
        (add_sub_cancel _ _)
  · rintro z (hz | hz)
    · exact Or.inl (Or.inl ⟨hKN hz, mem_interior_iff_mem_nhds.2 (hw1.filter_mono
        (nhds_le_nhdsSet hz))⟩)
    · have hzT := hK'T hz
      have hs := hK'c hz
      have hp : pro z = (e z).val := (c.mem_iff z hs).1 hzT
      have hg : (e z).val ∈ G := by
        show (𝓡∂ 3).symm (e z).val ∈ e.target
        rw [show (𝓡∂ 3).symm (e z).val = e z from (𝓡∂ 3).left_inv _]
        exact e.map_source hs
      by_cases hsupp : z ∈ tsupport w
      · have hzN := hwsupp hsupp
        have hrz := h.eq_self z ⟨hzN, hzT⟩
        refine Or.inr ⟨⟨⟨hs, hzN⟩, show r z ∈ e.source by rwa [hrz]⟩, ?_⟩
        show mix z ∈ G
        simp only [mix, hrz]
        rw [show P (e z).val = (e z).val from hp, ← add_smul, add_sub_cancel, one_smul]
        exact hg
      · exact Or.inl (Or.inr ⟨⟨hs, show pro z ∈ G by rwa [hp]⟩, hsupp⟩)

/-- A compact part of a set, covered by projection charts, has a neighbourhood with a smooth
retraction into the set. -/
theorem exists_smooth_retraction_near [T2Space M] [SigmaCompactSpace M] {T C : Set M}
    {R : M → M → Prop} (hC : IsCompact C) (hCT : C ⊆ T)
    (hc : ∀ x ∈ C, ∃ c : ProjectionChart T R, x ∈ c.chart.source) :
    ∃ (r : M → M) (N : Set M), IsRetractionOn T R r N ∧ C ⊆ N := by
  classical
  have := (𝓡∂ 3).locallyCompactSpace
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  choose c hxc using fun x : C => hc x x.2
  choose K hK hxK hKc using fun x : C =>
    exists_compact_subset (c x).chart.open_source (hxc x)
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x : C => interior (K x))
    (fun _ => isOpen_interior) fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hxK _⟩
  suffices ∃ (r : M → M) (N : Set M), IsRetractionOn T R r N ∧ (⋃ x ∈ t, K x ∩ C) ⊆ N by
    obtain ⟨r, N, h, hsub⟩ := this
    refine ⟨r, N, h, fun y hy => hsub ?_⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion₂.2 ⟨x, hx, interior_subset hyx, hy⟩
  clear ht
  induction t using Finset.induction with
  | empty => exact ⟨id, ∅, ⟨isOpen_empty, fun _ h => h.elim, fun _ h => h.elim,
      fun _ h => h.1.elim, fun _ h => h.elim⟩, by simp⟩
  | insert x t hxt ih =>
    obtain ⟨r, N, h, hsub⟩ := ih
    obtain ⟨r', N', h', hsub'⟩ := h.extend (c x)
      (t.isCompact_biUnion fun y _ => (hK y).inter_right hC.isClosed)
      hsub (K' := K x ∩ C) (inter_subset_right.trans hCT)
      (inter_subset_left.trans (hKc x))
    refine ⟨r', N', h', ?_⟩
    rw [Finset.set_biUnion_insert, union_comm]
    exact hsub'

/-- A compact set covered by projection charts has a smooth retraction of a neighbourhood. -/
theorem exists_smooth_retraction [T2Space M] [CompactSpace M] {T : Set M} (hT : IsClosed T)
    {R : M → M → Prop} (hc : ∀ x ∈ T, ∃ c : ProjectionChart T R, x ∈ c.chart.source) :
    ∃ (r : M → M) (N : Set M), IsRetractionOn T R r N ∧ T ⊆ N :=
  exists_smooth_retraction_near hT.isCompact subset_rfl hc

end

end Canon
