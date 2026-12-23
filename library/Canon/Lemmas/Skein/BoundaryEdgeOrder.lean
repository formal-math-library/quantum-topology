/-
The boundary order of an oriented surface has no cycles on a boundary edge.
-/
import Canon.Skein.MullerBasis
import Canon.Lemmas.Skein.BoundaryDirection
import Canon.Lemmas.Surface.PuncturedBoundary
import Mathlib.Topology.Order.IntermediateValue

/-!
# The order along a boundary edge

On an oriented surface two boundary points `v` and `w` may come before each other in both
directions only if they lie on a closed boundary circle: the two pieces of the boundary, from
`v` to `w` and from `w` back to `v`, run in the same direction, so they together form a compact
subset of the boundary that is also open in it, and so contain the whole boundary component.

## Main statements

* `Skein.BoundaryDirection.image_union_mem_nhdsWithin_boundary`: two pieces of the boundary that
  meet in a point, one arriving there and one leaving, cover a neighbourhood of it in the
  boundary.
* `Skein.BoundaryDirection.isCompact_connectedComponentIn_of_boundaryPrecedes_symm`: if two
  points come before each other in both directions, their boundary component is compact.
* `Skein.BoundaryDirection.not_boundaryPrecedes_symm`: on a boundary component that is not
  compact, a boundary edge, the order is asymmetric.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.BoundaryDirection

open HalfPlaneBoundary

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The map `u ↦ (0, u)` into the half-plane is continuous. -/
theorem continuous_bpt : Continuous bpt :=
  Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)) _

/-- Let two orientation-preserving charts `ψ` and `ψ'` at the boundary take the same value `p`
at `(0, a)` and `(0, d)`, and let `a' < a` and `d < d'`.  Then the pieces `ψ ({0} × [a', a])`
and `ψ' ({0} × [d, d'])` of the boundary together are a neighbourhood of `p` in the boundary. -/
theorem image_union_mem_nhdsWithin_boundary {ψ ψ' : EuclideanHalfSpace 2 → S}
    (hψ : IsOrientedHalfDisc o ψ) (hψ' : IsOrientedHalfDisc o ψ') {a a' d d' : ℝ}
    (ha : a' < a) (hd : d < d') (h : ψ (bpt a) = ψ' (bpt d)) :
    (fun s => ψ (bpt s)) '' Icc a' a ∪ (fun s => ψ' (bpt s)) '' Icc d d' ∈
      𝓝[(𝓡∂ 2).boundary S] ψ (bpt a) := by
  obtain ⟨w, w', hw, hw', hpos⟩ := exists_hasDerivAt_chart hψ hψ' h
  have hγ : Continuous fun s => ψ (bpt s) := hψ.1.continuous.comp continuous_bpt
  have hγ' : Continuous fun s => ψ' (bpt s) := hψ'.1.continuous.comp continuous_bpt
  set p : S := ψ (bpt a)
  set φ := extChartAt (𝓡∂ 2) p
  set g : ℝ → ℝ := fun s => φ (ψ (bpt s)) 1
  set g' : ℝ → ℝ := fun s => φ (ψ' (bpt s)) 1
  have hg : HasDerivAt g (w 1) a :=
    ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt _ hw
  have hg' : HasDerivAt g' (w' 1) d :=
    ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt _ hw'
  obtain ⟨δ, hδ, hs⟩ := exists_forall_slope_mul_pos hg (left_ne_zero_of_mul hpos.ne')
  obtain ⟨δ', hδ', hs'⟩ := exists_forall_slope_mul_pos hg' (right_ne_zero_of_mul hpos.ne')
  -- times before `a` and after `d` at which both curves stay in the chart
  have hnear : ∀ᶠ s in 𝓝[≤] a, s ∈ Icc a' a ∧ ψ (bpt s) ∈ φ.source ∧ |s - a| < δ := by
    refine Eventually.and (Icc_mem_nhdsLE ha) (Eventually.filter_mono nhdsWithin_le_nhds ?_)
    refine Eventually.and (hγ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds p)) ?_
    filter_upwards [Metric.ball_mem_nhds a hδ] with s hs
    rwa [Metric.mem_ball, Real.dist_eq] at hs
  have hnear' : ∀ᶠ s in 𝓝[≥] d, s ∈ Icc d d' ∧ ψ' (bpt s) ∈ φ.source ∧ |s - d| < δ' := by
    refine Eventually.and (Icc_mem_nhdsGE hd) (Eventually.filter_mono nhdsWithin_le_nhds ?_)
    refine Eventually.and (hγ'.continuousAt.preimage_mem_nhds ?_) ?_
    · rw [← h]
      exact extChartAt_source_mem_nhds p
    filter_upwards [Metric.ball_mem_nhds d hδ'] with s hs
    rwa [Metric.mem_ball, Real.dist_eq] at hs
  obtain ⟨a'', ha'', hA⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 hnear
  obtain ⟨d'', hd'', hD⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hnear'
  have hl := hs a'' (ne_of_lt ha'') (hA (left_mem_Icc.2 ha''.le)).2.2
  have hr := hs' d'' (ne_of_gt hd'') (hD (right_mem_Icc.2 hd''.le)).2.2
  have hgd : g' d = g a := congrArg (fun q => φ q 1) h.symm
  -- the chart values at these two times lie on different sides of the value at `p`
  have hA0 : (g a'' - g a) * w 1 < 0 := by
    rw [div_mul_eq_mul_div] at hl
    exact ((div_pos_iff.1 hl).resolve_left fun h2 => absurd h2.2 (by linarith [ha''])).1
  have hD0 : 0 < (g' d'' - g a) * w' 1 := by
    rw [div_mul_eq_mul_div, hgd] at hr
    exact ((div_pos_iff.1 hr).resolve_right fun h2 => absurd h2.2 (by linarith [hd''])).1
  have hU : uIcc (g a'') (g' d'') ∈ 𝓝 (g a) := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have x1 : g a'' < g a := sub_neg.1 (neg_of_mul_neg_left hA0 h1.le)
      have x2 : g a < g' d'' := sub_pos.1 (pos_of_mul_pos_left hD0 h2.le)
      rw [uIcc_of_le (x1.trans x2).le]
      exact Icc_mem_nhds x1 x2
    · have x1 : g a < g a'' := sub_pos.1 (pos_of_mul_neg_left hA0 h1.le)
      have x2 : g' d'' < g a := sub_neg.1 (neg_of_mul_pos_left hD0 h2.le)
      rw [uIcc_of_ge (x2.trans x1).le]
      exact Icc_mem_nhds x2 x1
  have hcont : ∀ {γ : ℝ → S}, Continuous γ → ∀ {s : ℝ}, γ s ∈ φ.source →
      ContinuousAt (fun t => φ (γ t) 1) s := fun hc _ hs =>
    ((PiLp.continuous_apply 2 _ 1).continuousAt.comp
      (continuousAt_extChartAt' (I := 𝓡∂ 2) hs)).comp hc.continuousAt
  have hcover : ∀ t ∈ uIcc (g a'') (g' d''),
      ∃ z ∈ (fun s => ψ (bpt s)) '' Icc a' a ∪ (fun s => ψ' (bpt s)) '' Icc d d',
        z ∈ φ.source ∧ z ∈ (𝓡∂ 2).boundary S ∧ φ z 1 = t := by
    intro t ht
    rcases uIcc_subset_uIcc_union_uIcc (b := g a) ht with ht | ht
    · obtain ⟨s, hsI, e⟩ := intermediate_value_uIcc (f := g) (a := a'') (b := a)
        (fun s hsI => (hcont hγ
          (hA (uIcc_of_le ha''.le ▸ hsI)).2.1).continuousWithinAt) ht
      have hm := hA (uIcc_of_le ha''.le ▸ hsI)
      exact ⟨_, Or.inl (mem_image_of_mem _ hm.1), hm.2.1, (hψ.2.2.2 _).2 (bpt_val_zero s), e⟩
    · rw [← hgd] at ht
      obtain ⟨s, hsI, e⟩ := intermediate_value_uIcc (f := g') (a := d) (b := d'')
        (fun s hsI => (hcont hγ'
          (hD (uIcc_of_le hd''.le ▸ hsI)).2.1).continuousWithinAt) ht
      have hm := hD (uIcc_of_le hd''.le ▸ hsI)
      exact ⟨_, Or.inr (mem_image_of_mem _ hm.1), hm.2.1, (hψ'.2.2.2 _).2 (bpt_val_zero s), e⟩
  have hline : ∀ {z : S}, z ∈ φ.source → z ∈ (𝓡∂ 2).boundary S → φ z 0 = 0 := fun hz hzb => by
    have hz' := (extChartAt_source (𝓡∂ 2) p).subset hz
    exact (Surface.mem_boundary_iff_chart _ hz').1 hzb
  have hev : ∀ᶠ y in 𝓝 p, y ∈ φ.source ∧ φ y 1 ∈ uIcc (g a'') (g' d'') :=
    Eventually.and (extChartAt_source_mem_nhds p)
      (((PiLp.continuous_apply 2 _ 1).continuousAt.comp
        (continuousAt_extChartAt (I := 𝓡∂ 2) p)).preimage_mem_nhds hU)
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [hev] with y hy hyb
  obtain ⟨z, hzK, hzs, hzb, hz1⟩ := hcover _ hy.2
  suffices hzy : z = y by rwa [← hzy]
  refine φ.injOn hzs hy.1 ?_
  ext i
  fin_cases i
  · exact (hline hzs hzb).trans (hline hy.1 hyb).symm
  · exact hz1

/-- If two boundary points of an oriented Hausdorff surface come before each other in both
directions, then the boundary component of the first is compact: it is a closed circle. -/
theorem isCompact_connectedComponentIn_of_boundaryPrecedes_symm [T2Space S] {v w : S}
    (hvw : BoundaryPrecedes o v w) (hwv : BoundaryPrecedes o w v) :
    IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) v) := by
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, hba, rfl, rfl⟩ := hvw
  obtain ⟨ψ', hψ', x', -, y', -, hx', hy', hdc, hc, hd⟩ := hwv
  obtain ⟨a, rfl⟩ : ∃ a, x = bpt a := ⟨_, eq_bpt hx⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = bpt b := ⟨_, eq_bpt hy⟩
  obtain ⟨c, rfl⟩ : ∃ c, x' = bpt c := ⟨_, eq_bpt hx'⟩
  obtain ⟨d, rfl⟩ : ∃ d, y' = bpt d := ⟨_, eq_bpt hy'⟩
  simp only [bpt_val_one] at hba hdc
  set B := (𝓡∂ 2).boundary S
  set K := (fun s => ψ (bpt s)) '' Icc b a ∪ (fun s => ψ' (bpt s)) '' Icc d c
  have hKc : IsCompact K :=
    (isCompact_Icc.image (hψ.1.continuous.comp continuous_bpt)).union
      (isCompact_Icc.image (hψ'.1.continuous.comp continuous_bpt))
  have hKB : K ⊆ B := by
    rintro _ (⟨s, -, rfl⟩ | ⟨s, -, rfl⟩)
    exacts [(hψ.2.2.2 _).2 (bpt_val_zero s), (hψ'.2.2.2 _).2 (bpt_val_zero s)]
  have hopen : ∀ z ∈ K, K ∈ 𝓝[B] z := by
    have hva : K ∈ 𝓝[B] ψ (bpt a) :=
      image_union_mem_nhdsWithin_boundary hψ hψ' hba hdc hd.symm
    have hwb : K ∈ 𝓝[B] ψ' (bpt c) := by
      refine mem_of_superset (image_union_mem_nhdsWithin_boundary hψ' hψ hdc hba hc) ?_
      rw [union_comm]
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · rcases hs.2.eq_or_lt with rfl | hsa
      · exact hva
      rcases hs.1.eq_or_lt with rfl | hbs
      · simpa only [hc] using hwb
      refine mem_of_superset (image_union_mem_nhdsWithin_boundary hψ hψ hbs hsa rfl) ?_
      exact union_subset ((image_mono (Icc_subset_Icc_right hs.2)).trans subset_union_left)
        ((image_mono (Icc_subset_Icc_left hs.1)).trans subset_union_left)
    · rcases hs.2.eq_or_lt with rfl | hsc
      · exact hwb
      rcases hs.1.eq_or_lt with rfl | hds
      · simpa only [hd] using hva
      refine mem_of_superset (image_union_mem_nhdsWithin_boundary hψ' hψ' hds hsc rfl) ?_
      exact union_subset ((image_mono (Icc_subset_Icc_right hs.2)).trans subset_union_right)
        ((image_mono (Icc_subset_Icc_left hs.1)).trans subset_union_right)
  set v := ψ (bpt a)
  have hvK : v ∈ K := Or.inl ⟨a, right_mem_Icc.2 hba.le, rfl⟩
  have hvB : v ∈ B := hKB hvK
  have hCB : connectedComponentIn B v ⊆ B := connectedComponentIn_subset _ _
  have hC : IsClosed (connectedComponentIn B v) :=
    isClosed_of_closure_subset <|
      (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hvB))
        (closure_minimal hCB Surface.isClosed_boundary)
  refine hKc.of_isClosed_subset hC fun z hz => ?_
  by_contra hzK
  have hU : ∀ y ∈ K, y ∈ interior (K ∪ Bᶜ) := fun y hy => mem_interior_iff_mem_nhds.2 <| by
    filter_upwards [mem_nhdsWithin_iff_eventually.1 (hopen y hy)] with t ht
    exact (em (t ∈ B)).imp ht id
  obtain ⟨t, htC, htU, htK⟩ := isPreconnected_connectedComponentIn
    (interior (K ∪ Bᶜ)) Kᶜ isOpen_interior hKc.isClosed.isOpen_compl
    (fun y _ => (em (y ∈ K)).imp (hU y) id)
    ⟨v, mem_connectedComponentIn hvB, hU v hvK⟩ ⟨z, hz, hzK⟩
  rcases interior_subset htU with ht | ht
  exacts [htK ht, ht (hCB htC)]

/-- On a boundary component that is not compact, a boundary edge, two points do not come before
each other in both directions. -/
theorem not_boundaryPrecedes_symm [T2Space S] {v w : S}
    (hv : ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S) v))
    (hvw : BoundaryPrecedes o v w) : ¬ BoundaryPrecedes o w v := fun hwv =>
  hv (isCompact_connectedComponentIn_of_boundaryPrecedes_symm hvw hwv)

end Skein.BoundaryDirection
