/-
The order of the points after the marked points along the boundary of an oriented surface.
-/
import Canon.Lemmas.SurfaceDiagram.BoundaryOrder
import Canon.Lemmas.MixedLemmas.Skein.BoundaryMotion

/-!
# Points after the marked points

An isotopy of an oriented surface keeps the direction of the boundary.  So the arcs into which the
marked points cut the boundary begin at different marked points.

## Main results

* `MixedLemmas.Skein.IsEndCharts.exists_apply_eq_of_lt`: before stays before.
* `MixedLemmas.Skein.IsEndCharts.symm_eq_symm_of_isPreconnected`: one arc begins at one point.
-/

open scoped Manifold ContDiff Topology
open Set Function _root_.Skein _root_.Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {r : ℕ} {o : Manifold.Orientation (𝓡∂ 2) F} {B K : Set F}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- **Before stays before.**  A diffeomorphism which preserves the orientation carries points just
before a point of the edge of an end chart to points just before its image. -/
theorem IsEndCharts.exists_apply_eq_of_lt (hκ : IsEndCharts o B κ) {φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F}
    (hφ : o.Preserves o φ) {i j : Fin r} {s s' c c' : ℝ}
    (h : φ ((κ i).symm (halfPoint 0 s)) = (κ j).symm (halfPoint 0 s')) (hc : c < s)
    (hc' : c' < s') :
    ∃ u ∈ Ioo c s, ∃ u' ∈ Ioo c' s',
      φ ((κ i).symm (halfPoint 0 u)) = (κ j).symm (halfPoint 0 u') := by
  set e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) :=
    (κ i).symm.trans (φ.toHomeomorph.toOpenPartialHomeomorph.trans (κ j)) with he
  have hes : ∀ z, z ∈ e.source ↔ φ ((κ i).symm z) ∈ (κ j).source := fun z => by
    simp [he, hκ.target_eq]
  have hea : ∀ z, e z = κ j (φ ((κ i).symm z)) := fun z => rfl
  have hz0 : halfPoint 0 s ∈ e.source := (hes _).2 (h ▸ hκ.symm_mem j _)
  have hez0 : e (halfPoint 0 s) = halfPoint 0 s' := by
    rw [hea, h, hκ.apply_symm j _]
  have ho : ∀ x ∈ e.source, SurfaceDiagram.halfPlaneOrientation.PreservesAt
      SurfaceDiagram.halfPlaneOrientation e x := fun x hx => by
    set w := (κ i).symm x with hw
    have hwi : w ∈ (κ i).source := hκ.symm_mem i x
    have hwj : φ w ∈ (κ j).source := (hes x).1 hx
    have hκd : ∀ i, ∀ w ∈ (κ i).source, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (κ i) w := fun i w hw =>
      ((hκ.isSmoothChart i).1.contMDiffAt
        ((κ i).open_source.mem_nhds hw)).mdifferentiableAt (by simp)
    have hed : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) e x := by
      have h1 := (φ.contMDiff.comp (hκ.contMDiff_symm i)).mdifferentiable (by simp) x
      exact MDifferentiableAt.comp (g := κ j) x (hκd j _ hwj) h1
    have hxw : κ i w = x := hκ.apply_symm i x
    have h1 : o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) (e ∘ κ i) w := by
      refine ((hκ.preservesAt j _ hwj).comp (hφ w) (hκd j _ hwj)
        (φ.contMDiff.mdifferentiable (by simp) w)).congr_of_eventuallyEq ?_
      filter_upwards [(κ i).open_source.mem_nhds hwi] with v hv
      show κ j (φ v) = κ j (φ ((κ i).symm (κ i v)))
      rw [(κ i).left_inv hv]
    have h2 := (hκ.preservesAt i w hwi).of_comp_right h1 (by rw [hxw]; exact hed) (hκd i w hwi)
    rw [hxw] at h2
    exact Manifold.Orientation.preservesAt_neg_neg_iff.1 h2
  have hz0' : halfPoint 0 s' ∈ e.target := hez0 ▸ e.map_source hz0
  have hes0 : e.symm (halfPoint 0 s') = halfPoint 0 s := by rw [← hez0, e.left_inv hz0]
  have hc0 : Continuous fun v : ℝ => halfPoint 0 v :=
    continuous_halfPoint.comp (continuous_const.prodMk continuous_id)
  have hev : ∀ᶠ v in 𝓝 s', halfPoint 0 v ∈ e.target ∧ c < (e.symm (halfPoint 0 v)).1 1 := by
    have h1 : ∀ᶠ z in 𝓝 (halfPoint 0 s'), z ∈ e.target ∧ c < (e.symm z).1 1 := by
      refine Filter.Eventually.and (e.open_target.mem_nhds hz0') ?_
      have h2 : ContinuousAt (fun z => (e.symm z).1 1) (halfPoint 0 s') :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          continuous_subtype_val).continuousAt.comp (e.continuousAt_symm hz0')
      refine h2.eventually (lt_mem_nhds ?_)
      show c < (e.symm (halfPoint 0 s')).1 1
      rw [hes0]
      exact hc
    exact hc0.continuousAt.eventually h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨u', hu', hu's⟩ := exists_between (max_lt hc' (sub_lt_self s' hε))
  have hmem' : ∀ v ∈ Icc u' s', halfPoint 0 v ∈ e.target ∧ c < (e.symm (halfPoint 0 v)).1 1 :=
    fun v hv => hball v (by
      rw [Real.ball_eq_Ioo]
      exact ⟨(le_max_right _ _).trans_lt (hu'.trans_le hv.1), by linarith [hv.2]⟩)
  obtain ⟨hut, huc⟩ := hmem' u' ⟨le_rfl, hu's.le⟩
  set q := e.symm (halfPoint 0 u') with hq
  have hqs : q ∈ e.source := e.map_target hut
  have heq : e q = halfPoint 0 u' := e.right_inv hut
  have hq0 : q.1 0 = 0 := by
    rw [← SurfaceDiagram.isBoundaryPoint_halfSpace_iff, Brouwer.isBoundaryPoint_halfSpace_iff e hqs,
      heq]
    exact max_self 0
  have hlt : q.1 1 < s := SurfaceDiagram.lt_of_preservesAt_chart e ho hz0 hqs
    (by rw [hez0]; exact max_self 0) (by rw [heq]; exact max_self 0)
    (by rw [heq, hez0]; exact hu's) fun z hz h1 h2 => by
      rw [heq] at h1
      rw [hez0] at h2
      have h3 := halfPoint_eta z
      rw [hz] at h3
      exact h3 ▸ (hmem' (z.1 1) ⟨h1, h2⟩).1
  refine ⟨q.1 1, ⟨huc, hlt⟩, u', ⟨(le_max_left _ _).trans_lt hu', hu's⟩, ?_⟩
  have h3 := halfPoint_eta q
  rw [hq0] at h3
  rw [h3, ← heq, hea, (κ j).left_inv ((hes q).1 hqs)]

variable [T2Space F]

/-- **One arc begins at one point.**  Let `K` be a closed set.  If two points after points of `K`
in end charts, with no point of `K` between, lie in one connected piece of the boundary off `K`,
then they are after the same point of `K`. -/
theorem IsEndCharts.symm_eq_symm_of_isPreconnected (hκ : IsEndCharts o B κ) (hK : IsClosed K)
    {i j : Fin r} {y s y' s' : ℝ} (hy : y < s) (hy' : y' < s')
    (hyK : (κ i).symm (halfPoint 0 y) ∈ K) (hyK' : (κ j).symm (halfPoint 0 y') ∈ K)
    (hs' : ∀ w ∈ Ioc y' s', (κ j).symm (halfPoint 0 w) ∉ K)
    (hs : ∀ w ∈ Ioc y s, (κ i).symm (halfPoint 0 w) ∉ K) {J : Set F} (hJ : IsPreconnected J)
    (hJb : J ⊆ (𝓡∂ 2).boundary F) (hJK : Disjoint J K)
    (hi : (κ i).symm (halfPoint 0 s) ∈ J) (hj : (κ j).symm (halfPoint 0 s') ∈ J) :
    (κ i).symm (halfPoint 0 y) = (κ j).symm (halfPoint 0 y') := by
  obtain ⟨φ, hφ, hφs⟩ := exists_isSlide_of_isPreconnected hK hJ hJb hJK hi hj
  obtain ⟨u, hu, u', hu', hφu⟩ := hκ.exists_apply_eq_of_lt (hφ.preserves o) hφs hy hy'
  -- the segment just before the second point is open and closed
  set S : Set F := (fun w => (κ i).symm (halfPoint 0 w)) '' Ioo y s with hS
  have hSc : IsPreconnected (φ '' S) :=
    (isPreconnected_Ioo.image _ (hκ.contMDiff_symm_halfPoint i).continuous.continuousOn).image _
      φ.continuous.continuousOn
  set U : Set F := (κ j).source ∩ κ j ⁻¹' {z | z.1 1 ∈ Ioo y' s'} with hU
  set V : Set F := ((fun w => (κ j).symm (halfPoint 0 w)) '' Icc y' s')ᶜ with hV
  have hUo : IsOpen U := (κ j).isOpen_inter_preimage (isOpen_Ioo.preimage
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val))
  have hVc : IsCompact ((fun w => (κ j).symm (halfPoint 0 w)) '' Icc y' s') :=
    isCompact_Icc.image (hκ.contMDiff_symm_halfPoint j).continuous
  have hSV : φ '' S ⊆ (fun w => (κ j).symm (halfPoint 0 w)) '' Icc y' s' := by
    have hb : ∀ x ∈ φ '' S, x ∈ (𝓡∂ 2).boundary F := by
      rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
      exact (SurfaceDiagram.isBoundaryPoint_homeomorph_iff φ.toHomeomorph _).2
        (hκ.isBoundaryPoint i w)
    have hsub : φ '' S ⊆ U ∪ V := by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine or_iff_not_imp_right.2 fun hx => ?_
      obtain ⟨v, hv, hvx⟩ := not_not.1 hx
      have hvy : v ≠ y' := by
        rintro rfl
        refine hs w ⟨hw.1, hw.2.le⟩ ?_
        have h1 : φ ((κ j).symm (halfPoint 0 v)) = φ ((κ i).symm (halfPoint 0 w)) :=
          (hφ.apply_eq hyK').trans hvx
        exact φ.injective h1 ▸ hyK'
      have hvs : v ≠ s' := by
        rintro rfl
        exact hw.2.ne' (hκ.eq_of_symm_eq (φ.injective (hφs.trans hvx))).2
      rw [← hvx]
      refine ⟨hκ.symm_mem j _, ?_⟩
      show (κ j ((κ j).symm (halfPoint 0 v))).1 1 ∈ Ioo y' s'
      rw [hκ.apply_symm j _]
      exact ⟨lt_of_le_of_ne hv.1 hvy.symm, lt_of_le_of_ne hv.2 hvs⟩
    intro x hx
    by_contra hxV
    obtain ⟨z, hz, hzU, hzV⟩ := hSc U V hUo hVc.isClosed.isOpen_compl hsub
      ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, by
        rw [hφu]
        refine ⟨hκ.symm_mem j _, ?_⟩
        show (κ j ((κ j).symm (halfPoint 0 u'))).1 1 ∈ Ioo y' s'
        rw [hκ.apply_symm j _]
        exact hu'⟩ ⟨x, hx, hxV⟩
    exact hzV ⟨(κ j z).1 1, Ioo_subset_Icc_self hzU.2,
      symm_halfPoint_of_mem_boundary hzU.1 (hb z hz)⟩
  have hcl : (κ i).symm (halfPoint 0 y) ∈ closure (φ '' S) := by
    have h1 : (κ i).symm (halfPoint 0 y) ∈ closure S := by
      refine image_closure_subset_closure_image
        (hκ.contMDiff_symm_halfPoint i).continuous ⟨y, ?_, rfl⟩
      rw [closure_Ioo hy.ne]
      exact ⟨le_rfl, hy.le⟩
    have h2 := image_closure_subset_closure_image φ.continuous ⟨_, h1, rfl⟩
    rwa [hφ.apply_eq hyK] at h2
  obtain ⟨v, hv, hvk⟩ := hVc.isClosed.closure_subset_iff.2 hSV hcl
  rcases hv.1.eq_or_lt with rfl | h
  · exact hvk.symm
  · rw [← hvk] at hyK
    exact absurd hyK (hs' v ⟨h, hv.2⟩)

end MixedLemmas.Skein
