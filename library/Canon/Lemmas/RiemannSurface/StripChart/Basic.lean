/-
Charts of a surface with values in the strip.
-/
import Canon.Lemmas.RiemannSurface.StripCover
import Canon.Lemmas.RiemannSurface.BorderedInterior

/-!
# Charts over the strip

A surface with a map `v` to the strip has charts with values in the closed strip: near the
punctures at the two ends, and wherever else it is injective, the map itself is a
coordinate; a disc of a holomorphic coordinate inside, scaled, goes to a disc in the open strip.

## Main definitions

* `StripCover.StripChart`: the charts.

## Main results

* `StripCover.IsStripMap.eventually_mem_image`: the map is open onto the closed strip.
* `StripCover.IsStripMap.exists_chart_of_injOn`, `StripCover.IsStripMap.exists_chart_disc`,
  `StripCover.IsStripMap.exists_chart_bot`, `StripCover.IsStripMap.exists_chart_top`: the charts.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric DiscBranchedCover BorderedRiemannSurface EuclideanHalfSpace

noncomputable section

namespace StripCover

/-- The closed strip in the plane. -/
def closedStrip : Set ℂ := {w | w.re ∈ Icc (0 : ℝ) 1}

/-- The open strip in the plane. -/
def openStrip : Set ℂ := {w | w.re ∈ Ioo (0 : ℝ) 1}

/-- The open strip is open. -/
theorem isOpen_openStrip : IsOpen openStrip := isOpen_Ioo.preimage Complex.continuous_re

/-- The open strip lies in the closed one. -/
theorem openStrip_subset_closedStrip : openStrip ⊆ closedStrip := fun _ hw =>
  Ioo_subset_Icc_self hw

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A chart of the surface with values in the closed strip: a homeomorphism of an open set onto
the part of the closed strip in an open set of the plane, holomorphic inside, with the boundary
on the two edges, and equal to `v` unless it avoids the edges. -/
structure StripChart (v : X → ℂ) extends PartialEquiv X ℂ where
  /-- The domain is open. -/
  open_source : IsOpen source
  /-- The open set of the plane. -/
  region : Set ℂ
  /-- It is open. -/
  open_region : IsOpen region
  /-- The image. -/
  target_eq : target = region ∩ closedStrip
  /-- The chart is continuous. -/
  continuousOn_toFun : ContinuousOn toFun source
  /-- Its inverse is continuous. -/
  continuousOn_invFun : ContinuousOn invFun target
  /-- It is holomorphic inside. -/
  holomorphic : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ z, 0 < z.im → ofComplex z ∈ e.target →
    param e z ∈ source → DifferentiableAt ℂ (fun z => toFun (param e z)) z
  /-- The boundary goes to the edges and the interior inside. -/
  mem_boundary_iff : ∀ q ∈ source, q ∈ (𝓡∂ 2).boundary X ↔ (toFun q).re ∉ Ioo (0 : ℝ) 1
  /-- The chart is the map to the strip or it avoids the edges. -/
  kind : EqOn toFun v source ∨ region ⊆ openStrip

variable [BorderedRiemannSurface X] {v : X → ℂ} {P Q : Set X}

namespace IsStripMap

variable (hv : IsStripMap v P Q)
include hv

/-- The boundary is exactly the part over the two lines. -/
theorem mem_boundary_iff_re {q : X} (hq : q ∉ P ∪ Q) :
    q ∈ (𝓡∂ 2).boundary X ↔ (v q).re ∉ Ioo (0 : ℝ) 1 := by
  refine ⟨fun hb h => ?_, fun h => by_contra fun hb => h (hv.re_mem_Ioo hb)⟩
  rcases hv.boundary q hb hq with h1 | h1 <;> simp [h1] at h

/-- **Openness.**  Every point of the closed strip near the value at a point is a value near the
point. -/
theorem eventually_mem_image {q : X} (hq : q ∉ P ∪ Q) {N : Set X} (hN : N ∈ 𝓝 q) :
    ∀ᶠ w in 𝓝 (v q), w ∈ closedStrip → ∃ p ∈ N, p ∉ P ∪ Q ∧ v p = w := by
  obtain ⟨n, hn, hspec⟩ := hv.isDiscMap.exists_local_fibres hv.isNowhereConstant q
  obtain ⟨U, hUN, -, hqU, -, -, hev⟩ := hspec N hN
  rw [completion_of_notMem hq] at hev
  have hc : ContinuousAt toDisc (v q) := by
    have h1 : ContinuousAt (fun w : ℂ => Complex.exp (Complex.I * π * w)) (v q) := by fun_prop
    exact (h1.sub continuousAt_const).div (h1.add continuousAt_const)
      (exp_add_I_ne_zero (hv.strip q hq))
  filter_upwards [hc.eventually hev] with w hw hwS
  rcases eq_or_ne w (v q) with rfl | hne
  · exact ⟨q, mem_of_mem_nhds hN, hq, rfl⟩
  · obtain ⟨hcard, -⟩ := hw (norm_toDisc_le hwS) fun h => hne (toDisc_inj hwS (hv.strip q hq) h)
    obtain ⟨p, hp, hpw⟩ := Set.nonempty_of_ncard_ne_zero (hcard.trans_ne hn.ne')
    have h := (hv.completion_fibre hwS).subset hpw
    exact ⟨p, hUN hp, h.1, h.2⟩

/-- An injective piece of the map that fills a part of the closed strip is a chart. -/
theorem exists_chart {U : Set X} (hne : U.Nonempty) (hU : IsOpen U) (hUP : Disjoint U (P ∪ Q))
    (hinj : InjOn v U) {R : Set ℂ} (hR : IsOpen R) (himg : v '' U = R ∩ closedStrip) :
    ∃ c : StripChart v, c.source = U ∧ c.region = R ∧ EqOn c.toFun v U := by
  have : Nonempty X := ⟨hne.some⟩
  refine ⟨{ hinj.toPartialEquiv v U with
      open_source := hU
      region := R
      open_region := hR
      target_eq := himg
      continuousOn_toFun := hv.continuousOn.mono fun p hp h => disjoint_left.1 hUP hp h
      continuousOn_invFun := ?_
      holomorphic := fun e he z hz hzt _ => (hv.holomorphic e he).differentiableAt
        (((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_preimage_target e)).mem_nhds ⟨hz, hzt⟩)
      mem_boundary_iff := fun q hq =>
        hv.mem_boundary_iff_re fun h => disjoint_left.1 hUP hq h
      kind := Or.inl fun _ _ => rfl }, rfl, rfl, fun _ _ => rfl⟩
  rintro w ⟨p, hp, rfl⟩
  show Tendsto (Function.invFunOn v U) (𝓝[v '' U] (v p)) (𝓝 (Function.invFunOn v U (v p)))
  rw [hinj.leftInvOn_invFunOn hp]
  refine tendsto_def.2 fun N hN => ?_
  filter_upwards [nhdsWithin_le_nhds (hv.eventually_mem_image (fun h => disjoint_left.1 hUP hp h)
    (inter_mem hN (hU.mem_nhds hp))), self_mem_nhdsWithin] with w hw hwU
  obtain ⟨p', ⟨hp'N, hp'U⟩, -, rfl⟩ := hw ((himg ▸ hwU : w ∈ R ∩ closedStrip).2)
  rw [mem_preimage, hinj.leftInvOn_invFunOn hp'U]
  exact hp'N

/-- A chart about a point off the punctures near which the map is injective. -/
theorem exists_chart_of_injOn {q : X} (hq : q ∉ P ∪ Q) {U₀ : Set X} (hU₀ : U₀ ∈ 𝓝 q)
    (hinj : InjOn v U₀) {N : Set X} (hN : N ∈ 𝓝 q) :
    ∃ c : StripChart v, q ∈ c.source ∧ c.source ⊆ N ∧ Disjoint c.source (P ∪ Q) ∧
      EqOn c.toFun v c.source ∧ Bornology.IsBounded c.region := by
  obtain ⟨U, hUN, hUo, hqU⟩ := _root_.mem_nhds_iff.1
    (inter_mem (inter_mem hU₀ hN) (hv.finite.isClosed.isOpen_compl.mem_nhds hq))
  have hUP : ∀ p ∈ U, p ∉ P ∪ Q := fun p hp => (hUN hp).2
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (hv.eventually_mem_image hq (hUo.mem_nhds hqU))
  set V := U ∩ v ⁻¹' ball (v q) δ
  have hVo : IsOpen V := (hv.continuousOn.mono hUP).isOpen_inter_preimage hUo isOpen_ball
  have hqV : q ∈ V := ⟨hqU, mem_ball_self hδ⟩
  obtain ⟨c, hcs, hcr, hce⟩ := hv.exists_chart (R := ball (v q) δ) ⟨q, hqV⟩ hVo
    (disjoint_left.2 fun p hp => hUP p hp.1) (hinj.mono fun p hp => (hUN hp.1).1.1) isOpen_ball (by
      refine subset_antisymm ?_ fun w hw => ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨hp.2, hv.strip p (hUP p hp.1)⟩
      · obtain ⟨p, hpU, -, rfl⟩ := hball hw.1 hw.2
        exact ⟨p, ⟨hpU, hw.1⟩, rfl⟩)
  refine ⟨c, hcs ▸ hqV, ?_, ?_, hcs ▸ hce, hcr ▸ isBounded_ball⟩
  · rw [hcs]
    exact fun p hp => (hUN hp.1).1.2
  · rw [hcs]
    exact disjoint_left.2 fun p hp => hUP p hp.1

/-- The map is injective near a boundary point other than the punctures. -/
theorem exists_injOn_nhds_boundary {q : X} (hb : q ∈ (𝓡∂ 2).boundary X) (hq : q ∉ P ∪ Q) :
    ∃ U ∈ 𝓝 q, InjOn v U := by
  obtain ⟨U, hUN, hUo, hqU, hinj, -⟩ := hv.isDiscMap.exists_injOn_of_mem_boundary
    hv.isNowhereConstant hb (hv.finite.isClosed.isOpen_compl.mem_nhds hq)
  exact ⟨U, hUo.mem_nhds hqU, fun a ha b hb h => hinj ha hb (by
    rw [completion_of_notMem (hUN ha), completion_of_notMem (hUN hb), h])⟩

omit [BorderedRiemannSurface X] in
/-- The map is injective near an interior point at which its derivative is not zero. -/
theorem exists_injOn_nhds_of_deriv_ne_zero {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im) (hzt : ofComplex z ∈ e.target)
    (hd : deriv (fun w => v (param e w)) z ≠ 0) : ∃ U ∈ 𝓝 (param e z), InjOn v U := by
  have hO : IsOpen {w : ℂ | 0 < w.im ∧ ofComplex w ∈ e.target} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)
  have hs := ((hv.holomorphic e he).analyticAt (hO.mem_nhds ⟨hz, hzt⟩)).hasStrictDerivAt
  set Φ := (hs.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph _
  have hΦz : z ∈ Φ.source :=
    (hs.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
  refine ⟨e.source ∩ coord e ⁻¹' Φ.source, ?_, ?_⟩
  · refine ((continuousOn_coord e).isOpen_inter_preimage e.open_source Φ.open_source).mem_nhds
      ⟨param_mem_source e ⟨hz.le, hzt⟩, ?_⟩
    rw [mem_preimage, coord_param e ⟨hz.le, hzt⟩]
    exact hΦz
  · intro a ha b hb h
    have h1 : coord e a = coord e b := Φ.injOn ha.2 hb.2 (by
      show v (param e (coord e a)) = v (param e (coord e b))
      rw [param_coord e ha.1, param_coord e hb.1, h])
    rw [← param_coord e ha.1, ← param_coord e hb.1, h1]

/-- A chart at a puncture at the lower end: the map, on a half strip. -/
theorem exists_chart_bot {q : X} (hq : q ∈ P) {N : Set X} (hN : N ∈ 𝓝 q) :
    ∃ (c : StripChart v) (R : ℝ), IsOpen (insert q c.source) ∧ c.source ⊆ N \ {q} ∧
      Disjoint c.source (P ∪ Q) ∧ EqOn c.toFun v c.source ∧ c.region = {w | w.im < R} := by
  obtain ⟨N', hN'sub, hN'o, hqN'⟩ := _root_.mem_nhds_iff.1 (inter_mem hN
    ((hv.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (fun h : q ∈ (P ∪ Q) \ {q} => h.2 rfl)))
  obtain ⟨U, hUN, hUo, hqU, hinj, R, hsurj⟩ := hv.exists_injOn_bot hq (hN'o.mem_nhds hqN')
  have hUP : ∀ p ∈ U \ {q}, p ∉ P ∪ Q := fun p hp h => (hN'sub (hUN hp.1)).2 ⟨h, hp.2⟩
  set V := (U \ {q}) ∩ v ⁻¹' {w : ℂ | w.im < R}
  have hVo : IsOpen V := (hv.continuousOn.mono hUP).isOpen_inter_preimage
    (hUo.sdiff isClosed_singleton) (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨p₀, hp₀, -, hp₀v⟩ := hsurj ((R - 1 : ℝ) * Complex.I) (by simp) (by simp)
  obtain ⟨c, hcs, hcr, hce⟩ := hv.exists_chart (U := V) (R := {w : ℂ | w.im < R})
    ⟨p₀, hp₀, show (v p₀).im < R by simp [hp₀v]⟩ hVo
    (disjoint_left.2 fun p hp => hUP p hp.1) (hinj.mono inter_subset_left)
    (isOpen_lt Complex.continuous_im continuous_const) (by
      refine subset_antisymm ?_ fun w hw => ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨hp.2, hv.strip p (hUP p hp.1)⟩
      · obtain ⟨p, hpU, -, rfl⟩ := hsurj w hw.2 hw.1
        exact ⟨p, ⟨hpU, hw.1⟩, rfl⟩)
  refine ⟨c, R, ?_, ?_, ?_, hcs ▸ hce, hcr⟩
  · rw [hcs, isOpen_iff_mem_nhds]
    intro p hp
    rcases hp with rfl | hp
    · have h := eventually_nhdsWithin_iff.1
        ((hv.tendsto_bot _ hq).eventually (eventually_lt_atBot R))
      filter_upwards [h, hUo.mem_nhds hqU] with r hr hrU
      exact (em (r = p)).elim Or.inl fun hne => Or.inr ⟨⟨hrU, hne⟩, hr hne⟩
    · exact mem_of_superset (hVo.mem_nhds hp) (subset_insert _ _)
  · rw [hcs]
    exact fun p hp => ⟨(hN'sub (hUN hp.1.1)).1, hp.1.2⟩
  · rw [hcs]
    exact disjoint_left.2 fun p hp => hUP p hp.1

/-- A chart at a puncture at the upper end: the map, on a half strip. -/
theorem exists_chart_top {q : X} (hq : q ∈ Q) {N : Set X} (hN : N ∈ 𝓝 q) :
    ∃ (c : StripChart v) (R : ℝ), IsOpen (insert q c.source) ∧ c.source ⊆ N \ {q} ∧
      Disjoint c.source (P ∪ Q) ∧ EqOn c.toFun v c.source ∧ c.region = {w | R < w.im} := by
  obtain ⟨N', hN'sub, hN'o, hqN'⟩ := _root_.mem_nhds_iff.1 (inter_mem hN
    ((hv.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (fun h : q ∈ (P ∪ Q) \ {q} => h.2 rfl)))
  obtain ⟨U, hUN, hUo, hqU, hinj, R, hsurj⟩ := hv.exists_injOn_top hq (hN'o.mem_nhds hqN')
  have hUP : ∀ p ∈ U \ {q}, p ∉ P ∪ Q := fun p hp h => (hN'sub (hUN hp.1)).2 ⟨h, hp.2⟩
  set V := (U \ {q}) ∩ v ⁻¹' {w : ℂ | R < w.im}
  have hVo : IsOpen V := (hv.continuousOn.mono hUP).isOpen_inter_preimage
    (hUo.sdiff isClosed_singleton) (isOpen_lt continuous_const Complex.continuous_im)
  obtain ⟨p₀, hp₀, -, hp₀v⟩ := hsurj ((R + 1 : ℝ) * Complex.I) (by simp) (by simp)
  obtain ⟨c, hcs, hcr, hce⟩ := hv.exists_chart (U := V) (R := {w : ℂ | R < w.im})
    ⟨p₀, hp₀, show R < (v p₀).im by simp [hp₀v]⟩ hVo
    (disjoint_left.2 fun p hp => hUP p hp.1) (hinj.mono inter_subset_left)
    (isOpen_lt continuous_const Complex.continuous_im) (by
      refine subset_antisymm ?_ fun w hw => ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨hp.2, hv.strip p (hUP p hp.1)⟩
      · obtain ⟨p, hpU, -, rfl⟩ := hsurj w hw.2 hw.1
        exact ⟨p, ⟨hpU, hw.1⟩, rfl⟩)
  refine ⟨c, R, ?_, ?_, ?_, hcs ▸ hce, hcr⟩
  · rw [hcs, isOpen_iff_mem_nhds]
    intro p hp
    rcases hp with rfl | hp
    · have h := eventually_nhdsWithin_iff.1
        ((hv.tendsto_top _ hq).eventually (eventually_gt_atTop R))
      filter_upwards [h, hUo.mem_nhds hqU] with r hr hrU
      exact (em (r = p)).elim Or.inl fun hne => Or.inr ⟨⟨hrU, hne⟩, hr hne⟩
    · exact mem_of_superset (hVo.mem_nhds hp) (subset_insert _ _)
  · rw [hcs]
    exact fun p hp => ⟨(hN'sub (hUN hp.1.1)).1, hp.1.2⟩
  · rw [hcs]
    exact disjoint_left.2 fun p hp => hUP p hp.1

omit hv [BorderedRiemannSurface X] in
/-- A chart on a disc of a holomorphic coordinate inside: the coordinate scaled to a disc in the
open strip. -/
theorem exists_chart_disc (v : X → ℂ) (Φ : OpenPartialHomeomorph X ℂ)
    (hin : ∀ p ∈ Φ.source, p ∉ (𝓡∂ 2).boundary X)
    (hol : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ z : ℂ, 0 < z.im → ofComplex z ∈ e.target →
      param e z ∈ Φ.source → DifferentiableAt ℂ (fun w => Φ (param e w)) z)
    {ρ : ℝ} (hρ : 0 < ρ) (hsub : ball 0 ρ ⊆ Φ.target) :
    ∃ c : StripChart v, c.source = Φ.source ∩ Φ ⁻¹' ball 0 ρ ∧
      c.region = ball (1 / 2 : ℂ) (1 / 4) ∧
      EqOn c.toFun (fun p => 1 / 2 + Φ p / (4 * ρ)) c.source := by
  set R := ball (1 / 2 : ℂ) (1 / 4) with hRdef
  have hRS : R ⊆ openStrip := fun w hw => by
    have h1 : |w.re - 1 / 2| < 1 / 4 := by
      refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hw)
      simpa using Complex.abs_re_le_norm (w - 1 / 2)
    rw [abs_lt] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hκ0 : ((4 : ℂ) * ρ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 hρ.ne')
  have hκn : ‖(4 : ℂ) * ρ‖ = 4 * ρ := by
    simp [abs_of_pos hρ]
  set f : X → ℂ := fun p => 1 / 2 + Φ p / (4 * ρ) with hf
  set g : ℂ → X := fun w => Φ.symm (4 * ρ * (w - 1 / 2)) with hg
  have hA : ∀ w ∈ R, (4 : ℂ) * ρ * (w - 1 / 2) ∈ ball (0 : ℂ) ρ := fun w hw => by
    rw [mem_ball_zero_iff, norm_mul, hκn]
    nlinarith [mem_ball_iff_norm.1 hw]
  have hfR : ∀ p, Φ p ∈ ball (0 : ℂ) ρ → f p ∈ R := fun p hp => by
    rw [hRdef, mem_ball_iff_norm, hf, add_sub_cancel_left, norm_div, hκn,
      div_lt_iff₀ (by positivity)]
    linarith [mem_ball_zero_iff.1 hp]
  set U := Φ.source ∩ Φ ⁻¹' ball 0 ρ
  have hgf : ∀ p ∈ U, g (f p) = p := fun p hp => by
    simp only [hf, hg, add_sub_cancel_left, mul_div_cancel₀ _ hκ0, Φ.left_inv hp.1]
  have hfg : ∀ w ∈ R, g w ∈ U ∧ f (g w) = w := fun w hw => by
    have hwt := hsub (hA w hw)
    refine ⟨⟨Φ.map_target hwt, ?_⟩, ?_⟩
    · show Φ (g w) ∈ ball 0 ρ
      rw [hg, Φ.right_inv hwt]
      exact hA w hw
    · simp only [hf, hg, Φ.right_inv hwt, mul_div_cancel_left₀ _ hκ0, add_sub_cancel]
  exact ⟨{ toFun := f
           invFun := g
           source := U
           target := R ∩ closedStrip
           map_source' := fun p hp =>
             ⟨hfR p hp.2, openStrip_subset_closedStrip (hRS (hfR p hp.2))⟩
           map_target' := fun w hw => (hfg w hw.1).1
           left_inv' := hgf
           right_inv' := fun w hw => (hfg w hw.1).2
           open_source := Φ.continuousOn.isOpen_inter_preimage Φ.open_source isOpen_ball
           region := R
           open_region := isOpen_ball
           target_eq := rfl
           continuousOn_toFun := continuousOn_const.add
             ((Φ.continuousOn.mono inter_subset_left).div_const _)
           continuousOn_invFun := Φ.continuousOn_symm.comp
             (by fun_prop : Continuous fun w : ℂ => (4 : ℂ) * ρ * (w - 1 / 2)).continuousOn
             fun w hw => hsub (hA w hw.1)
           holomorphic := fun e he z hz hzt hzU =>
             ((hol e he z hz hzt hzU.1).div_const _).const_add _
           mem_boundary_iff := fun p hp =>
             iff_of_false (hin p hp.1) (not_not.2 (hRS (hfR p hp.2)))
           kind := Or.inr hRS }, rfl, rfl, fun _ _ => rfl⟩

end IsStripMap

end StripCover
