import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CancelIteration
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic

/-!
# Cancellation away from a cut

A branch from a source to a saddle of index one lies below a cut which has both below it, so the
tube in which the two are cancelled can be taken below the cut, and the cut is one of the new
field. Hence a flow with a cut turns into one with one source and one sink and the same cut.

## Main definitions

* `LinearZeroFlow.IsCutBy H h`: a cut with the zeros of index at most one exactly below;
* `CancellingChart.shrink`: the same chart with a thinner tube.

## Main results

* `CancellingChart.exists_shrink_neg`: a tube below the cut;
* `LinearZeroFlow.IsCutBy.exists_heegaardFlow`: one source, one sink and the same cut.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

open MorseDynamics

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3}

/-- The function `h` is a cut of the field of the flow with the zeros of index at most one exactly
below. -/
structure LinearZeroFlow.IsCutBy (H : LinearZeroFlow M) (h : M.carrier → ℝ) : Prop where
  cut : IsFlowCut H.field h
  neg_iff : ∀ i, ∀ p ∈ H.zeros i, (h p < 0 ↔ i ≤ 1)

namespace CancellingChart

variable {H : LinearZeroFlow M} {p q p' : M.carrier} (P : CancellingChart H p q p')
  {h : M.carrier → ℝ}

/-- The same chart with a thinner tube. -/
def shrink {η : ℝ} (hη : 0 < η) (hle : η ≤ P.radius) : CancellingChart H p q p' :=
  have hsub : cancellingTube η ⊆ cancellingTube P.radius := fun y hy =>
    ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hy.2.trans hle⟩
  { chart := P.chart
    radius := η
    mem_atlas := P.mem_atlas
    radius_pos := hη
    tube_subset := hsub.trans P.tube_subset
    symm_source := P.symm_source
    symm_saddle := P.symm_saddle
    inner_pos := fun y hy => P.inner_pos y (hsub hy)
    velocity_neg := fun y hy => P.velocity_neg y (hsub hy)
    tendsto_axis := fun y hy => P.tendsto_axis y (hsub hy)
    tendsto_beyond := fun y hy => P.tendsto_beyond y (hsub hy)
    flow_end := fun y hy h4 s hs hsη => P.flow_end y (hsub hy) h4 s hs (hsη.trans hle) }

/-- On the axis the field points along the axis. -/
theorem perp_chartVelocity_single {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 4) :
    perp (chartVelocity P.chart H.field (EuclideanSpace.single 0 u)) = 0 := by
  set v := chartVelocity P.chart H.field
  set y : Space := EuclideanSpace.single 0 u
  set w := perp (v y) with hw
  by_contra hw0
  have hη := P.radius_pos
  have hy : y ∈ P.chart.target :=
    P.tube_subset (P.single_mem_tube ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hvc : ContinuousAt (fun z => ⟪w, perp (v z)⟫) y :=
    continuousAt_const.inner (continuous_perp.continuousAt.comp
      ((continuousOn_chartVelocity P.mem_atlas H.contMDiff_field).continuousAt
        (P.chart.open_target.mem_nhds hy)))
  have hz : Tendsto (fun ε : ℝ => y + (-ε) • w) (𝓝[>] 0) (𝓝 y) :=
    ((continuous_const.add (continuous_neg.smul continuous_const)).tendsto'
       0 y (by simp [y])).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪w, perp (v (y + (-ε) • w))⟫ ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hη (norm_pos_iff.2 hw0))] with ε hε
    have hp : perp (y + (-ε) • w) = (-ε) • w := by
      rw [hw]; exact perp_single_add u (-ε) _
    have hmem : y + (-ε) • w ∈ cancellingTube P.radius := by
      refine ⟨?_, ?_⟩
      · rw [hw, single_add_apply_zero]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · rw [hp, norm_smul, norm_neg, Real.norm_of_nonneg hε.1.le]
        exact ((lt_div_iff₀ (norm_pos_iff.2 hw0)).1 hε.2).le
    have hne : perp (y + (-ε) • w) ≠ 0 := by
      rw [hp]
      exact smul_ne_zero (neg_ne_zero.2 hε.1.ne') hw0
    have := P.inner_pos _ hmem hne
    rw [hp, real_inner_smul_left] at this
    nlinarith [hε.1]
  have := le_of_tendsto (hvc.tendsto.comp hz) hev
  rw [← hw, real_inner_self_eq_norm_sq] at this
  exact (pow_pos (norm_pos_iff.2 hw0) 2).not_ge this

/-- The segment between a source and a saddle below a cut is below the cut. -/
theorem segment_neg (hh : IsFlowCut H.field h) (hp : h p < 0) (hq : h q < 0) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 4) :
    h (P.chart.symm (EuclideanSpace.single 0 u₀)) < 0 := by
  have hη := P.radius_pos
  set e := P.chart
  set v := chartVelocity e H.field
  set g : Space → ℝ := h ∘ e.symm
  set k : ℝ → ℝ := fun u => g (EuclideanSpace.single 0 u) with hk
  have htube : ∀ u ∈ Icc (0 : ℝ) 4, (EuclideanSpace.single 0 u : Space) ∈ cancellingTube P.radius :=
    fun u hu => P.single_mem_tube ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hgd : ∀ u ∈ Icc (0 : ℝ) 4, DifferentiableAt ℝ g (EuclideanSpace.single 0 u) := fun u hu =>
    (contMDiffAt_iff_contDiffAt.1 (hh.contMDiff.contMDiffAt.comp _
      (contMDiffAt_symm_of_mem_maximalAtlas P.mem_atlas
        (P.tube_subset (htube u hu))))).differentiableAt (by simp)
  have hkd : ∀ u ∈ Icc (0 : ℝ) 4, HasDerivAt k
      (fderiv ℝ g (EuclideanSpace.single 0 u) (EuclideanSpace.single 0 1)) u := fun u hu => by
    have h1 : HasDerivAt (fun s : ℝ => (EuclideanSpace.single 0 s : Space))
        (EuclideanSpace.single 0 1) u := by
      simpa [smul_single_one] using
        (hasDerivAt_id u).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    exact (hgd u hu).hasFDerivAt.comp_hasDerivAt u h1
  -- at a zero the derivative along the axis times the axial velocity is the rate along the field
  have hsign : ∀ u ∈ Icc (0 : ℝ) 4, k u = 0 →
      0 < fderiv ℝ g (EuclideanSpace.single 0 u) (EuclideanSpace.single 0 1) *
        v (EuclideanSpace.single 0 u) 0 := by
    intro u hu hku
    set y : Space := EuclideanSpace.single 0 u
    have hy : y ∈ e.target := P.tube_subset (htube u hu)
    have hx : H.flow 0 (e.symm y) ∈ e.source := by
      rw [H.isFlow.map_zero]; exact e.map_target hy
    have h1 := H.isFlow.hasDerivAt_chart P.mem_atlas hx
    rw [H.isFlow.map_zero, e.right_inv hy] at h1
    have h2 := (hgd u hu).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
      (by rw [H.isFlow.map_zero, e.right_inv hy])
    have hev : (g ∘ fun r => e (H.flow r (e.symm y))) =ᶠ[𝓝 0]
        fun r => h (H.flow r (e.symm y)) := by
      filter_upwards [((H.isFlow.continuous.comp (continuous_id.prodMk
        continuous_const)).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
          (e.open_source.mem_nhds hx)] with r hr
      exact congrArg h (e.left_inv hr)
    have h3 := (h2.congr_of_eventuallyEq hev.symm).unique
      (H.isFlow.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) (e.symm y) 0)
    have hvy : chartVelocity P.chart H.field y =
        (v y 0) • (EuclideanSpace.single 0 1 : Space) := by
      have := smul_single_add_perp (v y)
      rw [P.perp_chartVelocity_single hu, add_zero] at this
      exact this.symm
    rw [H.isFlow.map_zero, hvy, map_smul, smul_eq_mul] at h3
    rw [mul_comm, h3]
    exact hh.pos _ hku
  have hsrc : e.symm (EuclideanSpace.single 0 (0 : ℝ)) = p :=
    (congrArg e.symm (by ext l; simp : (EuclideanSpace.single 0 (0 : ℝ) : Space) = 0)).trans
      P.symm_source
  have hk0 : k 0 < 0 := by simpa [hk, g, hsrc] using hp
  have hk4 : k 4 < 0 := by simpa [hk, g, e, P.symm_saddle] using hq
  have hv : ∀ u ∈ Ioo (0 : ℝ) 4, v (EuclideanSpace.single 0 u) 0 ≠ 0 := by
    intro u hu hv0
    set y : Space := EuclideanSpace.single 0 u
    have hy : y ∈ e.target := P.tube_subset (htube u (Ioo_subset_Icc_self hu))
    have hvy : v y = 0 := by
      have := smul_single_add_perp (v y)
      rw [P.perp_chartVelocity_single (Ioo_subset_Icc_self hu), hv0] at this
      simpa using this.symm
    have h0 : H.field (e.symm y) = 0 :=
      ((mdifferentiable_chart P.mem_atlas).mfderiv_bijective (e.map_target hy)).1
        (hvy.trans (map_zero _).symm)
    have hinj : ∀ c ∈ Icc (0 : ℝ) 4, e.symm y = e.symm (EuclideanSpace.single 0 c) → u = c :=
      fun c hc heq => by
        simpa [y] using congrArg (fun z : Space => z 0)
          (e.symm.injOn hy (P.tube_subset (htube c hc)) heq)
    rcases P.eq_or_eq_of_field_eq_zero (htube u (Ioo_subset_Icc_self hu)) h0 with h | h
    · exact hu.1.ne' (hinj 0 (by norm_num) (h.trans hsrc.symm))
    · exact hu.2.ne (hinj 4 (by norm_num) (h.trans P.symm_saddle.symm))
  have hvc : ContinuousOn (fun u => v (EuclideanSpace.single 0 u) 0) (Ioo (0 : ℝ) 4) :=
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp_continuousOn
      ((continuousOn_chartVelocity P.mem_atlas H.contMDiff_field).comp
        continuous_single_zero.continuousOn fun u hu =>
          P.tube_subset (htube u (Ioo_subset_Icc_self hu)))
  have hkc : ContinuousOn k (Icc 0 4) := fun u hu => (hkd u hu).continuousAt.continuousWithinAt
  by_contra hge
  set Z : Set ℝ := {u | u ∈ Icc (0 : ℝ) 4 ∧ k u = 0}
  have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hkc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) fun u hu => hu.1
  obtain ⟨z, hz, hkz⟩ := intermediate_value_Icc hu₀.1 (hkc.mono (Icc_subset_Icc le_rfl hu₀.2))
    ⟨hk0.le, not_lt.1 hge⟩
  have hZne : Z.Nonempty := ⟨z, Icc_subset_Icc le_rfl hu₀.2 hz, hkz⟩
  have hZo : ∀ u ∈ Z, u ∈ Ioo (0 : ℝ) 4 := fun u hu =>
    ⟨lt_of_le_of_ne hu.1.1 fun h => hk0.ne (h ▸ hu.2),
      lt_of_le_of_ne hu.1.2 fun h => hk4.ne (h ▸ hu.2)⟩
  have hconst : (∀ u ∈ Ioo (0 : ℝ) 4, 0 < v (EuclideanSpace.single 0 u) 0) ∨
      ∀ u ∈ Ioo (0 : ℝ) 4, v (EuclideanSpace.single 0 u) 0 < 0 := by
    by_contra! ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩
    obtain ⟨c, hc, hc0⟩ := isPreconnected_Ioo.intermediate_value ha hb hvc ⟨ha', hb'⟩
    exact hv c hc hc0
  rcases hconst with hpos | hneg
  · obtain ⟨m, hm, hmax⟩ := hZ.exists_isGreatest hZne
    have hd := (mul_pos_iff_of_pos_right (hpos m (hZo m hm))).1 (hsign m hm.1 hm.2)
    obtain ⟨r, hr, hkr⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsGT (hZo m hm).2)).and
      (((hasDerivAt_iff_tendsto_slope.1 (hkd m hm.1)).mono_left
        (nhdsWithin_mono m fun _ hx => ne_of_gt hx)).eventually (eventually_gt_nhds hd))).exists
    rw [slope_def_field, hm.2, sub_zero, div_pos_iff_of_pos_right (sub_pos.2 hr.1)] at hkr
    have hr0 : 0 ≤ r := hm.1.1.trans hr.1.le
    obtain ⟨c, hc, hkc0⟩ := intermediate_value_Icc' hr.2.le
      (hkc.mono (Icc_subset_Icc hr0 le_rfl)) ⟨hk4.le, hkr.le⟩
    exact (hr.1.trans_le hc.1).not_ge (hmax ⟨⟨hr0.trans hc.1, hc.2⟩, hkc0⟩)
  · obtain ⟨m, hm, hmin⟩ := hZ.exists_isLeast hZne
    have hd := (mul_pos_iff.1 (hsign m hm.1 hm.2)).resolve_left
      fun h => (hneg m (hZo m hm)).not_gt h.2
    obtain ⟨r, hr, hkr⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsLT (hZo m hm).1)).and
      (eventually_nhdsLT_lt_of_hasDerivAt (hkd m hm.1).neg (neg_pos.2 hd.1))).exists
    simp only [Pi.neg_apply, hm.2, neg_zero, neg_lt_zero] at hkr
    have hr4 : r ≤ 4 := hr.2.le.trans hm.1.2
    obtain ⟨c, hc, hkc0⟩ := intermediate_value_Icc hr.1.le
      (hkc.mono (Icc_subset_Icc le_rfl hr4)) ⟨hk0.le, hkr.le⟩
    exact (hc.2.trans_lt hr.2).not_ge (hmin ⟨⟨hc.1, hc.2.trans hr4⟩, hkc0⟩)

include P in
/-- Some thinner tube lies below a cut having the source and the saddle below. -/
theorem exists_shrink_neg (hh : IsFlowCut H.field h) (hp : h p < 0) (hq : h q < 0) :
    ∃ P' : CancellingChart H p q p',
      P'.chart.symm '' cancellingTube P'.radius ⊆ {x | h x < 0} := by
  set e := P.chart
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' {x | h x < 0}) :=
    e.isOpen_inter_preimage_symm (isOpen_lt hh.contMDiff.continuous continuous_const)
  have hs : (fun u : ℝ => (EuclideanSpace.single 0 u : Space)) '' Icc 0 4 ⊆
      e.target ∩ e.symm ⁻¹' {x | h x < 0} := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨P.tube_subset (P.single_mem_tube
      ⟨by linarith [hu.1, P.radius_pos], by linarith [hu.2, P.radius_pos]⟩),
      P.segment_neg hh hp hq hu⟩
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_Icc.image continuous_single_zero).exists_thickening_subset_open hW hs
  have hη : 0 < min P.radius (δ / 3) := lt_min P.radius_pos (by positivity)
  refine ⟨P.shrink hη (min_le_left _ _), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  refine (hsub (mem_thickening_iff.2 ⟨_, mem_image_of_mem _
    (show max 0 (min 4 (y 0)) ∈ Icc (0 : ℝ) 4 from
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩), ?_⟩)).2
  have hy0 : |y 0 - max 0 (min 4 (y 0))| ≤ min P.radius (δ / 3) := by
    have h1 : -min P.radius (δ / 3) ≤ y 0 := hy.1.1
    have h2 : y 0 ≤ 4 + min P.radius (δ / 3) := hy.1.2
    rw [abs_le]
    constructor
    · rcases le_total 0 (min 4 (y 0)) with hc | hc
      · rw [max_eq_right hc]; linarith [min_le_right 4 (y 0)]
      · rw [max_eq_left hc]; linarith
    · rcases le_total (y 0) 4 with hd | hd
      · rw [min_eq_right hd]; linarith [le_max_right 0 (y 0)]
      · rw [min_eq_left hd, max_eq_right (by norm_num : (0 : ℝ) ≤ 4)]; linarith
  have he : y - EuclideanSpace.single 0 (max 0 (min 4 (y 0))) =
      EuclideanSpace.single 0 (y 0 - max 0 (min 4 (y 0))) + perp y := by
    have := smul_single_add_perp y
    rw [smul_single_one] at this
    ext l
    have := congrArg (fun z : Space => z l) this
    fin_cases l <;> simp at this ⊢ <;> linarith
  rw [dist_eq_norm, he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [PiLp.norm_single, Real.norm_eq_abs]
  have h3 : ‖perp y‖ ≤ min P.radius (δ / 3) := hy.2
  linarith [min_le_right P.radius (δ / 3)]

end CancellingChart

namespace LinearZeroFlow

/-- A saddle between sources can be cancelled keeping a cut. -/
theorem cancelKeeps_isCutBy (h : M.carrier → ℝ) :
    CancelKeeps (M := M) fun H => H.IsCutBy h := by
  classical
  intro H p p' q x y hH hc hp hp' hne hq h₁ h₂ h₃ h₄
  obtain ⟨P₀⟩ := exists_cancellingChart hp hp' hne hq h₁ h₂ h₃ h₄
  obtain ⟨P, hP⟩ := P₀.exists_shrink_neg hc.cut ((hc.neg_iff 0 p hp).2 zero_le_one)
    ((hc.neg_iff 1 q hq).2 le_rfl)
  obtain ⟨H', hH', heq, e0, e1, e2⟩ := P.exists_cancel hp hq hp' hne hH
  refine ⟨H', hH', ⟨⟨hc.cut.contMDiff, fun z hz => ?_⟩, fun i z hz => hc.neg_iff i z ?_⟩,
    by rw [e0, Finset.card_erase_add_one hp], by rw [e1, Finset.card_erase_add_one hq],
    by rw [e2 2 le_rfl], by rw [e2 3 (by omega)]⟩
  · rw [heq fun hmem => (hP hmem).ne hz]
    exact hc.cut.pos z hz
  · rcases i with _ | _ | i
    · rw [e0] at hz; exact Finset.mem_of_mem_erase hz
    · rw [e1] at hz; exact Finset.mem_of_mem_erase hz
    · rwa [e2 _ (by omega)] at hz

/-- A cut of a flow, with the sign changed, is one of the reversed flow. -/
theorem IsCutBy.reverse {H : LinearZeroFlow M} {h : M.carrier → ℝ} (hc : H.IsCutBy h) :
    H.reverse.IsCutBy fun x => -h x := by
  refine ⟨⟨hc.cut.contMDiff.neg, fun x hx => ?_⟩, fun i p hp => ?_⟩
  · have e : differential (𝓡 3) 𝓘(ℝ, ℝ) (fun x => -h x) x (-H.field x) =
        differential (𝓡 3) 𝓘(ℝ, ℝ) h x (H.field x) := by
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (-H.field x))
        (mfderiv_neg (I := 𝓡 3) (f := h) (x := x))).trans ((congrArg Neg.neg
          (map_neg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x) (H.field x))).trans (neg_neg _))
    exact e ▸ hc.cut.pos x (neg_eq_zero.1 hx)
  · have hi := H.reverse.le_three_of_mem_zeros hp
    rw [reverse_zeros H hi] at hp
    have h0 := hc.cut.ne_zero_of_field_eq_zero (LinearZeroFlow.field_eq_zero hp)
    rw [neg_lt_zero]
    have h1 := hc.neg_iff _ p hp
    refine ⟨fun hpos => ?_, fun h' => ?_⟩
    · by_contra h'
      exact hpos.asymm (h1.2 (by omega))
    · exact lt_of_le_of_ne (not_lt.1 fun hneg => absurd (h1.1 hneg) (by omega)) h0.symm

/-- A flow with a cut becomes one with one source and one sink, the same cut and the same
genus. -/
theorem IsCutBy.exists_heegaardFlow [ConnectedSpace M.carrier] {H : LinearZeroFlow M}
    {h : M.carrier → ℝ} (hc : H.IsCutBy h) (hH : H.HasBranchesToExtrema) :
    ∃ H' : HeegaardFlow M, H'.toLinearZeroFlow.IsCutBy h ∧
      H'.toLinearZeroFlow.genus = H.genus := by
  refine exists_heegaardFlow_of_cancelKeeps (cancelKeeps_isCutBy h)
    (cancelKeeps_isCutBy (M := M.reverse) fun x => -h x) (fun _ h₁ => h₁.reverse)
    (fun H₁ h₁ => ?_) H hH hc
  have h₂ := h₁.reverse
  simp only [neg_neg] at h₂
  exact ⟨h₂.cut, h₂.neg_iff⟩

end LinearZeroFlow

end Canon

end
