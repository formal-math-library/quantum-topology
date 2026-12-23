import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.RadialCrossing

/-!
# Each ray meets a crossed leaf once

When the rays from the origin cross a placed leaf towards the pole, each meets it once, as the
side function rises through zero there, and some ray misses it, the rays to nearby points of the
twin for instance. A turn about the origin keeps the situation.

## Main results

* `Canon.BridgeSphere.IsRadiallyCrossed.injOn_direction`;
* `Canon.BridgeSphere.IsRadiallyCrossed.exists_direction_notMem`;
* `Canon.BridgeSphere.IsRadiallyCrossed.trans_turn`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Knot} {down : Bool} {φ : AmbientIsotopy} {σ m : E} {D : Set E} {o : ℝ}
  {Z : E → ℝ}

/-- A radial step towards the pole of a direction moves beyond each level that the point is
beyond or on. -/
lemma mem_beyondLevel_of_step {y : E} (hy : y ≠ 0) {c t : ℝ} (hc : c ≤ sign down * ‖y‖ ^ 2)
    (ht : 0 < t) (ht2 : 0 < 1 + sign down * t) :
    (1 + sign down * t) • y ∈ beyondLevel down c := by
  show c < sign down * ‖(1 + sign down * t) • y‖ ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have key : sign down * ((1 + sign down * t) ^ 2 - 1) = t * (2 + sign down * t) := by
    linear_combination (2 * t + sign down * t ^ 2) * sign_mul_self down
  nlinarith [mul_pos (mul_pos ht (show 0 < 2 + sign down * t by linarith))
    (pow_pos (norm_pos_iff.2 hy) 2)]

namespace IsRadiallyCrossed

variable (hr : IsRadiallyCrossed M down φ σ D o Z)

include hr

/-- Near each point of the closed leaf the function of the sphere rises towards the pole along
the rays, so two of its zeros there on one ray coincide. -/
lemma exists_ball {x : E} (hx : x ∈ closure D) :
    ∃ ρ > 0, ∀ (y : E) (k k' : ℝ), 0 < sign down * (k' - k) → 0 < k → 0 < k' →
      k • y ∈ Metric.ball (φ.toFun 1 x) ρ → k' • y ∈ Metric.ball (φ.toFun 1 x) ρ →
      o * insideFun φ (k • y) < o * insideFun φ (k' • y) := by
  have hF : ContDiff ℝ ∞ fun y => -(o * insideFun φ y) :=
    (contDiff_const.mul (contDiff_insideFun φ)).neg
  have hder : ∀ y v, fderiv ℝ (fun y => -(o * insideFun φ y)) y v =
      -(o * fderiv ℝ (insideFun φ) y v) := fun y v => by
    rw [fderiv_fun_neg, fderiv_const_mul ((contDiff_insideFun φ).differentiable (by simp) y)]
    rfl
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((continuous_const.mul (continuous_const.mul (((contDiff_insideFun φ).continuous_fderiv
      (by simp)).clm_apply continuous_id)) : Continuous fun y =>
        sign down * (o * fderiv ℝ (insideFun φ) y y)).continuousAt).eventually
      (lt_mem_nhds (hr.crossing x hx)))
  refine ⟨ρ, hρ, fun y k k' hlt hk hk' hy hy' => ?_⟩
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (k + τ * (k' - k)) • y ∈ Metric.ball (φ.toFun 1 x) ρ := by
    intro τ hτ
    convert (convex_ball _ _) hy hy' (sub_nonneg.2 hτ.2) hτ.1 (by ring) using 1
    module
  have := lt_along_radial_segment hF hlt (fun τ hτ => by
      rw [hder, mul_neg, neg_lt_zero]; exact hball _ (hseg τ hτ))
    fun τ hτ => by
      rcases le_total k k' with h | h <;> nlinarith [hτ.1, hτ.2]
  simpa using this

omit hr in
/-- The function of the sphere vanishes at the placed points of the sphere. -/
lemma insideFun_toFun {x : E} (hx : ‖x‖ = 1) : insideFun φ (φ.toFun 1 x) = 0 :=
  (insideFun_eq_zero_iff φ).2 ⟨x, by simpa using hx, rfl⟩

/-- Just before a point of the leaf the side function is negative. -/
lemma eventually_neg (hl : IsLeaf (directedHeight down φ) σ m D) {x : E} (hx : x ∈ D) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Z ((1 - sign down * t) • φ.toFun 1 x) < 0 := by
  obtain ⟨ρ, hρ, hmono⟩ := hr.exists_ball (subset_closure hx)
  have hc : Continuous fun t : ℝ => (1 - sign down * t) • φ.toFun 1 x := by fun_prop
  have hev := (hc.continuousAt (x := 0)).eventually
    (show ∀ᶠ z in 𝓝 ((1 - sign down * 0) • φ.toFun 1 x), z ∈ Metric.ball (φ.toFun 1 x) ρ ∧
        (o * insideFun φ z < 0 → Z z < 0) by
      rw [mul_zero, sub_zero, one_smul]
      exact (Filter.eventually_of_mem (Metric.ball_mem_nhds _ hρ) fun _ h => h).and
        ((hr.eventually_sign _ ⟨x, hx, rfl⟩).mono fun z hz => hz.2.2))
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 - sign down * t :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually
      (lt_mem_nhds (by simp))
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, hpos.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ⟨htb, hts⟩ ht1 (ht0 : 0 < t)
  refine hts ?_
  have := hmono (φ.toFun 1 x) (1 - sign down * t) 1 (by
      rw [sub_sub_cancel, ← mul_assoc, sign_mul_self, one_mul]; exact ht0)
    ht1 one_pos htb (by simpa using hρ)
  rwa [one_smul, insideFun_toFun (hl.of_mem hx).1, mul_zero] at this

/-- Just after a point of the closed leaf the side function is positive. -/
lemma eventually_pos (hne : ∀ x, ‖x‖ = 1 → φ.toFun 1 x ≠ 0)
    (hl : IsLeaf (directedHeight down φ) σ m D) {x : E} (hx : x ∈ closure D) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Z ((1 + sign down * t) • φ.toFun 1 x) := by
  set y := φ.toFun 1 x
  set c := directedHeight down φ σ
  have hgc : Continuous (directedHeight down φ) :=
    (contDiff_const.mul (contDiff_radialHeight φ)).continuous
  obtain ⟨hx1, hxc⟩ := hl.mem_closure_imp hgc hx
  have hyc : c ≤ sign down * ‖y‖ ^ 2 := by
    rcases hxc with hD | he
    exacts [(hl.of_mem hD).2.le, he.ge]
  obtain ⟨ρ, hρ, hmono⟩ := hr.exists_ball hx
  have hc : Continuous fun t : ℝ => (1 + sign down * t) • y := by fun_prop
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), (1 + sign down * t) • y ∈ Metric.ball y (ρ / 2) ∧
      |t| < 1 / 2 := by
    refine (hc.continuousAt.eventually_mem ?_).and
      (continuous_abs.continuousAt.eventually (gt_mem_nhds (by norm_num)))
    simpa using Metric.ball_mem_nhds y (half_pos hρ)
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with t ⟨htb, ht'⟩ (ht0 : 0 < t)
  have hpos : ∀ τ ∈ Icc 0 t, 0 < 1 + sign down * τ := fun τ hτ => by
    have := abs_lt.1 ht'
    cases down <;> simp [sign] <;> linarith [hτ.1, hτ.2]
  set z := (1 + sign down * t) • y with hz
  have hzU : z ∈ beyondLevel down c :=
    mem_beyondLevel_of_step (hne x hx1) hyc ht0 (hpos t ⟨ht0.le, le_rfl⟩)
  have hzF : 0 < o * insideFun φ z := by
    have := hmono y 1 (1 + sign down * t) (by
        rw [add_sub_cancel_left, ← mul_assoc, sign_mul_self, one_mul]; exact ht0) one_pos
      (hpos t ⟨ht0.le, le_rfl⟩) (by rw [one_smul]; exact Metric.mem_ball_self hρ)
      (Metric.ball_subset_ball (by linarith) htb)
    rwa [one_smul, insideFun_toFun hx1, mul_zero] at this
  -- a ball about `z` on the positive side, and a point of the leaf just below it
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff_ball.1
    ((Filter.eventually_of_mem ((isOpen_beyondLevel down c).mem_nhds hzU) fun _ h => h).and
      ((continuous_const.mul (contDiff_insideFun φ).continuous).continuousAt.eventually
        (lt_mem_nhds hzF)))
  have hnear : ∀ᶠ x' in 𝓝 x, (1 + sign down * t) • φ.toFun 1 x' ∈ Metric.ball z η ∧
      (1 + sign down * t) • φ.toFun 1 x' ∈ Metric.ball y ρ ∧
      φ.toFun 1 x' ∈ Metric.ball y ρ := by
    have h1 : ContinuousAt (fun x' => (1 + sign down * t) • φ.toFun 1 x') x :=
      ((φ.smooth_at 1).continuous.const_smul (1 + sign down * t) :).continuousAt
    exact (h1.eventually_mem (Metric.ball_mem_nhds _ hη)).and
      ((h1.eventually_mem (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by linarith) htb))).and
          ((φ.smooth_at 1).continuous.continuousAt.eventually_mem (Metric.ball_mem_nhds _ hρ)))
  obtain ⟨x', ⟨hpz, hpy, hpb⟩, hx'⟩ := mem_closure_iff_nhds.1 hx _ hnear
  set p := φ.toFun 1 x'
  have hp0 : p ≠ 0 := hne x' (hl.of_mem hx').1
  set T := (fun τ : ℝ => (1 + sign down * τ) • p) '' Ioc 0 t
  set N := Metric.ball z η
  have hTU : ∀ v ∈ T ∪ N, v ∈ beyondLevel down c ∧ 0 < o * insideFun φ v := by
    rintro v (⟨τ, hτ, rfl⟩ | hv)
    · have hτ' := hpos τ ⟨hτ.1.le, hτ.2⟩
      refine ⟨mem_beyondLevel_of_step hp0 (hl.of_mem hx').2.le hτ.1 hτ', ?_⟩
      have hseg : (1 + sign down * τ) • p ∈ Metric.ball y ρ := by
        convert (convex_ball y ρ) hpb hpy (a := 1 - τ / t) (b := τ / t)
          (sub_nonneg.2 ((div_le_one ht0).2 hτ.2)) (div_nonneg hτ.1.le ht0.le) (by ring) using 1
        rw [smul_smul, ← add_smul]
        congr 1
        field_simp
        ring
      have := hmono p 1 (1 + sign down * τ) (by
          rw [add_sub_cancel_left, ← mul_assoc, sign_mul_self, one_mul]; exact hτ.1) one_pos hτ'
        (by simpa using hpb) hseg
      rwa [one_smul, insideFun_toFun (hl.of_mem hx').1, mul_zero] at this
    · exact hηball v hv
  have hTN : IsPreconnected (T ∪ N) :=
    IsPreconnected.union _ ⟨t, ⟨ht0, le_rfl⟩, rfl⟩ hpz (isPreconnected_Ioc.image _ (by fun_prop))
      (convex_ball z η).isPreconnected
  have hnz : ∀ v ∈ T ∪ N, Z v ≠ 0 := fun v hv e => by
    obtain ⟨d, hd, rfl⟩ := (hr.eq_zero_iff v (hTU v hv).1).1 e
    have := (hTU _ hv).2
    rw [insideFun_toFun (hl.of_mem hd).1, mul_zero] at this
    exact lt_irrefl _ this
  have hcp : Continuous fun τ : ℝ => (1 + sign down * τ) • p := by fun_prop
  obtain ⟨τ, hτs, hτ⟩ : ∃ τ, (0 < o * insideFun φ ((1 + sign down * τ) • p) →
      0 < Z ((1 + sign down * τ) • p)) ∧ τ ∈ Ioc 0 t := by
    have := (hcp.continuousAt (x := 0)).eventually
      (show ∀ᶠ v in 𝓝 ((1 + sign down * 0) • p), 0 < o * insideFun φ v → 0 < Z v by
        rw [mul_zero, add_zero, one_smul]
        exact (hr.eventually_sign p ⟨x', hx', rfl⟩).mono fun v hv => hv.1.2)
    exact ((this.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT ht0)).exists
  exact pos_of_isPreconnected hTN (hr.continuousOn.mono fun v hv => (hTU v hv).1) hnz
    (Or.inl ⟨τ, hτ, rfl⟩) (Or.inr (Metric.mem_ball_self hη))
    (hτs (hTU _ (Or.inl ⟨τ, hτ, rfl⟩)).2)

/-- Each ray from the origin meets the closed leaf at most once. -/
theorem injOn_direction (hne : ∀ x, ‖x‖ = 1 → φ.toFun 1 x ≠ 0)
    (hl : IsLeaf (directedHeight down φ) σ m D) :
    InjOn (fun x => ‖φ.toFun 1 x‖⁻¹ • φ.toFun 1 x) (closure D) := by
  have hgc : Continuous (directedHeight down φ) :=
    (contDiff_const.mul (contDiff_radialHeight φ)).continuous
  have hpos : ∀ {x}, x ∈ closure D → 0 < ‖φ.toFun 1 x‖ := fun hx =>
    norm_pos_iff.2 (hne _ (hl.mem_closure_imp hgc hx).1)
  intro x hx x' hx' he
  simp only at he
  wlog hle : 0 ≤ sign down * (‖φ.toFun 1 x'‖ - ‖φ.toFun 1 x‖) generalizing x x'
  · exact (this hx' hx he.symm (by linarith [not_le.1 hle])).symm
  set y := φ.toFun 1 x
  set y' := φ.toFun 1 x'
  set τ₁ := sign down * (‖y'‖ / ‖y‖ - 1) with hτ₁
  have hy' : y' = (1 + sign down * τ₁) • y := by
    rw [hτ₁, ← mul_assoc, sign_mul_self, one_mul, add_sub_cancel, div_eq_mul_inv,
      ← smul_smul, he, smul_smul, mul_inv_cancel₀ (hpos hx').ne', one_smul]
  rcases hle.eq_or_lt with h0 | h0
  · refine φ.injective_at 1 ?_
    have e : ‖y'‖ = ‖y‖ :=
      sub_eq_zero.1 ((mul_eq_zero.1 h0.symm).resolve_left (by cases down <;> simp [sign]))
    show y = y'
    rw [hy', hτ₁, e, div_self (hpos hx).ne']
    simp
  exfalso
  have hτ₁0 : 0 < τ₁ := by
    rw [hτ₁, div_sub_one (hpos hx).ne', mul_div_assoc']
    exact div_pos h0 (hpos hx)
  have hpos1 : 0 < 1 + sign down * τ₁ := by
    rw [hτ₁, ← mul_assoc, sign_mul_self, one_mul, add_sub_cancel]
    exact div_pos (hpos hx') (hpos hx)
  have hposI : ∀ τ ∈ Icc 0 τ₁, 0 < 1 + sign down * τ := fun τ hτ => by
    cases down <;> simp [sign] at hpos1 ⊢ <;> linarith [hτ.1, hτ.2]
  have hyc : directedHeight down φ σ ≤ sign down * ‖y‖ ^ 2 := by
    rcases (hl.mem_closure_imp hgc hx).2 with hD | e
    exacts [(hl.of_mem hD).2.le, e.ge]
  set k : ℝ → ℝ := fun τ => Z ((1 + sign down * τ) • y)
  have hU : ∀ τ ∈ Ioc 0 τ₁,
      (1 + sign down * τ) • y ∈ beyondLevel down (directedHeight down φ σ) := fun τ hτ =>
    mem_beyondLevel_of_step (norm_pos_iff.1 (hpos hx)) hyc hτ.1 (hposI τ ⟨hτ.1.le, hτ.2⟩)
  obtain ⟨δ, hδk, hδ⟩ : ∃ δ, 0 < k δ ∧ δ ∈ Ioc 0 τ₁ :=
    ((hr.eventually_pos hne hl hx).and (Ioc_mem_nhdsGT hτ₁0)).exists
  have hkc : ContinuousOn k (Icc δ τ₁) :=
    hr.continuousOn.comp ((by fun_prop : Continuous fun τ : ℝ =>
      (1 + sign down * τ) • y).continuousOn) fun τ hτ => hU τ ⟨hδ.1.trans_le hτ.1, hτ.2⟩
  have hk1 : k τ₁ = 0 := by
    show Z _ = 0
    rw [← hy']
    have hb : y' ∈ beyondLevel down (directedHeight down φ σ) := hy' ▸ hU τ₁ ⟨hτ₁0, le_rfl⟩
    refine (hr.eq_zero_iff y' hb).2 ⟨x', ((hl.mem_closure_imp hgc hx').2).resolve_right
      fun e => ?_, rfl⟩
    have : directedHeight down φ σ < directedHeight down φ x' := hb
    exact this.ne' e
  obtain ⟨τ₀, hτ₀, hmin⟩ := ((isCompact_Icc (a := δ) (b := τ₁)).of_isClosed_subset
    (hkc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left).exists_isLeast ⟨τ₁, ⟨hδ.2, le_rfl⟩, hk1⟩
  have hτ₀δ : δ < τ₀ := hτ₀.1.1.lt_of_ne fun e => hδk.ne' (e ▸ hτ₀.2)
  have hτ₀pos : 0 < 1 + sign down * τ₀ := hposI τ₀ ⟨hδ.1.le.trans hτ₀.1.1, hτ₀.1.2⟩
  obtain ⟨d, hd, hdy⟩ := (hr.eq_zero_iff _ (hU τ₀ ⟨hδ.1.trans_le hτ₀.1.1, hτ₀.1.2⟩)).1 hτ₀.2
  have hneg : ∀ᶠ e in 𝓝[>] (0 : ℝ), k (τ₀ - e) < 0 := by
    have ht : Tendsto (fun e => e / (1 + sign down * τ₀)) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.div_const _).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with e he0
      exact div_pos he0 hτ₀pos
    filter_upwards [ht.eventually (hr.eventually_neg hl hd)] with e he0
    rw [hdy, smul_smul] at he0
    show Z _ < 0
    convert he0 using 3
    field_simp
    ring
  obtain ⟨e, he0, heI⟩ := (hneg.and (Ioo_mem_nhdsGT (sub_pos.2 hτ₀δ))).exists
  have hcm := hkc.mono (Icc_subset_Icc le_rfl
    ((sub_le_self τ₀ heI.1.le).trans hτ₀.1.2) : Icc δ (τ₀ - e) ⊆ Icc δ τ₁)
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (by linarith [heI.2]) hcm ⟨he0.le, hδk.le⟩
  have := hmin ⟨⟨hz.1, hz.2.trans ((sub_le_self τ₀ heI.1.le).trans hτ₀.1.2)⟩, hz0⟩
  linarith [hz.2, heI.1]

/-- Some ray from the origin misses the closed leaf. -/
theorem exists_direction_notMem (hne : ∀ x, ‖x‖ = 1 → φ.toFun 1 x ≠ 0)
    (hl : IsLeaf (directedHeight down φ) σ m D) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ x ∈ closure D, ‖φ.toFun 1 x‖⁻¹ • φ.toFun 1 x ≠ v := by
  obtain ⟨y, hyD, -, -, hyσ⟩ := hl.twin
  obtain ⟨ρ, hρ, hmono⟩ := hr.exists_ball hl.mem_closure
  set f : E → E := fun x => ‖φ.toFun 1 x‖⁻¹ • φ.toFun 1 x with hf
  have hgc : Continuous (directedHeight down φ) :=
    (contDiff_const.mul (contDiff_radialHeight φ)).continuous
  have hfc : ∀ {x : E}, ‖x‖ = 1 → ContinuousAt f x := fun hx =>
    ((φ.smooth_at 1).continuous.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 (hne _ hx))).smul
      (φ.smooth_at 1).continuous.continuousAt
  set Far := closure D ∩ φ.toFun 1 ⁻¹' (Metric.ball (φ.toFun 1 σ) ρ)ᶜ
  have hFar : IsCompact (f '' Far) :=
    (hl.isCompact_closure.inter_right (Metric.isOpen_ball.isClosed_compl.preimage
      (φ.smooth_at 1).continuous)).image_of_continuousOn fun x hx =>
        (hfc (hl.mem_closure_imp hgc hx.1).1).continuousWithinAt
  have hσ : f σ ∉ f '' Far := by
    rintro ⟨x, hx, he⟩
    rw [hr.injOn_direction hne hl hx.1 hl.mem_closure he] at hx
    exact hx.2 (Metric.mem_ball_self hρ)
  obtain ⟨x, ⟨hxf, hxb⟩, hxT⟩ := mem_closure_iff_nhds.1 hyσ _
    (inter_mem ((hfc hl.norm_saddle).preimage_mem_nhds (hFar.isClosed.isOpen_compl.mem_nhds hσ))
      ((φ.smooth_at 1).continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hρ)))
  obtain ⟨hx1, hxc⟩ := connectedComponentIn_subset _ _ hxT
  refine ⟨f x, norm_smul_inv_norm (𝕜 := ℝ) (hne x hx1), fun x' hx' he => ?_⟩
  have hx'1 := (hl.mem_closure_imp hgc hx').1
  by_cases hb : φ.toFun 1 x' ∈ Metric.ball (φ.toFun 1 σ) ρ
  · have hu : ∀ z, ‖z‖ = 1 → ‖φ.toFun 1 z‖ • f z = φ.toFun 1 z := fun z hz => by
      simp [hf, smul_smul, norm_ne_zero_iff.2 (hne z hz)]
    have hp : ∀ {z}, ‖z‖ = 1 → 0 < ‖φ.toFun 1 z‖ := fun hz => norm_pos_iff.2 (hne _ hz)
    have he' : f x' = f x := he
    rcases lt_trichotomy (sign down * (‖φ.toFun 1 x'‖ - ‖φ.toFun 1 x‖)) 0 with h | h | h
    · have := hmono (f x) ‖φ.toFun 1 x'‖ ‖φ.toFun 1 x‖ (by linarith) (hp hx'1) (hp hx1)
        (by rwa [← he', hu x' hx'1]) (by rwa [hu x hx1])
      rw [hu x hx1, ← he', hu x' hx'1, insideFun_toFun hx1, insideFun_toFun hx'1] at this
      exact lt_irrefl _ this
    · have e : φ.toFun 1 x' = φ.toFun 1 x := by
        rw [← hu x hx1, ← hu x' hx'1, he', sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left
          (by cases down <;> simp [sign]))]
      have hxx := φ.injective_at 1 e
      rcases (hl.mem_closure_imp hgc hx').2 with hD | hc
      · exact (hl.disjoint_of_notMem hyD).ne_of_mem hxT hD hxx.symm
      · rw [hxx] at hc
        exact hxc.ne' hc
    · have := hmono (f x) ‖φ.toFun 1 x‖ ‖φ.toFun 1 x'‖ h (hp hx1) (hp hx'1)
        (by rwa [hu x hx1]) (by rwa [← he', hu x' hx'1])
      rw [hu x hx1, ← he', hu x' hx'1, insideFun_toFun hx1, insideFun_toFun hx'1] at this
      exact lt_irrefl _ this
  · exact hxf ⟨x', ⟨hx', hb⟩, he⟩

/-- A turn about the origin keeps a leaf crossed by the rays. -/
theorem trans_turn (R : AmbientIsotopy) (hRn : ∀ t x, ‖R.toFun t x‖ = ‖x‖)
    (hRh : ∀ (r : ℝ) x, R.toFun 1 (r • x) = r • R.toFun 1 x) :
    IsRadiallyCrossed M down (φ.trans R) σ D o (Z ∘ R.invFun 1) := by
  have hto : ∀ x, (φ.trans R).toFun 1 x = R.toFun 1 (φ.toFun 1 x) := fun x => rfl
  have hin : insideFun (φ.trans R) = insideFun φ ∘ R.invFun 1 := funext fun y => rfl
  have hrh : directedHeight down (φ.trans R) = directedHeight down φ :=
    funext fun x => by simp [directedHeight, radialHeight, hto, hRn]
  have hinv : ∀ x, ‖R.invFun 1 x‖ = ‖x‖ := fun x => by
    conv_rhs => rw [← R.right_inv 1 x]
    exact (hRn 1 _).symm
  have hinvh : ∀ (r : ℝ) x, R.invFun 1 (r • x) = r • R.invFun 1 x := fun r x => by
    conv_lhs => rw [← R.right_inv 1 x, ← hRh, R.left_inv]
  have himg : ∀ A : Set E, (φ.trans R).toFun 1 '' A = R.invFun 1 ⁻¹' (φ.toFun 1 '' A) := fun A => by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [hto, R.left_inv]⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, by rw [hto, he, R.right_inv]⟩
  refine ⟨hr.sign_sq, ?_, fun y hy => ?_, fun y hy => ?_, fun x hx => ?_, fun t ht => ?_⟩
  · rw [hrh]
    exact hr.continuousOn.comp (R.smooth_inv_at 1).continuous.continuousOn fun y hy => by
      simpa [beyondLevel, hinv] using hy
  · rw [hrh] at hy
    rw [himg]
    exact hr.eq_zero_iff _ (by simpa [beyondLevel, hinv] using hy)
  · rw [himg] at hy
    rw [hin]
    exact (R.smooth_inv_at 1).continuous.continuousAt.eventually (hr.eventually_sign _ hy)
  · set y := φ.toFun 1 x
    have hd : ∀ f : E → ℝ, ContDiff ℝ ∞ f → ∀ p : E,
        HasDerivAt (fun k : ℝ => f (k • p)) (fderiv ℝ f p p) 1 := fun f hf p => by
      simpa [Function.comp_def] using (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const p)
    have e : fderiv ℝ (insideFun (φ.trans R)) (R.toFun 1 y) (R.toFun 1 y) =
        fderiv ℝ (insideFun φ) y y := by
      refine (hd _ (contDiff_insideFun _) _).unique
        ((hd _ (contDiff_insideFun φ) y).congr_of_eventuallyEq (Eventually.of_forall fun k => ?_))
      show insideFun (φ.trans R) (k • R.toFun 1 y) = _
      rw [hin, comp_apply, ← hRh, R.left_inv]
    rw [hto, e]
    exact hr.crossing x hx
  · obtain ⟨h1, h2⟩ := hr.knot t ht
    simp only [hto, hRn, ← hRh]
    refine ⟨h1.mono fun s hs => congrArg (R.toFun 1) hs, h2.mono ?_⟩
    rintro r ⟨z, hz, he⟩
    exact ⟨z, hz, congrArg (R.toFun 1) he⟩

end IsRadiallyCrossed

end Canon.BridgeSphere
