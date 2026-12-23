/-
Thin radial strips about arcs outside a disc.
-/
import Canon.Lemmas.FactorizationHomology.IntervalSqueeze
import Canon.Lemmas.Jordan.CurveIsotopy

/-!
# Radial strips

A strip about an arc outside a disc of a surface is radial if it leaves the rim of the disc along
the rays of a chart at both ends.  Such a strip can be made thin: it then stays in a given
neighbourhood of the arc and is inside the disc exactly before its start and after its end.

## Main definition

* `Published3.Links.QuasiFilling.IsRadialStrip`

## Main results

* `Published3.Links.QuasiFilling.IsRadialStrip.exists_thin`: thin strips.
* `Published3.Links.QuasiFilling.exists_rim_side`: the outside is connected near a point of the rim.
-/

open Set Metric Filter Topology

namespace Published3.Links.QuasiFilling

variable {B : Type*} [TopologicalSpace B] {J : ℂ → B} {S : ℝ × ℝ → B}

/-- A strip about the path `γ` that is radial near the unit circle of the chart `J`. -/
structure IsRadialStrip (J : ℂ → B) (γ : unitInterval → B) (S : ℝ × ℝ → B) : Prop where
  /-- The strip is open. -/
  isOpenEmbedding : IsOpenEmbedding S
  /-- The path is the middle of the strip. -/
  apply_zero : ∀ t : unitInterval, S (t, 0) = γ t
  /-- Near its two ends the strip runs along rays. -/
  radial : ∃ ε > (0 : ℝ), ∃ a b : ℝ → Circle, IsOpenEmbedding a ∧ IsOpenEmbedding b ∧ ∀ t s,
    (t ∈ Icc 0 ε → S (t, s) = J ((1 + t : ℝ) * (a s : ℂ))) ∧
      (t ∈ Icc (1 - ε) 1 → S (t, s) = J ((2 - t : ℝ) * (b s : ℂ)))

/-- The line is embedded in a neighbourhood of the unit interval, which stays fixed. -/
theorem exists_squeeze {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, IsOpenEmbedding g ∧ (∀ t ∈ Icc (0 : ℝ) 1, g t = t) ∧
      ∀ t, g t ∈ Ioo (-δ) (1 + δ) ∧ (g t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1) := by
  let c : ℝ → ℝ := fun t => max 0 (min t 1)
  let g : ℝ → ℝ := fun t => c t + δ / 2 * Real.arctan (t - c t)
  have hc : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hid : ∀ t ∈ Icc (0 : ℝ) 1, c t = t := fun t ht => by
    simp [c, min_eq_left ht.2, max_eq_right ht.1]
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, g t = t := fun t ht => by simp [g, hid t ht]
  have hgc : Continuous g := by fun_prop
  have hgm : StrictMono g := fun x y hxy => by
    have h1 : c x ≤ c y := max_le_max le_rfl (min_le_min hxy.le le_rfl)
    have h2 : x - c x ≤ y - c y := by
      simp only [c]
      rcases le_total x 1 with a | a <;> rcases le_total y 1 with b | b <;>
        rcases le_total 0 x with d | d <;> rcases le_total 0 y with e | e <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, a, b, d, e,
          zero_le_one] <;> linarith
    have h3 := Real.arctan_strictMono.monotone h2
    have h4 := mul_le_mul_of_nonneg_left h3 (half_pos hδ).le
    rcases h1.lt_or_eq with h | h
    · exact add_lt_add_of_lt_of_le h h4
    · exact add_lt_add_of_le_of_lt h1 (mul_lt_mul_of_pos_left
        (Real.arctan_strictMono (by linarith)) (half_pos hδ))
  refine ⟨g, IntervalSqueeze.isOpenEmbedding_of_strictMono hgc hgm, hg, fun t => ⟨?_, fun h => ?_,
    fun h => by rwa [hg t h]⟩⟩
  · have h := Real.arctan_mem_Ioo (t - c t)
    have hp := Real.pi_lt_four
    have := hc t
    constructor <;> simp only [g] <;> nlinarith [h.1, h.2, this.1, this.2]
  · have := hgm.injective (hg _ h)
    rwa [this] at h

/-- A strip that starts on the rim of the disc along rays is inside the disc exactly before its
start. -/
theorem eventually_mem_ball_iff (hJ : IsOpenEmbedding J) (hS : IsOpenEmbedding S) {ε : ℝ}
    (hε : 0 < ε) {a : ℝ → Circle} (ha : IsOpenEmbedding a)
    (h : ∀ t s, t ∈ Icc 0 ε → S (t, s) = J ((1 + t : ℝ) * (a s : ℂ))) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), S q ∈ J '' ball 0 1 ↔ q.1 < 0 := by
  have h0 : S (0, 0) = J (a 0) := by simpa using h 0 0 ⟨le_rfl, hε.le⟩
  have hdir : ∀ᶠ z in 𝓝 (a 0 : ℂ), z ≠ 0 ∧ ‖z‖ < 1 + ε ∧ Jordan.dir z ∈ range a := by
    refine (continuousAt_id.eventually_ne (Circle.coe_ne_zero _)).and
      ((continuous_norm.continuousAt.eventually_lt continuousAt_const
        (by simpa [Circle.norm_coe] using hε)).and
      ((Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds
        (Circle.coe_ne_zero _))).eventually_mem (ha.isOpen_range.mem_nhds ?_)))
    have := Jordan.dir_ofReal_mul one_pos (a 0)
    rw [Complex.ofReal_one, one_mul] at this
    exact ⟨0, this.symm⟩
  have hq : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
      S q ∈ J '' {z | z ≠ 0 ∧ ‖z‖ < 1 + ε ∧ Jordan.dir z ∈ range a} :=
    hS.continuous.continuousAt.eventually_mem (by
      rw [h0, ← hJ.map_nhds_eq]
      exact image_mem_map hdir)
  have hlt : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), q.1 < ε :=
    continuous_fst.continuousAt.eventually_lt continuousAt_const hε
  filter_upwards [hq, hlt] with q ⟨z, ⟨hz0, hz1, s, hs⟩, hz⟩ hqε
  constructor
  · rintro ⟨w, hw, hwq⟩
    by_contra hq0
    rw [not_lt] at hq0
    rw [hJ.injective (hwq.trans (h q.1 q.2 ⟨hq0, hqε.le⟩)), mem_ball_zero_iff,
      Jordan.norm_ofReal_mul_circle (by linarith)] at hw
    linarith
  · refine fun hq0 => ⟨z, mem_ball_zero_iff.2 (not_le.1 fun hz' => ?_), hz⟩
    have e := h (‖z‖ - 1) s ⟨by linarith, by linarith⟩
    rw [add_sub_cancel, hs, Jordan.norm_mul_dir hz0, hz] at e
    have := congrArg Prod.fst (hS.injective e)
    simp only at this
    linarith

/-- **Radial strips can be made thin.** -/
theorem IsRadialStrip.exists_thin [T2Space B] (hJ : IsOpenEmbedding J) {γ : unitInterval → B}
    (hS : IsRadialStrip J γ S) (hγ : ∀ t, γ t ∈ J '' closedBall 0 1 → t = 0 ∨ t = 1) {W : Set B}
    (hW : IsOpen W) (hγW : ∀ t, γ t ∈ W) :
    ∃ S' : ℝ × ℝ → B, IsRadialStrip J γ S' ∧ range S' ⊆ W ∧
      ∀ q, S' q ∈ J '' ball 0 1 ↔ q.1 ∉ Icc (0 : ℝ) 1 := by
  obtain ⟨ε, hε, a, b, ha, hb, hr⟩ := hS.radial
  have hSc := hS.isOpenEmbedding.continuous
  -- near the arc the strip is as wanted
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝 (t, (0 : ℝ)),
      S q ∈ W ∧ (S q ∈ J '' ball 0 1 ↔ q.1 ∉ Icc (0 : ℝ) 1) := by
    intro t ht
    refine (hSc.continuousAt.eventually_mem (hW.mem_nhds ?_)).and ?_
    · rw [hS.apply_zero ⟨t, ht⟩]
      exact hγW _
    rcases ht.1.eq_or_lt with rfl | h0
    · filter_upwards [eventually_mem_ball_iff hJ hS.isOpenEmbedding hε ha fun t s => (hr t s).1,
        continuous_fst.continuousAt.eventually_lt continuousAt_const
          (show ((0 : ℝ), (0 : ℝ)).1 < 1 from one_pos)] with q h1 h2
      rw [h1, mem_Icc, not_and_or, not_le, not_le]
      exact ⟨Or.inl, fun h => h.resolve_right h2.not_gt⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · let r : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.subLeft (1 : ℝ)).prodCongr (.refl ℝ)
      have hr' : ∀ q, r q = (1 - q.1, q.2) := fun q => rfl
      have h := eventually_mem_ball_iff hJ (hS.isOpenEmbedding.comp r.isOpenEmbedding) hε hb
        fun t s ht => by
          rw [Function.comp_apply, hr', (hr (1 - t) s).2 ⟨by linarith [ht.2], by linarith [ht.1]⟩]
          congr 3
          ring
      have h10 : r (1, 0) = (0, 0) := by rw [hr', sub_self]
      filter_upwards [(r.continuous.tendsto (1, 0)).eventually (h10 ▸ h),
        continuous_const.continuousAt.eventually_lt continuous_fst.continuousAt
          (show 0 < ((1 : ℝ), (0 : ℝ)).1 from one_pos)] with q h1 h2
      rw [Function.comp_apply, hr', hr', sub_sub_cancel] at h1
      rw [h1, mem_Icc, not_and_or, not_le, not_le, sub_neg]
      exact ⟨Or.inr, fun h => h.resolve_left h2.not_gt⟩
    · have hK : IsClosed (J '' closedBall 0 1) :=
        ((isCompact_closedBall 0 1).image hJ.continuous).isClosed
      filter_upwards [hSc.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds (by
          rw [hS.apply_zero ⟨t, ht⟩]
          exact fun h => (hγ _ h).elim (fun h => h0.ne' (congrArg Subtype.val h))
            fun h => h1.ne (congrArg Subtype.val h))),
        continuous_fst.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds
          (show (t, (0 : ℝ)).1 ∈ Ioo (0 : ℝ) 1 from ⟨h0, h1⟩))] with q h2 h3
      exact iff_of_false (fun h => h2 (image_mono ball_subset_closedBall h))
        (not_not.2 (Ioo_subset_Icc_self h3))
  obtain ⟨u, v, hu, hv, hIu, h0v, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (n := interior {q | S q ∈ W ∧ (S q ∈ J '' ball 0 1 ↔ q.1 ∉ Icc (0 : ℝ) 1)}) isOpen_interior
    (by
      rintro ⟨t, s⟩ ⟨ht, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (key t ht))
  obtain ⟨δ₀, hδ₀, h₀⟩ := Metric.isOpen_iff.1 hu 0 (hIu (left_mem_Icc.2 zero_le_one))
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.isOpen_iff.1 hu 1 (hIu (right_mem_Icc.2 zero_le_one))
  obtain ⟨σ, hσ, hσv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  obtain ⟨g, hg, hgid, hgI⟩ := exists_squeeze (lt_min hδ₀ hδ₁)
  have hgu : ∀ t, g t ∈ u := fun t => by
    have h := (hgI t).1
    by_cases h2 : g t ∈ Icc (0 : ℝ) 1
    · exact hIu h2
    rcases not_and_or.1 h2 with h3 | h3 <;> rw [not_le] at h3
    · refine h₀ ?_
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_neg h3]
      linarith [h.1, min_le_left δ₀ δ₁]
    · refine h₁ ?_
      rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [h.2, min_le_right δ₀ δ₁]
  let k : ℝ → ℝ := fun s => σ / 2 * Real.arctan s
  have hk : IsOpenEmbedding k := IntervalSqueeze.isOpenEmbedding_of_strictMono (by fun_prop)
    (Real.arctan_strictMono.const_mul (half_pos hσ))
  have hkv : ∀ s, k s ∈ v := fun s => hσv (by
    have h := Real.arctan_mem_Ioo s
    have hp := Real.pi_lt_four
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    constructor <;> simp only [k] <;> nlinarith [h.1, h.2])
  have hmem : ∀ q : ℝ × ℝ, S (g q.1, k q.2) ∈ W ∧
      (S (g q.1, k q.2) ∈ J '' ball 0 1 ↔ g q.1 ∉ Icc (0 : ℝ) 1) := fun q => by
    have h := interior_subset (huv (mk_mem_prod (hgu q.1) (hkv q.2)))
    exact h
  refine ⟨fun q => S (g q.1, k q.2), ⟨hS.isOpenEmbedding.comp (hg.prodMap hk), fun t => ?_,
    min ε 1, lt_min hε one_pos, a ∘ k, b ∘ k, ha.comp hk, hb.comp hk, fun t s => ⟨fun ht => ?_,
      fun ht => ?_⟩⟩, ?_, fun q => (hmem q).2.trans (not_congr (hgI q.1).2)⟩
  · simp only [k, hgid t t.2, Real.arctan_zero, mul_zero]
    exact hS.apply_zero t
  · rw [hgid t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩]
    exact (hr t (k s)).1 ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  · rw [hgid t ⟨by linarith [ht.1, min_le_right ε 1], ht.2⟩]
    exact (hr t (k s)).2 ⟨by linarith [ht.1, min_le_left ε 1], ht.2⟩
  · rintro _ ⟨q, rfl⟩
    exact (hmem q).1

/-- Near a point of the rim the outside of the disc is connected. -/
theorem exists_rim_side (hJ : IsOpenEmbedding J) (u : Circle) {O : Set B} (hO : IsOpen O)
    (hu : J u ∈ O) : ∃ N ∈ 𝓝 (J u), ∃ H : Set B, IsPreconnected H ∧
      H ⊆ O \ J '' closedBall 0 1 ∧ N \ J '' closedBall 0 1 ⊆ H ∧ J u ∈ closure H := by
  let p : ℝ × ℝ → ℂ := fun q => ((1 + q.1 : ℝ) : ℂ) * (u * Circle.exp q.2 : Circle)
  have hp : Continuous p := by fun_prop
  have hp0 : p (0, 0) = u := by simp [p]
  have hpn : ∀ q : ℝ × ℝ, 0 < q.1 → ‖p q‖ = 1 + q.1 := fun q hq =>
    Jordan.norm_ofReal_mul_circle (by linarith) _
  obtain ⟨η, hη, hbox⟩ := Metric.isOpen_iff.1 (hO.preimage (hJ.continuous.comp hp)) (0, 0)
    (by rwa [mem_preimage, Function.comp_apply, hp0])
  have hN : ∀ᶠ z in 𝓝 (u : ℂ), |‖z‖ - 1| < η ∧ |Complex.arg (z / u)| < η := by
    have h1 : ContinuousAt (fun z : ℂ => |‖z‖ - 1|) u := by fun_prop
    have h2 : ContinuousAt (fun z : ℂ => |Complex.arg (z / u)|) u := by
      refine continuous_abs.continuousAt.comp (ContinuousAt.comp (g := Complex.arg) ?_
        (continuousAt_id.div_const _))
      show ContinuousAt Complex.arg ((u : ℂ) / u)
      rw [div_self (Circle.coe_ne_zero u)]
      exact Complex.continuousAt_arg (Or.inl (by simp))
    refine (h1.eventually_lt continuousAt_const (by simpa [Circle.norm_coe] using hη)).and
      (h2.eventually_lt continuousAt_const ?_)
    rwa [div_self (Circle.coe_ne_zero u), Complex.arg_one, abs_zero]
  refine ⟨J '' {z | |‖z‖ - 1| < η ∧ |Complex.arg (z / u)| < η}, ?_,
    (J ∘ p) '' (Ioo 0 η ×ˢ Ioo (-η) η), ?_, ?_, ?_, ?_⟩
  · rw [← hJ.map_nhds_eq]
    exact image_mem_map hN
  · exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      (hJ.continuous.comp hp).continuousOn
  · rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
    refine ⟨hbox ?_, fun h => ?_⟩
    · rw [← ball_prod_same, mem_prod, mem_ball_zero_iff, mem_ball_zero_iff, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos h1.1, abs_lt]
      exact ⟨h1.2, h2⟩
    · rw [Function.comp_apply, hJ.injective.mem_set_image, mem_closedBall_zero_iff, hpn q h1.1] at h
      linarith [h1.1]
  · rintro _ ⟨⟨z, ⟨hz1, hz2⟩, rfl⟩, hz⟩
    rw [hJ.injective.mem_set_image, mem_closedBall_zero_iff, not_le] at hz
    refine ⟨(‖z‖ - 1, Complex.arg (z / u)), ⟨⟨by simpa using hz, (abs_lt.1 hz1).2⟩,
      abs_lt.1 hz2⟩, congrArg J ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (z / u)
    rw [norm_div, Circle.norm_coe, div_one] at h
    simp only [p, add_sub_cancel, Circle.coe_mul, Circle.coe_exp]
    rw [mul_left_comm, h, mul_div_cancel₀ _ (Circle.coe_ne_zero u)]
  · rw [← hp0]
    refine image_closure_subset_closure_image (hJ.continuous.comp hp)
      (mem_image_of_mem (J ∘ p) ?_)
    rw [closure_prod_eq, closure_Ioo hη.ne, closure_Ioo (by linarith : -η ≠ η)]
    exact ⟨⟨le_rfl, hη.le⟩, by linarith, hη.le⟩

end Published3.Links.QuasiFilling
