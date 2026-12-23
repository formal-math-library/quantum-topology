/-
Properly embedded lines of the upper half-plane with two ends at infinity.
-/
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Lemmas.Teichmuller.Penner.CuspOrder

/-!
# A line between two points at infinity is a geodesic up to a homeomorphism

A line of the upper half-plane whose Cayley image runs from `-1` to `1` is carried onto the
imaginary axis by a homeomorphism of the half-plane that leaves every point at infinity where it
is, since the crosscut of the unit disc can be moved onto the diameter.

* `Teichmuller.cayleyHomeomorph`: the Cayley map as a homeomorphism onto the open disc.
* `Teichmuller.isArc_horoCayley_line`: the crosscut of a line.
* `Teichmuller.exists_homeomorph_arc_to_axis`: a crosscut goes to the axis.
-/

open UpperHalfPlane Topology Filter Set Metric

noncomputable section

namespace Teichmuller

/-- The inverse of the Cayley map. -/
theorem im_cayleyInv_pos (w : ball (0 : ℂ) 1) : 0 < (Complex.I * (1 + w) / (1 - w)).im := by
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.2
  have hne : (1 : ℂ) - w ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hw
    exact lt_irrefl _ hw
  have hsq : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 < 1 := by
    have := Complex.sq_norm (w : ℂ)
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg (w : ℂ)]
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.2 hne)
  simp
  nlinarith

/-- The Cayley map from the upper half-plane onto the open unit disc. -/
def cayleyHomeomorph : ℍ ≃ₜ ball (0 : ℂ) 1 where
  toFun z := ⟨horoCayley z, mem_ball_zero_iff.2 (norm_horoCayley_lt_one z)⟩
  invFun w := ⟨Complex.I * (1 + w) / (1 - w), im_cayleyInv_pos w⟩
  left_inv z := by
    apply UpperHalfPlane.ext
    have h := coe_add_I_ne_zero z
    show Complex.I * (1 + horoCayley z) / (1 - horoCayley z) = z
    have h1 : 1 - horoCayley z = 2 * Complex.I / ((z : ℂ) + Complex.I) := by
      rw [horoCayley, one_sub_div h]
      ring
    have h2 : 1 + horoCayley z = 2 * (z : ℂ) / ((z : ℂ) + Complex.I) := by
      rw [horoCayley, one_add_div h]
      ring
    rw [h1, h2]
    field_simp
  right_inv w := by
    apply Subtype.ext
    have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.2
    have hne : (1 : ℂ) - w ≠ 0 := fun h => by
      rw [sub_eq_zero] at h
      rw [← h, norm_one] at hw
      exact lt_irrefl _ hw
    show (Complex.I * (1 + w) / (1 - w) - Complex.I) / (Complex.I * (1 + w) / (1 - w) + Complex.I) =
      w
    rw [div_sub' hne, div_add' _ _ _ hne, div_div_div_cancel_right₀ hne,
      show Complex.I * (1 + w) + Complex.I * (1 - w) = 2 * Complex.I by ring,
      div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    ring
  continuous_toFun := continuous_horoCayley.subtype_mk _
  continuous_invFun := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    refine Continuous.div (by fun_prop) (by fun_prop) fun w h => ?_
    have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.2
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hw
    exact lt_irrefl _ hw

/-- The Cayley homeomorphism is the Cayley map. -/
theorem coe_cayleyHomeomorph (z : ℍ) : (cayleyHomeomorph z : ℂ) = horoCayley z := rfl

/-- The Cayley map is injective. -/
theorem injective_horoCayley : Function.Injective horoCayley := fun _ _ h =>
  cayleyHomeomorph.injective (Subtype.ext h)

/-- The Cayley image of a point is real exactly on the imaginary axis. -/
theorem im_horoCayley_eq_zero_iff (z : ℍ) : (horoCayley z).im = 0 ↔ z.re = 0 := by
  rw [horoCayley, Complex.div_im, ← sub_div, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · simp at h
      linarith
    · exact absurd (Complex.normSq_eq_zero.1 h) (coe_add_I_ne_zero z)
  · intro h
    left
    simp [h]

/-- The Cayley image tends to `1` where the point tends to infinity. -/
theorem tendsto_horoCayley_one {α : Type*} {F : Filter α} {f : α → ℍ}
    (h : Tendsto (fun a => ‖(f a : ℂ)‖) F atTop) :
    Tendsto (fun a => horoCayley (f a)) F (𝓝 1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Tendsto (fun a => ‖(f a : ℂ)‖ + -1) F atTop := tendsto_atTop_add_const_right _ (-1) h
  refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) ?_ (h1.const_div_atTop 2)
  filter_upwards [h.eventually_gt_atTop 1] with a ha
  rw [horoCayley, div_sub_one (coe_add_I_ne_zero _), norm_div,
    show (f a : ℂ) - Complex.I - ((f a : ℂ) + Complex.I) = -(2 * Complex.I) by ring, norm_neg,
    norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  refine div_le_div_of_nonneg_left zero_le_two (by linarith) ?_
  have := norm_sub_norm_le (f a : ℂ) (-Complex.I)
  rw [norm_neg, Complex.norm_I, sub_neg_eq_add] at this
  linarith

/-- The Cayley image tends to `-1` where the point tends to the origin. -/
theorem tendsto_horoCayley_neg_one {α : Type*} {F : Filter α} {f : α → ℍ}
    (h : Tendsto (fun a => (f a : ℂ)) F (𝓝 0)) :
    Tendsto (fun a => horoCayley (f a)) F (𝓝 (-1)) := by
  have h1 := (h.sub_const Complex.I).div (h.add_const Complex.I) (by simp)
  rwa [zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero] at h1

/-- A line whose Cayley image runs from `-1` to `1` gives a crosscut of the disc. -/
theorem isArc_horoCayley_line {l : ℝ → ℍ} (hl : Continuous l) (hinj : Function.Injective l)
    (hbot : Tendsto (fun t => horoCayley (l t)) atBot (𝓝 (-1)))
    (htop : Tendsto (fun t => horoCayley (l t)) atTop (𝓝 1)) :
    Jordan.IsArc (horoCayley '' range l ∪ {-1, 1}) (-1) 1 := by
  classical
  set φ : ℝ → ℝ := fun t => Real.log (t / (1 - t))
  have hφc : ContinuousOn φ (Ioo 0 1) := by
    refine ContinuousOn.log (ContinuousOn.div continuousOn_id (by fun_prop)
      fun t ht => (sub_pos.2 ht.2).ne') fun t ht => ?_
    exact (div_pos ht.1 (sub_pos.2 ht.2)).ne'
  have hφmono : StrictMonoOn φ (Ioo 0 1) := fun a ha b hb hab => by
    refine Real.log_lt_log (div_pos ha.1 (sub_pos.2 ha.2)) ?_
    rw [div_lt_div_iff₀ (sub_pos.2 ha.2) (sub_pos.2 hb.2)]
    nlinarith
  have hφsurj : ∀ y : ℝ, ∃ t ∈ Ioo (0 : ℝ) 1, φ t = y := fun y => by
    refine ⟨Real.exp y / (1 + Real.exp y), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · show Real.log (Real.exp y / (1 + Real.exp y) / (1 - Real.exp y / (1 + Real.exp y))) = y
      rw [one_sub_div (by positivity), add_sub_cancel_right,
        div_div_div_cancel_right₀ (by positivity), div_one, Real.log_exp]
  set γ : ℝ → ℂ := fun t => if t ≤ 0 then -1 else if 1 ≤ t then 1 else horoCayley (l (φ t))
  have hγeq : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = horoCayley (l (φ t)) := fun t ht => by
    simp [γ, not_le.2 ht.1, not_le.2 ht.2]
  have h0 : γ 0 = -1 := by simp [γ]
  have h1 : γ 1 = 1 := by simp [γ]
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℂ, ‖x‖ = 1 → γ t ≠ x := fun t ht x hx e => by
    have := norm_horoCayley_lt_one (l (φ t))
    rw [← hγeq t ht, e, hx] at this
    exact lt_irrefl _ this
  have htend0 : Tendsto φ (𝓝[>] 0) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc : ContinuousAt (fun t : ℝ => t / (1 - t)) 0 :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact div_pos ht.1 (sub_pos.2 ht.2)
  have htend1 : Tendsto φ (𝓝[<] 1) atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    have hd : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ => 1 - t := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.2 (show t < 1 from ht)
    have hid : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    simpa [div_eq_mul_inv] using hid.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp hd)
  refine ⟨γ, ?_, ?_, ?_, h0, h1⟩
  · intro t ht
    rcases ht.1.lt_or_eq with h0t | rfl
    · rcases ht.2.lt_or_eq with ht1 | rfl
      · refine ContinuousAt.continuousWithinAt ?_
        have hev : γ =ᶠ[𝓝 t] fun s => horoCayley (l (φ s)) :=
          eventually_of_mem (Ioo_mem_nhds h0t ht1) hγeq
        refine ContinuousAt.congr ?_ hev.symm
        exact (continuous_horoCayley.comp hl).continuousAt.comp
          (hφc.continuousAt (Ioo_mem_nhds h0t ht1))
      · rw [continuousWithinAt_Icc_iff_Iic zero_lt_one, ContinuousWithinAt, h1,
          ← Iio_insert, nhdsWithin_insert, tendsto_sup]
        refine ⟨h1 ▸ tendsto_pure_nhds γ 1, ?_⟩
        exact (htop.comp htend1).congr' (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
          fun s hs => (hγeq s hs).symm)
    · rw [continuousWithinAt_Icc_iff_Ici zero_lt_one, ContinuousWithinAt, h0,
        ← Ioi_insert, nhdsWithin_insert, tendsto_sup]
      refine ⟨h0 ▸ tendsto_pure_nhds γ 0, ?_⟩
      exact (hbot.comp htend0).congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
        fun s hs => (hγeq s hs).symm)
  · intro a ha b hb e
    rcases eq_or_lt_of_le ha.1 with rfl | ha0
    · rcases eq_or_lt_of_le hb.1 with rfl | hb0
      · rfl
      rcases eq_or_lt_of_le hb.2 with rfl | hb1
      · rw [h0, h1] at e
        norm_num at e
      · exact absurd (e.symm.trans h0) (hne b ⟨hb0, hb1⟩ _ (by simp))
    rcases eq_or_lt_of_le ha.2 with rfl | ha1
    · rcases eq_or_lt_of_le hb.1 with rfl | hb0
      · rw [h0, h1] at e
        norm_num at e
      rcases eq_or_lt_of_le hb.2 with rfl | hb1
      · rfl
      · exact absurd (e.symm.trans h1) (hne b ⟨hb0, hb1⟩ _ (by simp))
    rcases eq_or_lt_of_le hb.1 with rfl | hb0
    · exact absurd (e.trans h0) (hne a ⟨ha0, ha1⟩ _ (by simp))
    rcases eq_or_lt_of_le hb.2 with rfl | hb1
    · exact absurd (e.trans h1) (hne a ⟨ha0, ha1⟩ _ (by simp))
    rw [hγeq a ⟨ha0, ha1⟩, hγeq b ⟨hb0, hb1⟩] at e
    exact hφmono.injOn ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ (hinj (injective_horoCayley e))
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [h0]
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp [h1]
      exact Or.inl ⟨_, mem_range_self (φ t), (hγeq t ⟨ht0, ht1⟩).symm⟩
    · rintro (⟨_, ⟨y, rfl⟩, rfl⟩ | rfl | rfl)
      · obtain ⟨t, ht, rfl⟩ := hφsurj y
        exact ⟨t, Ioo_subset_Icc_self ht, hγeq t ht⟩
      · exact ⟨0, left_mem_Icc.2 zero_le_one, h0⟩
      · exact ⟨1, right_mem_Icc.2 zero_le_one, h1⟩

/-- **A crosscut is a geodesic up to a homeomorphism.** A set whose Cayley image with `-1` and
`1` is an arc between these points is carried onto the imaginary axis by a homeomorphism that
keeps the points at infinity. -/
theorem exists_homeomorph_arc_to_axis {A : Set ℍ}
    (hL : Jordan.IsArc (horoCayley '' A ∪ {-1, 1}) (-1) 1) :
    ∃ Ψ : ℍ ≃ₜ ℍ, Ψ '' A = {z | z.re = 0} ∧
      ∀ (F : Filter ℍ) (x : ℂ), ‖x‖ = 1 → Tendsto horoCayley F (𝓝 x) →
        Tendsto (fun z => horoCayley (Ψ z)) F (𝓝 x) := by
  set L := horoCayley '' A ∪ {-1, 1}
  have hseg : Jordan.IsArc (Complex.ofReal '' Icc (-1) 1) (-1) 1 := by
    refine ⟨fun t => ((2 * t - 1 : ℝ) : ℂ), by fun_prop, fun a _ b _ e => ?_, ?_, by norm_num,
      by norm_num⟩
    · have := Complex.ofReal_injective e
      linarith
    · ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by push_cast; ring⟩
  have hint : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall 0 one_ne_zero
  have hfr : ∀ x : ℂ, ‖x‖ = 1 → x ∈ frontier (closedBall (0 : ℂ) 1) := fun x hx => by
    rw [frontier_closedBall (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm, hx]
  have hseg1 : ∀ s ∈ Icc (-1 : ℝ) 1, (s : ℂ) ∈ ball (0 : ℂ) 1 ∪ {(-1 : ℂ), 1} := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · simp
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · simp
    refine Or.inl (mem_ball_zero_iff.2 ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨h0, h1⟩
  obtain ⟨Φ, hΦ, hΦL⟩ := Jordan.exists_homeomorph_crosscut_of_convex (convex_closedBall (0 : ℂ) 1)
    (isCompact_closedBall 0 1) hL hseg (hfr _ (by simp)) (hfr _ (by simp))
    (by
      rw [hint]
      rintro _ (⟨z, -, rfl⟩ | h)
      · exact Or.inl (mem_ball_zero_iff.2 (norm_horoCayley_lt_one z))
      · exact Or.inr h)
    (by
      rw [hint]
      rintro _ ⟨s, hs, rfl⟩
      exact hseg1 s hs)
  rw [hint] at hΦ
  have hball : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 ↔ Φ z ∈ ball (0 : ℂ) 1 := by
    intro z
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · by_contra h
      have := hΦ _ h
      exact h (by rwa [Φ.injective this])
    · by_contra h
      exact h (by rwa [hΦ z h] at hz)
  let Φb : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 := Φ.subtype hball
  let Ψ : ℍ ≃ₜ ℍ := cayleyHomeomorph.trans (Φb.trans cayleyHomeomorph.symm)
  have hΨ : ∀ z, horoCayley (Ψ z) = Φ (horoCayley z) := fun z => by
    rw [← coe_cayleyHomeomorph]
    simp only [Ψ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    rfl
  refine ⟨Ψ, ?_, fun F x hx hF => ?_⟩
  · ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨s, -, hs⟩ : Φ (horoCayley u) ∈ Complex.ofReal '' Icc (-1) 1 :=
        hΦL ▸ mem_image_of_mem Φ (Or.inl (mem_image_of_mem _ hu))
      show (Ψ u).re = 0
      rw [← im_horoCayley_eq_zero_iff, hΨ, ← hs, Complex.ofReal_im]
    · intro hz
      have him := (im_horoCayley_eq_zero_iff z).2 hz
      have hn := norm_horoCayley_lt_one z
      have hre : |(horoCayley z).re| < 1 := (Complex.abs_re_le_norm _).trans_lt hn
      have hmem : horoCayley z ∈ Φ '' L := by
        rw [hΦL]
        exact ⟨(horoCayley z).re, ⟨(abs_lt.1 hre).1.le, (abs_lt.1 hre).2.le⟩,
          Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans him.symm)⟩
      obtain ⟨y, hy, hyz⟩ := hmem
      rcases hy with ⟨u, hu, rfl⟩ | hy
      · exact ⟨u, hu, injective_horoCayley ((hΨ u).trans hyz)⟩
      · exfalso
        have hy1 : ‖y‖ = 1 := by rcases hy with rfl | rfl <;> simp
        have hyb : y ∉ ball (0 : ℂ) 1 := by simp [hy1]
        rw [hΦ y hyb] at hyz
        rw [hyz] at hy1
        exact hn.ne hy1
  · have hxb : x ∉ ball (0 : ℂ) 1 := by simp [hx]
    have h := (Φ.continuous.tendsto x).comp hF
    rw [hΦ x hxb] at h
    simpa only [Function.comp_def, hΨ] using h

end Teichmuller
