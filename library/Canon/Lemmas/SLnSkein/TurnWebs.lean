/-
An arc that turns back in front of the wall and two arcs that end on it there.
-/
import Canon.Lemmas.SLnSkein.WallArcs

/-!
# An arc turning back in front of the wall

An arc from the wall at the height `-3 e⁻²ᐟ⁵` to the wall at `3 e⁻²ᐟ⁵`, which turns back in front
of the wall inside the standard half-ball, and the two arcs that agree with it outside the
half-ball and end on the wall inside it instead: the pictures of an arc turning back in front of
the wall.
-/

open scoped Manifold ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.WebPicture

/-- A bump that is `0` up to `5/2` and increases strictly from there on. -/
def bend (t : ℝ) : ℝ :=
  expNegInvGlue (t - 5 / 2)

/-- The first coordinate of the leg that ends on the wall at the time `-1`. -/
def legX (t : ℝ) : ℝ :=
  (1 + t) * closing t

/-- The second coordinate of the leg. -/
def legY (t : ℝ) : ℝ :=
  1 / 2 + 10 * bend t

/-- The height of the leg. -/
def legZ (t : ℝ) : ℝ :=
  1 / 2 * smoothTransition (3 / 2 - t) + 3 * bend t

/-- The first coordinate of the arc turning back. -/
def turnX (t : ℝ) : ℝ :=
  (1 + 2 * t * (smoothTransition ((t + 1) / 2) - 1 / 2)) * closing t

/-- The second coordinate of the arc turning back. -/
def turnY (t : ℝ) : ℝ :=
  smoothTransition ((t + 1) / 2) - 1 / 2 + 10 * (bend t - bend (-t))

/-- The height of the arc turning back. -/
def turnZ (t : ℝ) : ℝ :=
  3 * (bend t - bend (-t))

/-- The bend vanishes up to the time `5/2`. -/
theorem bend_eq_zero {t : ℝ} (h : t ≤ 5 / 2) : bend t = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

/-- The bend is nonnegative. -/
theorem bend_nonneg (t : ℝ) : 0 ≤ bend t :=
  expNegInvGlue.nonneg _

/-- The bend is positive after the time `5/2`. -/
theorem bend_pos {t : ℝ} (h : 5 / 2 < t) : 0 < bend t :=
  expNegInvGlue.pos_of_pos (by linarith)

/-- The bend is injective after the time `5/2`. -/
theorem bend_injOn : InjOn bend (Ioi (5 / 2)) := fun t ht u hu e => by
  simp only [mem_Ioi] at ht hu
  simp only [bend, expNegInvGlue, not_le.2 (sub_pos.2 ht), not_le.2 (sub_pos.2 hu), if_false,
    exp_eq_exp, neg_inj, inv_inj] at e
  linarith

/-- The bend increases with positive speed after the time `5/2`. -/
theorem deriv_bend_pos {t : ℝ} (h : 5 / 2 < t) : 0 < deriv bend t := by
  have hd : HasDerivAt bend (exp (-(t - 5 / 2)⁻¹) * ((t - 5 / 2) ^ 2)⁻¹) t := by
    have h1 : HasDerivAt (fun u : ℝ => exp (-(u - 5 / 2)⁻¹))
        (exp (-(t - 5 / 2)⁻¹) * ((t - 5 / 2) ^ 2)⁻¹) t :=
      (((hasDerivAt_id' t).sub_const (5 / 2)).inv (sub_pos.2 h).ne').neg.exp.congr_deriv
        (by simp; ring)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with u hu
    simp only [bend, expNegInvGlue, not_le.2 (sub_pos.2 hu), if_false]
  rw [hd.deriv]
  exact mul_pos (exp_pos _) (inv_pos.2 (pow_pos (sub_pos.2 h) 2))

/-- The bend at the time `5` is at least `3/5`. -/
theorem bend_five : 3 / 5 ≤ bend 5 := by
  have h : bend 5 = exp (-(2 / 5 : ℝ)) := by
    simp only [bend, expNegInvGlue]
    norm_num
  rw [h]
  linarith [add_one_le_exp (-(2 / 5 : ℝ))]

/-- The bend is at least `1/3` from the time `4` on. -/
theorem bend_four {t : ℝ} (h : 4 ≤ t) : 1 / 3 ≤ bend t := by
  refine le_trans ?_ (expNegInvGlue.monotone (by linarith : (4 : ℝ) - 5 / 2 ≤ t - 5 / 2))
  have h : expNegInvGlue (4 - 5 / 2) = exp (-(2 / 3 : ℝ)) := by
    simp only [expNegInvGlue]
    norm_num
  rw [h]
  linarith [add_one_le_exp (-(2 / 3 : ℝ))]

/-- The bend is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The closing function is smooth. -/
theorem contDiff_closing : ContDiff ℝ ∞ closing :=
  (contDiff_fan'.comp (contDiff_id.add contDiff_const)).mul
    (contDiff_fan'.comp (contDiff_const.sub contDiff_id))

/-- The coordinates of a leg are smooth. -/
theorem contDiff_leg : ContDiff ℝ ∞ legX ∧ ContDiff ℝ ∞ legY ∧ ContDiff ℝ ∞ legZ :=
  ⟨(contDiff_const.add contDiff_id).mul contDiff_closing,
    contDiff_const.add (contDiff_const.mul contDiff_bend),
    (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).add
      (contDiff_const.mul contDiff_bend)⟩

/-- The coordinates of the turn are smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ turnX ∧ ContDiff ℝ ∞ turnY ∧ ContDiff ℝ ∞ turnZ := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => smoothTransition ((t + 1) / 2) - 1 / 2 :=
    (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).sub
      contDiff_const
  have hb : ContDiff ℝ ∞ fun t : ℝ => bend t - bend (-t) :=
    contDiff_bend.sub (contDiff_bend.comp contDiff_neg)
  exact ⟨(contDiff_const.add ((contDiff_const.mul contDiff_id).mul hs)).mul contDiff_closing,
    hs.add (contDiff_const.mul hb), contDiff_const.mul hb⟩

/-- The closing function is even. -/
theorem closing_neg (t : ℝ) : closing (-t) = closing t := by
  simp only [closing, show -t + 5 = 5 - t by ring, show 5 - -t = t + 5 by ring, mul_comm]

/-- The closing function vanishes at the time `5`. -/
theorem closing_five : closing 5 = 0 := by
  simp [closing, fan_zero']

/-- The smooth step at `1/2`. -/
theorem step_half : smoothTransition (1 / 2) = 1 / 2 := by
  have hp := smoothTransition.pos_denom (1 / 2)
  rw [smoothTransition, div_eq_iff hp.ne', show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  ring

/-- The smooth step takes the value `1/2` only at `1/2`. -/
theorem step_eq_half {x : ℝ} (h : smoothTransition x = 1 / 2) : x = 1 / 2 := by
  have h0 : 0 < x := by
    by_contra hx
    rw [smoothTransition.zero_of_nonpos (not_lt.1 hx)] at h
    norm_num at h
  have h1 : x < 1 := by
    by_contra hx
    rw [smoothTransition.one_of_one_le (not_lt.1 hx)] at h
    norm_num at h
  have hp := smoothTransition.pos_denom x
  rw [smoothTransition, div_eq_iff hp.ne'] at h
  have he : expNegInvGlue x = expNegInvGlue (1 - x) := by linarith
  simp only [expNegInvGlue, not_le.2 h0, show ¬ 1 - x ≤ 0 by linarith, if_false, exp_eq_exp,
    neg_inj, inv_inj] at he
  linarith

/-- The derivative of the smooth step at `1/2` is not `0`. -/
theorem deriv_step_half : deriv smoothTransition (1 / 2) ≠ 0 := by
  have hf : HasDerivAt expNegInvGlue (4 * exp (-2)) (1 / 2) := by
    have h : HasDerivAt (fun x : ℝ => exp (-x⁻¹)) (4 * exp (-2)) (1 / 2) :=
      ((hasDerivAt_inv (by norm_num : (1 / 2 : ℝ) ≠ 0)).neg).exp.congr_deriv (by norm_num; ring)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    simp only [expNegInvGlue, not_le.2 hx, if_false]
  have hg : HasDerivAt (fun x => expNegInvGlue (1 - x)) (-(4 * exp (-2))) (1 / 2) := by
    have hf' : HasDerivAt expNegInvGlue (4 * exp (-2)) (1 - 1 / 2) := by norm_num; exact hf
    exact (hf'.comp (1 / 2) ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)).congr_deriv (by ring)
  have hv : expNegInvGlue (1 / 2) = exp (-2) := by norm_num [expNegInvGlue]
  have hv' : expNegInvGlue (1 - 1 / 2) = exp (-2) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hv]
  have h : HasDerivAt smoothTransition 2 (1 / 2) := by
    refine (hf.div (hf.add hg) (smoothTransition.pos_denom _).ne').congr_deriv ?_
    simp only [Pi.add_apply, hv, hv']
    field_simp
    ring
  rw [h.deriv]
  norm_num

/-- The product `t (σ((t + 1)/2) - 1/2)` is not negative. -/
theorem turn_mul_nonneg (t : ℝ) : 0 ≤ t * (smoothTransition ((t + 1) / 2) - 1 / 2) := by
  rcases le_total 0 t with h | h
  · have := smoothTransition.monotone (show (1 / 2 : ℝ) ≤ (t + 1) / 2 by linarith)
    rw [step_half] at this
    exact mul_nonneg h (by linarith)
  · have := smoothTransition.monotone (show (t + 1) / 2 ≤ (1 / 2 : ℝ) by linarith)
    rw [step_half] at this
    exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)

/-- Beyond `1` the arc turning back is the leg, beyond `3/2` also in height. -/
theorem turn_eq_leg {t : ℝ} (h : 1 ≤ t) :
    turnX t = legX t ∧ turnY t = legY t ∧ (3 / 2 ≤ t → turnZ t = legZ t) ∧
      turnX (-t) = legX t ∧ turnY (-t) = -legY t ∧ (3 / 2 ≤ t → turnZ (-t) = -legZ t) := by
  have h1 : smoothTransition ((t + 1) / 2) = 1 := smoothTransition.one_of_one_le (by linarith)
  have h0 : smoothTransition ((-t + 1) / 2) = 0 :=
    smoothTransition.zero_of_nonpos (by linarith)
  have hb : bend (-t) = 0 := bend_eq_zero (by linarith)
  simp only [turnX, turnY, turnZ, legX, legY, legZ, h1, h0, hb, closing_neg, neg_neg]
  refine ⟨?_, ?_, fun h' => ?_, ?_, ?_, fun h' => ?_⟩ <;>
    first
      | ring1
      | (rw [smoothTransition.zero_of_nonpos (x := 3 / 2 - t) (by linarith)]; ring1)

/-- The leg is an arc from the wall at `-1` to the wall at `5`. -/
theorem isWallArc_leg : IsWallArc (-1) 5 legX legY legZ := by
  refine ⟨by norm_num, contDiff_leg, ⟨by simp [legX], by simp [legX, closing_five]⟩,
    fun t ht => mul_pos (by linarith [ht.1]) (closing_pos ⟨by linarith [ht.1], ht.2⟩),
    fun t ht => ?_, fun t ht u hu ex ey _ => ?_⟩
  · rcases le_or_gt t (5 / 2) with h | h
    · refine Or.inl ?_
      have he : legX =ᶠ[𝓝 t] fun u => 1 + u := by
        filter_upwards [Ioo_mem_nhds (show (-4 : ℝ) < t by linarith [ht.1])
          (show t < 4 by linarith)] with u hu
        simp [legX, closing_eq_one (abs_le.2 ⟨hu.1.le, hu.2.le⟩)]
      rw [he.deriv_eq, deriv_const_add, deriv_id'']
      exact one_ne_zero
    · refine Or.inr ?_
      have hd : deriv legY t = 10 * deriv bend t := by
        unfold legY
        rw [deriv_const_add, deriv_const_mul_field]
      rw [hd]
      exact mul_ne_zero (by norm_num) (deriv_bend_pos h).ne'
  · have eb : bend t = bend u := by simp only [legY] at ey; linarith
    rcases le_or_gt t (5 / 2) with h | h <;> rcases le_or_gt u (5 / 2) with h' | h'
    · simp only [legX, closing_eq_one (abs_le.2 ⟨(by linarith [ht.1] : -4 ≤ t), by linarith⟩),
        closing_eq_one (abs_le.2 ⟨(by linarith [hu.1] : -4 ≤ u), by linarith⟩)] at ex
      linarith
    · exact absurd eb (by rw [bend_eq_zero h]; exact (bend_pos h').ne)
    · exact absurd eb (by rw [bend_eq_zero h']; exact (bend_pos h).ne')
    · exact bend_injOn h h' eb

/-- The mirrored leg is an arc from the wall at `-5` to the wall at `1`. -/
theorem isWallArc_legNeg :
    IsWallArc (-5) 1 (fun t => legX (-t)) (fun t => -legY (-t)) fun t => -legZ (-t) := by
  obtain ⟨h1, h2, h3⟩ := contDiff_leg
  have hL := isWallArc_leg
  refine ⟨by norm_num, ⟨h1.comp contDiff_neg, (h2.comp contDiff_neg).neg,
    (h3.comp contDiff_neg).neg⟩, ⟨by simpa using hL.ends.2, by simpa using hL.ends.1⟩,
    fun t ht => hL.pos _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun t ht => ?_,
    fun t ht u hu ex ey ez => ?_⟩
  · rcases hL.immersed (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ with h | h
    · refine Or.inl ?_
      rwa [deriv_comp_neg, neg_ne_zero]
    · refine Or.inr ?_
      rwa [deriv.fun_neg, deriv_comp_neg, neg_neg]
  · exact neg_injective (hL.embedded _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ _
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ ex (neg_injective ey) (neg_injective ez))

/-- The second coordinate of the arc turning back lies above `1/2` beyond `1` and below `-1/2`
before `-1`; in between it is that of the turn and the height is `0`. -/
theorem turn_middle {t : ℝ} (h : |t| ≤ 5 / 2) :
    turnY t = smoothTransition ((t + 1) / 2) - 1 / 2 ∧ turnZ t = 0 ∧
      turnX t = 1 + 2 * t * (smoothTransition ((t + 1) / 2) - 1 / 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [turnX, turnY, turnZ, bend_eq_zero h2, bend_eq_zero (show -t ≤ 5 / 2 by linarith),
    closing_eq_one (abs_le.2 ⟨(by linarith : -4 ≤ t), by linarith⟩)]

/-- The arc turning back is an arc from the wall to the wall. -/
theorem isWallArc_turn : IsWallArc (-5) 5 turnX turnY turnZ := by
  refine ⟨by norm_num, contDiff_turn, ⟨by simp [turnX, closing_neg, closing_five],
    by simp [turnX, closing_five]⟩,
    fun t ht => mul_pos (by nlinarith [turn_mul_nonneg t]) (closing_pos ht),
    fun t ht => ?_, fun t ht u hu ex ey _ => ?_⟩
  · rcases lt_or_ge 1 t with h | h
    · have hn : ∀ᶠ v in 𝓝 t, 1 ≤ v := (eventually_gt_nhds h).mono fun v hv => hv.le
      rw [(show turnX =ᶠ[𝓝 t] legX from hn.mono fun v hv => (turn_eq_leg hv).1).deriv_eq,
        (show turnY =ᶠ[𝓝 t] legY from hn.mono fun v hv => (turn_eq_leg hv).2.1).deriv_eq]
      exact isWallArc_leg.immersed t ⟨by linarith, ht.2⟩
    rcases lt_or_ge t (-1) with h' | h'
    · have hn : ∀ᶠ v in 𝓝 t, 1 ≤ -v := (eventually_lt_nhds h').mono fun v hv => by linarith
      have eX : turnX =ᶠ[𝓝 t] fun v => legX (-v) := hn.mono fun v hv => by
        have := (turn_eq_leg hv).2.2.2.1
        rwa [neg_neg] at this
      have eY : turnY =ᶠ[𝓝 t] fun v => -legY (-v) := hn.mono fun v hv => by
        have := (turn_eq_leg hv).2.2.2.2.1
        rwa [neg_neg] at this
      rw [eX.deriv_eq, eY.deriv_eq]
      exact isWallArc_legNeg.immersed t ⟨ht.1, by linarith⟩
    · have hn : ∀ᶠ v in 𝓝 t, |v| ≤ 5 / 2 := by
        filter_upwards [Ioo_mem_nhds (show (-2 : ℝ) < t by linarith)
          (show t < 2 by linarith)] with v hv
        exact abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
      set σ := fun v : ℝ => smoothTransition ((v + 1) / 2) with hσ
      have hd : DifferentiableAt ℝ σ t :=
        ((smoothTransition.contDiff (n := 1)).comp
          ((contDiff_id.add contDiff_const).div_const _)).differentiable (by simp) t
      have eY : deriv turnY t = deriv σ t := by
        rw [(show turnY =ᶠ[𝓝 t] fun v => σ v - 1 / 2 from
          hn.mono fun v hv => (turn_middle hv).1).deriv_eq,
          deriv_sub_const]
      have eX : deriv turnX t = 2 * (σ t - 1 / 2) + 2 * t * deriv σ t := by
        rw [(show turnX =ᶠ[𝓝 t] fun v => 1 + 2 * v * (σ v - 1 / 2) from
          hn.mono fun v hv => (turn_middle hv).2.2).deriv_eq]
        have h2 : HasDerivAt (fun v : ℝ => 2 * v) 2 t := by
          simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
        exact ((h2.fun_mul (hd.hasDerivAt.sub_const (1 / 2))).const_add 1).deriv
      by_contra hne
      obtain ⟨hx', hy'⟩ := not_or.1 hne
      rw [not_not] at hx' hy'
      rw [eY] at hy'
      rw [eX, hy'] at hx'
      have ht0 : t = 0 := by
        have := step_eq_half (x := (t + 1) / 2) (by show σ t = 1 / 2; linarith)
        linarith
      subst ht0
      refine deriv_step_half ?_
      have hc : HasDerivAt σ (deriv smoothTransition (1 / 2) * (1 / 2)) 0 := by
        have hs : HasDerivAt smoothTransition (deriv smoothTransition (1 / 2)) ((0 + 1) / 2) := by
          rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num]
          exact (((smoothTransition.contDiff (n := 1)).differentiable (by simp)) _).hasDerivAt
        exact hs.comp (0 : ℝ) (((hasDerivAt_id' (0 : ℝ)).add_const 1).div_const 2)
      rw [hc.deriv] at hy'
      linarith
  · have hmid : ∀ v : ℝ, |v| ≤ 1 → -1 / 2 ≤ turnY v ∧ turnY v ≤ 1 / 2 := fun v hv => by
      rw [(turn_middle (hv.trans (by norm_num))).1]
      constructor <;> linarith [smoothTransition.nonneg ((v + 1) / 2),
        smoothTransition.le_one ((v + 1) / 2)]
    have hhigh : ∀ v : ℝ, 1 < v → 1 / 2 ≤ turnY v := fun v hv => by
      rw [(turn_eq_leg hv.le).2.1, legY]
      linarith [bend_nonneg v]
    have hlow : ∀ v : ℝ, v < -1 → turnY v ≤ -1 / 2 := fun v hv => by
      have h := (turn_eq_leg (show (1 : ℝ) ≤ -v by linarith)).2.2.2.2.1
      rw [neg_neg] at h
      rw [h, legY]
      linarith [bend_nonneg (-v)]
    have hedge : ∀ v w : ℝ, |v| ≤ 1 → 1 < w → w ≤ 5 → turnX v = turnX w →
        turnY v ≠ turnY w := fun v w hv hw hw5 ex ey => by
      have hY : turnY w = 1 / 2 := le_antisymm (ey ▸ (hmid v hv).2) (hhigh w hw)
      rw [(turn_eq_leg hw.le).2.1, legY] at hY
      have hw' : w ≤ 5 / 2 := by
        by_contra hle
        linarith [bend_pos (not_le.1 hle)]
      have hσ1 : smoothTransition ((v + 1) / 2) = 1 := by
        have := (turn_middle (hv.trans (by norm_num))).1
        rw [ey, (turn_eq_leg hw.le).2.1, legY] at this
        linarith
      rw [(turn_middle (hv.trans (by norm_num))).2.2, (turn_eq_leg hw.le).1, legX,
        closing_eq_one (abs_le.2 ⟨(by linarith : -4 ≤ w), by linarith⟩), hσ1] at ex
      have := (abs_le.1 hv).2
      linarith
    have hedge' : ∀ v w : ℝ, |v| ≤ 1 → w < -1 → -5 ≤ w → turnX v = turnX w →
        turnY v ≠ turnY w := fun v w hv hw hw5 ex ey => by
      have hY : turnY w = -1 / 2 := le_antisymm (hlow w hw) (ey ▸ (hmid v hv).1)
      obtain ⟨-, -, -, eX, eY, -⟩ := turn_eq_leg (show (1 : ℝ) ≤ -w by linarith)
      rw [neg_neg] at eX eY
      rw [eY, legY] at hY
      have hw' : -w ≤ 5 / 2 := by
        by_contra hle
        linarith [bend_pos (not_le.1 hle)]
      have hσ1 : smoothTransition ((v + 1) / 2) = 0 := by
        have := (turn_middle (hv.trans (by norm_num))).1
        rw [ey, eY, legY] at this
        linarith
      rw [(turn_middle (hv.trans (by norm_num))).2.2, eX, legX,
        closing_eq_one (abs_le.2 ⟨(by linarith : -4 ≤ -w), by linarith⟩), hσ1] at ex
      have := (abs_le.1 hv).1
      linarith
    rcases lt_or_ge 1 t with h | h
    · rcases lt_or_ge 1 u with g | g
      · rw [(turn_eq_leg h.le).1, (turn_eq_leg g.le).1] at ex
        rw [(turn_eq_leg h.le).2.1, (turn_eq_leg g.le).2.1] at ey
        have ez : legZ t = legZ u := by
          rcases le_or_gt t (5 / 2) with h2 | h2 <;> rcases le_or_gt u (5 / 2) with g2 | g2
          · simp only [legX, closing_eq_one (abs_le.2 ⟨(by linarith : -4 ≤ t), by linarith⟩),
              closing_eq_one (abs_le.2 ⟨(by linarith : -4 ≤ u), by linarith⟩)] at ex
            rw [show t = u by linarith]
          all_goals simp only [legY] at ey
          · linarith [bend_eq_zero h2, bend_pos g2]
          · linarith [bend_eq_zero g2, bend_pos h2]
          · rw [bend_injOn h2 g2 (by linarith)]
        exact isWallArc_leg.embedded t ⟨by linarith, ht.2⟩ u ⟨by linarith, hu.2⟩ ex ey ez
      rcases lt_or_ge u (-1) with g' | g'
      · linarith [hhigh t h, hlow u g']
      · exact absurd ey.symm (hedge u t (abs_le.2 ⟨g', g⟩) h ht.2 ex.symm)
    rcases lt_or_ge t (-1) with h' | h'
    · rcases lt_or_ge 1 u with g | g
      · linarith [hlow t h', hhigh u g]
      rcases lt_or_ge u (-1) with g' | g'
      · obtain ⟨-, -, -, aX, aY, -⟩ := turn_eq_leg (show (1 : ℝ) ≤ -t by linarith)
        obtain ⟨-, -, -, bX, bY, -⟩ := turn_eq_leg (show (1 : ℝ) ≤ -u by linarith)
        rw [neg_neg] at aX aY bX bY
        rw [aX, bX] at ex
        rw [aY, bY, neg_inj] at ey
        have ez : legZ (-t) = legZ (-u) := by
          rcases le_or_gt (-t) (5 / 2) with h2 | h2 <;> rcases le_or_gt (-u) (5 / 2) with g2 | g2
          · simp only [legX, closing_eq_one (abs_le.2 ⟨(by linarith : -4 ≤ -t), by linarith⟩),
              closing_eq_one (abs_le.2 ⟨(by linarith : -4 ≤ -u), by linarith⟩)] at ex
            rw [show t = u by linarith]
          all_goals simp only [legY] at ey
          · linarith [bend_eq_zero h2, bend_pos g2]
          · linarith [bend_eq_zero g2, bend_pos h2]
          · rw [bend_injOn h2 g2 (by linarith)]
        exact neg_injective (isWallArc_leg.embedded (-t) ⟨by linarith, by linarith [ht.1]⟩ (-u)
          ⟨by linarith, by linarith [hu.1]⟩ ex ey ez)
      · exact absurd ey.symm (hedge' u t (abs_le.2 ⟨g', g⟩) h' ht.1 ex.symm)
    rcases lt_or_ge 1 u with g | g
    · exact absurd ey (hedge t u (abs_le.2 ⟨h', h⟩) g hu.2 ex)
    rcases lt_or_ge u (-1) with g' | g'
    · exact absurd ey (hedge' t u (abs_le.2 ⟨h', h⟩) g' hu.1 ex)
    obtain ⟨aY, -, aX⟩ := turn_middle (t := t) (abs_le.2 ⟨by linarith, by linarith⟩)
    obtain ⟨bY, -, bX⟩ := turn_middle (t := u) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [aY, bY] at ey
    rw [aX, bX, ← ey] at ex
    rcases eq_or_ne (smoothTransition ((t + 1) / 2)) (1 / 2) with hh | hh
    · have e1 := step_eq_half hh
      have e2 := step_eq_half (x := (u + 1) / 2) (by linarith)
      linarith
    · have := mul_right_cancel₀ (sub_ne_zero.2 hh) (show 2 * t * _ = 2 * u * _ by linarith)
      linarith

/-- The times of the two legs, the lower one first. -/
def legLo : Fin 2 → ℝ :=
  ![-5, -1]

/-- The last times of the two legs. -/
def legHi : Fin 2 → ℝ :=
  ![1, 5]

/-- The first coordinates of the two legs. -/
def legsX : Fin 2 → ℝ → ℝ :=
  ![fun t => legX (-t), legX]

/-- The second coordinates of the two legs. -/
def legsY : Fin 2 → ℝ → ℝ :=
  ![fun t => -legY (-t), legY]

/-- The heights of the two legs. -/
def legsZ : Fin 2 → ℝ → ℝ :=
  ![fun t => -legZ (-t), legZ]

/-- Each leg is an arc of the wall. -/
theorem isWallArc_legs (i : Fin 2) :
    IsWallArc (legLo i) (legHi i) (legsX i) (legsY i) (legsZ i) := by
  fin_cases i
  · exact isWallArc_legNeg
  · exact isWallArc_leg

/-- The heights of the ends of the legs and of the arc turning back. -/
theorem end_heights :
    legZ (-1) = 1 / 2 ∧ 9 / 5 ≤ legZ 5 ∧ turnZ 5 = legZ 5 ∧ turnZ (-5) = -legZ 5 ∧
      legY (-1) = 1 / 2 ∧ 3 < legY 5 := by
  have h := bend_five
  have hb : bend (-1) = 0 := bend_eq_zero (by norm_num)
  refine ⟨?_, ?_, (turn_eq_leg (by norm_num)).2.2.1 (by norm_num),
    (turn_eq_leg (by norm_num)).2.2.2.2.2 (by norm_num), ?_, ?_⟩
  · simp [legZ, hb, smoothTransition.one_of_one_le (x := 3 / 2 + 1) (by norm_num)]
  · rw [legZ, smoothTransition.zero_of_nonpos (by norm_num)]; linarith
  · simp [legY, hb]
  · rw [legY]; linarith

/-- The two legs parametrise a web. -/
theorem isWebParam_legs (n : ℕ) :
    IsWebParam n
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
      fun i => wallArc (legLo i) (legHi i) (legsX i) (legsY i) (legsZ i) := by
  refine isWebParam_wallArcs n isWallArc_legs (fun i j hij t _ u _ h => ?_) ?_
  · have hp : ∀ v, 1 / 2 ≤ legY v := fun v => by rw [legY]; linarith [bend_nonneg v]
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | skip
    all_goals
      simp [legsY] at h
      linarith [hp (-t), hp u, hp t, hp (-u)]
  · obtain ⟨a, b, -, -, -, -⟩ := end_heights
    rintro ⟨i, e⟩ ⟨i', e'⟩ h
    fin_cases i <;> fin_cases i' <;> cases e <;> cases e' <;>
      simp [legsZ, legLo, legHi, a] at h ⊢ <;> linarith

/-- The turn parametrises a web. -/
theorem isWebParam_turn (n : ℕ) :
    IsWebParam n
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
      fun _ : Fin 1 => wallArc (-5) 5 turnX turnY turnZ := by
  refine isWebParam_wallArcs (lo := fun _ : Fin 1 => (-5 : ℝ)) (hi := fun _ => 5)
    (X := fun _ => turnX) (Y := fun _ => turnY) (Z := fun _ => turnZ) n (fun _ => isWallArc_turn)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) ?_
  obtain ⟨-, b, c, d, -, -⟩ := end_heights
  rintro ⟨i, e⟩ ⟨i', e'⟩ h
  obtain rfl := Subsingleton.elim i i'
  cases e <;> cases e' <;> simp [c, d] at h ⊢ <;> linarith

/-- The arc turning back, with the state `k₀` at both ends. -/
def turnWeb {n : ℕ} (k₀ : Fin n) : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n :=
  wallArcsWeb (lo := fun _ : Fin 1 => (-5 : ℝ)) (hi := fun _ => 5) (X := fun _ => turnX)
    (Y := fun _ => turnY) (Z := fun _ => turnZ) (isWebParam_turn n) fun _ _ => k₀

/-- The two legs, with the state `k₀` at the outer ends and `s` at the inner ones. -/
def legsWeb {n : ℕ} (k₀ : Fin n) (s : Fin 2 → Fin n) :
    FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n :=
  wallArcsWeb (isWebParam_legs n)
    ![fun b => bif b then s 0 else k₀, fun b => bif b then k₀ else s 1]

/-- The framed points of the legs. -/
theorem frames_legsWeb {n : ℕ} (k₀ : Fin n) (s : Fin 2 → Fin n) :
    (legsWeb k₀ s).frames = {x | ∃ i, ∃ t ∈ Icc (legLo i) (legHi i), ∃ a b c : ℝ,
      0 < a ∧ 0 < b ∧ x = arcPair (legsX i) (legsY i) (legsZ i) t a b c} :=
  (wallArcsWeb_eq _ isWallArc_legs _).1

/-- The framed points of the arc turning back. -/
theorem frames_turnWeb {n : ℕ} (k₀ : Fin n) :
    (turnWeb k₀).frames = {x | ∃ t ∈ Icc (-5 : ℝ) 5, ∃ a b c : ℝ,
      0 < a ∧ 0 < b ∧ x = arcPair turnX turnY turnZ t a b c} := by
  rw [turnWeb, (wallArcsWeb_eq _ (fun _ => isWallArc_turn) _).1]
  ext x
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- A point of the half-ball has small coordinates. -/
theorem mem_standardHalfBall_iff {x y z : ℝ} (hx : 0 ≤ x) :
    ((halfPoint x y, z) : EuclideanHalfSpace 2 × ℝ) ∈ standardHalfBall ↔
      x ≤ 3 ∧ |y| ≤ 3 ∧ |z| ≤ 3 := by
  constructor
  · rintro ⟨h, hz⟩
    have h0 := h 0
    have h1 := h 1
    change |(halfPoint x y).1 0| ≤ 3 at h0
    change |(halfPoint x y).1 1| ≤ 3 at h1
    rw [coe_halfPoint hx] at h0 h1
    exact ⟨(le_abs_self x).trans (by simpa using h0), by simpa using h1, abs_le.2 hz⟩
  · rintro ⟨h0, h1, hz⟩
    refine ⟨fun l => ?_, abs_le.1 hz⟩
    show |(halfPoint x y).1 l| ≤ 3
    rw [coe_halfPoint hx]
    fin_cases l
    · simpa [abs_of_nonneg hx] using h0
    · simpa using h1

/-- The leg is in the half-ball exactly up to the time `2`. -/
theorem leg_mem_iff {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 5) :
    ((halfPoint (legX t) (legY t), legZ t) : EuclideanHalfSpace 2 × ℝ) ∈ standardHalfBall ↔
      t ≤ 2 := by
  rw [mem_standardHalfBall_iff (isWallArc_leg.nonneg ht)]
  constructor
  · rintro ⟨hx, hy, -⟩
    rcases le_or_gt t 4 with h | h
    · rw [legX, closing_eq_one (abs_le.2 ⟨by linarith [ht.1], h⟩)] at hx
      linarith
    · have := bend_four h.le
      rw [abs_le, legY] at hy
      linarith [hy.2]
  · intro h
    have hb : bend t = 0 := bend_eq_zero (by linarith)
    simp only [legX, legY, legZ, hb, closing_eq_one (abs_le.2 ⟨(by linarith [ht.1] : -4 ≤ t),
      by linarith⟩), abs_le]
    have h1 := smoothTransition.nonneg (3 / 2 - t)
    have h2 := smoothTransition.le_one (3 / 2 - t)
    refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The arc turning back is in the half-ball exactly between the times `-2` and `2`. -/
theorem turn_mem_iff {t : ℝ} (ht : t ∈ Icc (-5 : ℝ) 5) :
    ((halfPoint (turnX t) (turnY t), turnZ t) : EuclideanHalfSpace 2 × ℝ) ∈ standardHalfBall ↔
      |t| ≤ 2 := by
  rw [mem_standardHalfBall_iff (isWallArc_turn.nonneg ht)]
  constructor
  · rintro ⟨hx, hy, hz⟩
    by_contra hlt
    rcases lt_abs.1 (not_le.1 hlt) with h | h
    · obtain ⟨eX, eY, eZ, -⟩ := turn_eq_leg (show (1 : ℝ) ≤ t by linarith)
      rw [eX] at hx; rw [eY] at hy; rw [eZ (by linarith)] at hz
      linarith [(leg_mem_iff ⟨by linarith, ht.2⟩).1
        ((mem_standardHalfBall_iff (isWallArc_leg.nonneg ⟨by linarith, ht.2⟩)).2 ⟨hx, hy, hz⟩)]
    · obtain ⟨-, -, -, eX, eY, eZ⟩ := turn_eq_leg (show (1 : ℝ) ≤ -t by linarith)
      rw [neg_neg] at eX eY eZ
      rw [eX] at hx; rw [eY, abs_neg] at hy; rw [eZ (by linarith), abs_neg] at hz
      linarith [(leg_mem_iff (t := -t) ⟨by linarith, by linarith [ht.1]⟩).1
        ((mem_standardHalfBall_iff (isWallArc_leg.nonneg (t := -t)
          ⟨by linarith, by linarith [ht.1]⟩)).2 ⟨hx, hy, hz⟩)]
  · intro h
    obtain ⟨eY, eZ, eX⟩ := turn_middle (h.trans (by norm_num))
    have h1 := smoothTransition.nonneg ((t + 1) / 2)
    have h2 := smoothTransition.le_one ((t + 1) / 2)
    obtain ⟨h3, h4⟩ := abs_le.1 h
    rw [eX, eY, eZ, abs_le]
    refine ⟨?_, ⟨by linarith, by linarith⟩, by norm_num⟩
    rcases le_total 0 t with h0 | h0 <;> nlinarith

/-- Outside the half-ball the arc turning back and the legs are the same. -/
theorem frames_sdiff_turn {n : ℕ} (k₀ k₁ : Fin n) (s : Fin 2 → Fin n) :
    (turnWeb k₀).frames \ pairsOver standardHalfBall =
      (legsWeb k₁ s).frames \ pairsOver standardHalfBall := by
  rw [frames_turnWeb, frames_legsWeb]
  have up : ∀ t : ℝ, 2 < t → ∀ a b c,
      arcPair turnX turnY turnZ t a b c = arcPair legX legY legZ t a b c := fun t h a b c => by
    have hn : ∀ᶠ v in 𝓝 t, 3 / 2 ≤ v :=
      (eventually_gt_nhds (show 3 / 2 < t by linarith)).mono fun v hv => hv.le
    exact arcPair_congr (hn.mono fun v hv => (turn_eq_leg (by linarith)).1)
      (hn.mono fun v hv => (turn_eq_leg (by linarith)).2.1)
      (hn.mono fun v hv => (turn_eq_leg (by linarith)).2.2.1 hv) a b c
  have down : ∀ t : ℝ, t < -2 → ∀ a b c, arcPair turnX turnY turnZ t a b c =
      arcPair (fun v => legX (-v)) (fun v => -legY (-v)) (fun v => -legZ (-v)) t a b c :=
    fun t h a b c => by
    have hn : ∀ᶠ v in 𝓝 t, 3 / 2 ≤ -v :=
      (eventually_lt_nhds (show t < -3 / 2 by linarith)).mono fun v hv => by linarith
    refine arcPair_congr (hn.mono fun v hv => ?_) (hn.mono fun v hv => ?_)
      (hn.mono fun v hv => ?_) a b c
    · simpa using (turn_eq_leg (t := -v) (by linarith)).2.2.2.1
    · simpa using (turn_eq_leg (t := -v) (by linarith)).2.2.2.2.1
    · simpa using (turn_eq_leg (t := -v) (by linarith)).2.2.2.2.2 hv
  ext x
  constructor
  · rintro ⟨⟨t, ht, a, b, c, ha, hb, rfl⟩, hB⟩
    rcases lt_abs.1 (not_le.1 fun h => hB ((turn_mem_iff ht).2 h)) with h | h
    · rw [up t h] at hB ⊢
      exact ⟨⟨1, t, ⟨show (-1 : ℝ) ≤ t by linarith, ht.2⟩, a, b, c, ha, hb, rfl⟩, hB⟩
    · rw [down t (by linarith)] at hB ⊢
      exact ⟨⟨0, t, ⟨ht.1, show t ≤ 1 by linarith⟩, a, b, c, ha, hb, rfl⟩, hB⟩
  · rintro ⟨⟨i, t, ht, a, b, c, ha, hb, rfl⟩, hB⟩
    fin_cases i
    · have ht' : t ∈ Icc (-5 : ℝ) 1 := ht
      have h : 2 < -t := not_le.1 fun h => hB (by
        have := (leg_mem_iff (t := -t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩).2 h
        rw [mem_standardHalfBall_iff (isWallArc_leg.nonneg
          ⟨by linarith [ht'.2], by linarith [ht'.1]⟩)] at this
        refine (mem_standardHalfBall_iff (isWallArc_leg.nonneg (t := -t)
          ⟨by linarith [ht'.2], by linarith [ht'.1]⟩)).2 ⟨this.1, ?_, ?_⟩
        · show |-legY (-t)| ≤ 3
          rw [abs_neg]; exact this.2.1
        · show |-legZ (-t)| ≤ 3
          rw [abs_neg]; exact this.2.2)
      exact ⟨⟨t, ⟨ht'.1, by linarith⟩, a, b, c, ha, hb, (down t (by linarith) a b c).symm⟩, hB⟩
    · have ht' : t ∈ Icc (-1 : ℝ) 5 := ht
      have h : 2 < t := not_le.1 fun h => hB ((leg_mem_iff ht').2 h)
      exact ⟨⟨t, ⟨by linarith, ht'.2⟩, a, b, c, ha, hb, (up t h a b c).symm⟩, hB⟩

/-- In the half-ball the arc turning back is its picture. -/
theorem frames_inter_turn {n : ℕ} (k₀ : Fin n) :
    (turnWeb k₀).frames ∩ pairsOver standardHalfBall =
      capNearWall true ∩ pairsOver standardHalfBall := by
  set pX := fun t : ℝ => 1 + 2 * t * (smoothTransition ((t + 1) / 2) - 1 / 2)
  set pY := fun t : ℝ => smoothTransition ((t + 1) / 2) - 1 / 2
  have hs : ContDiff ℝ ∞ pY :=
    (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).sub
      contDiff_const
  have hX : ContDiff ℝ ∞ pX := contDiff_const.add ((contDiff_const.mul contDiff_id).mul hs)
  have h0 : ∀ u ∈ (univ : Set ℝ), 0 ≤ pX u := fun u _ => by
    have := turn_mul_nonneg u
    simp only [pX]
    linarith
  have hpic : ∀ x, x ∈ capNearWall true ↔
      ∃ t ∈ (univ : Set ℝ), ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ x = arcPair pX pY (fun _ => 0) t a b c :=
    mem_framedPoints_arc hX hs contDiff_const uniqueDiffOn_univ h0
  have mid : ∀ t : ℝ, |t| ≤ 2 → ∀ a b c,
      arcPair turnX turnY turnZ t a b c = arcPair pX pY (fun _ => 0) t a b c :=
    fun t h a b c => by
    have hn : ∀ᶠ v in 𝓝 t, |v| ≤ 5 / 2 :=
      ((continuous_abs.tendsto t).eventually
        (eventually_lt_nhds (show |t| < 5 / 2 by linarith))).mono fun v hv => hv.le
    exact arcPair_congr (hn.mono fun v hv => (turn_middle hv).2.2)
      (hn.mono fun v hv => (turn_middle hv).1) (hn.mono fun v hv => (turn_middle hv).2.1) a b c
  rw [frames_turnWeb]
  ext x
  constructor
  · rintro ⟨⟨t, ht, a, b, c, ha, hb, rfl⟩, hB⟩
    have h2 := (turn_mem_iff ht).1 hB
    rw [mid t h2] at hB ⊢
    exact ⟨(hpic _).2 ⟨t, trivial, a, b, c, ha, hb, rfl⟩, hB⟩
  · rintro ⟨hx, hB⟩
    obtain ⟨t, -, a, b, c, ha, hb, rfl⟩ := (hpic x).1 hx
    have ht : |t| ≤ 2 := by
      by_contra hlt
      obtain ⟨h0', -, -⟩ := (mem_standardHalfBall_iff (h0 t trivial)).1 hB
      rcases lt_abs.1 (not_le.1 hlt) with h | h
      · simp only [pX, smoothTransition.one_of_one_le (x := (t + 1) / 2) (by linarith)] at h0'
        linarith
      · simp only [pX, smoothTransition.zero_of_nonpos (x := (t + 1) / 2) (by linarith)] at h0'
        linarith
    rw [← mid t ht] at hB ⊢
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    exact ⟨⟨t, ⟨by linarith, by linarith⟩, a, b, c, ha, hb, rfl⟩, hB⟩

/-- In the half-ball the legs are two strands that end on the wall, the lower one directed
towards it. -/
theorem frames_inter_legs {n : ℕ} (k₀ : Fin n) (s : Fin 2 → Fin n) :
    (legsWeb k₀ s).frames ∩ pairsOver standardHalfBall =
      twoAtWall false true ∩ pairsOver standardHalfBall := by
  have hsm : ∀ h : ℝ, ContDiff ℝ ∞ fun t => h * smoothTransition (5 / 2 - t) := fun h =>
    contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hstr : ∀ a h x, x ∈ wallStrand a a h ↔ ∃ t ∈ Ici (0 : ℝ), ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧
      x = arcPair (fun v => v) (fun _ => a) (fun v => h * smoothTransition (5 / 2 - v))
        t α β γ := by
    intro a h x
    simp only [wallStrand, sub_self, zero_mul, add_zero]
    exact mem_framedPoints_arc contDiff_id contDiff_const (hsm h) (uniqueDiffOn_Ici 0)
      (fun u hu => hu) x
  have low : ∀ t : ℝ, t ∈ Icc (-1 : ℝ) 2 → ∀ᶠ v in 𝓝 t, bend v = 0 ∧ closing v = 1 :=
    fun t h => by
    filter_upwards [Ioo_mem_nhds (show (-4 : ℝ) < t by linarith [h.1])
      (show t < 5 / 2 by linarith [h.2])] with v hv
    exact ⟨bend_eq_zero hv.2.le, closing_eq_one (abs_le.2 ⟨hv.1.le, by linarith [hv.2]⟩)⟩
  have upper : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ a b c, arcPair legX legY legZ t a b c =
      arcPair (fun v => v) (fun _ => 1 / 2)
        (fun v => 1 / 2 * smoothTransition (5 / 2 - v)) (1 * t + 1) a b c := fun t h a b c => by
    rw [arcPair_congr (X' := fun v => 1 * v + 1) (Y' := fun _ => 1 / 2)
      (Z' := fun v => 1 / 2 * smoothTransition (5 / 2 - (1 * v + 1)))
      ((low t h).mono fun v hv => by simp [legX, hv.2, add_comm])
      ((low t h).mono fun v hv => by simp [legY, hv.1])
      ((low t h).mono fun v hv => by simp [legZ, hv.1]; ring_nf) a b c]
    have hv := arcVelocity_comp (X := fun v => v) (Y := fun _ => 1 / 2)
      (Z := fun v => 1 / 2 * smoothTransition (5 / 2 - v)) 1 1 t
    rw [one_smul] at hv
    simp only [arcPair, hv]
  have lower : ∀ t : ℝ, -t ∈ Icc (-1 : ℝ) 2 → ∀ a b c,
      arcPair (legsX 0) (legsY 0) (legsZ 0) t a b c =
      ⟨(halfPoint (-1 * t + 1) (-1 / 2), -1 / 2 * smoothTransition (5 / 2 - (-1 * t + 1))),
        -(a • arcVelocity (fun v => v) (fun _ => -1 / 2)
          (fun v => -1 / 2 * smoothTransition (5 / 2 - v)) (-1 * t + 1)),
        b • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) + (-c) • arcVelocity (fun v => v)
          (fun _ => -1 / 2) (fun v => -1 / 2 * smoothTransition (5 / 2 - v)) (-1 * t + 1)⟩ :=
    fun t h a b c => by
    have hl : ∀ᶠ v in 𝓝 t, bend (-v) = 0 ∧ closing (-v) = 1 :=
      (continuous_neg.tendsto t).eventually (low (-t) h)
    rw [arcPair_congr (X' := fun v => -1 * v + 1) (Y' := fun _ => -1 / 2)
      (Z' := fun v => -1 / 2 * smoothTransition (5 / 2 - (-1 * v + 1)))
      (hl.mono fun v hv => by simp [legsX, legX, hv.2, add_comm])
      (hl.mono fun v hv => by simp [legsY, legY, hv.1, neg_div])
      (hl.mono fun v hv => by simp [legsZ, legZ, hv.1]; ring_nf) a b c]
    have hv := arcVelocity_comp (X := fun v => v) (Y := fun _ => -1 / 2)
      (Z := fun v => -1 / 2 * smoothTransition (5 / 2 - v)) (-1) 1 t
    simp only [arcPair, hv]
    refine tangentPair_ext rfl ?_ ?_ <;> simp
  have hlow : ∀ t : ℝ, t ∈ Icc (-5 : ℝ) 1 →
      (((halfPoint (legsX 0 t) (legsY 0 t), legsZ 0 t) : EuclideanHalfSpace 2 × ℝ) ∈
        standardHalfBall ↔ -t ≤ 2) := fun t ht => by
    have hm : -t ∈ Icc (-1 : ℝ) 5 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [← leg_mem_iff hm, mem_standardHalfBall_iff (isWallArc_leg.nonneg hm),
      mem_standardHalfBall_iff ((isWallArc_legs 0).nonneg ht)]
    simp [legsX, legsY, legsZ]
  rw [frames_legsWeb]
  ext x
  constructor
  · rintro ⟨⟨i, t, ht, a, b, c, ha, hb, rfl⟩, hB⟩
    fin_cases i
    · have ht' : t ∈ Icc (-5 : ℝ) 1 := ht
      have h : -t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht'.2], (hlow t ht').1 hB⟩
      refine ⟨Or.inl ((hstr _ _ _).2 ⟨-1 * t + 1, by simp only [mem_Ici]; linarith [ht'.2],
        a, b, -c, ha, hb, ?_⟩), hB⟩
      refine (congrArg (fun y : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) =>
        (⟨y.1, -y.2.1, y.2.2⟩ : TangentPair _ _)) (lower t h a b c)).trans ?_
      exact tangentPair_ext rfl (neg_neg _) rfl
    · have ht' : t ∈ Icc (-1 : ℝ) 5 := ht
      have h : t ∈ Icc (-1 : ℝ) 2 := ⟨ht'.1, (leg_mem_iff ht').1 hB⟩
      exact ⟨Or.inr ((hstr _ _ _).2 ⟨1 * t + 1, by simp only [mem_Ici]; linarith [ht'.1],
        a, b, c, ha, hb, upper t h a b c⟩), hB⟩
  · rintro ⟨hx, hB⟩
    rcases hx with hx | hx
    · obtain ⟨u, hu, a, b, c, ha, hb, e⟩ := (hstr _ _ _).1 hx
      simp only [mem_Ici] at hu
      have hu3 : u ≤ 3 := by
        have := congrArg Sigma.fst e
        change x.1 = _ at this
        have hB' : x.1 ∈ standardHalfBall := hB
        rw [this] at hB'
        exact ((mem_standardHalfBall_iff hu).1 hB').1
      have h : -(1 - u) ∈ Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
      refine ⟨⟨0, 1 - u, ⟨show (-5 : ℝ) ≤ 1 - u by linarith, show 1 - u ≤ 1 by linarith⟩, a, b,
        -c, ha, hb, ?_⟩, hB⟩
      rw [lower _ h, neg_neg, show -1 * (1 - u) + 1 = u by ring]
      obtain ⟨p, v, w⟩ := x
      simp only [arcPair] at e
      obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (eq_of_heq e')
      exact tangentPair_ext rfl (neg_eq_iff_eq_neg.1 e₁) e₂
    · obtain ⟨u, hu, a, b, c, ha, hb, rfl⟩ := (hstr _ _ _).1 hx
      simp only [mem_Ici] at hu
      have hu3 : u ≤ 3 := ((mem_standardHalfBall_iff hu).1 hB).1
      have h : u - 1 ∈ Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
      refine ⟨⟨1, u - 1, ⟨show (-1 : ℝ) ≤ u - 1 by linarith, show u - 1 ≤ 5 by linarith⟩, a, b,
        c, ha, hb, ?_⟩, hB⟩
      show _ = arcPair legX legY legZ (u - 1) a b c
      rw [upper _ h, show 1 * (u - 1) + 1 = u by ring]

/-- The end points of the two webs. -/
theorem states_turn_legs {n : ℕ} (k₀ : Fin n) (s : Fin 2 → Fin n) (k : Fin n) :
    (turnWeb k₀).vertices = ∅ ∧ (legsWeb k₀ s).vertices = ∅ ∧
      (turnWeb k₀).states k \ standardHalfBall = (turnWeb k₀).states k ∧
      (legsWeb k₀ s).states k \ standardHalfBall = (turnWeb k₀).states k ∧
      (legsWeb k₀ s).states k ∩ standardHalfBall = wallStates s k ∩ standardHalfBall := by
  obtain ⟨-, b9, c, d, yi, y5⟩ := end_heights
  have zi : legZ (-1) = 1 / 2 := end_heights.1
  have hout : ∀ σ : Bool, ((halfPoint 0 (turnY (bif σ then 5 else -5)),
      turnZ (bif σ then 5 else -5)) : EuclideanHalfSpace 2 × ℝ) ∉ standardHalfBall := fun σ h => by
    have h' := ((mem_standardHalfBall_iff le_rfl).1 h).2.1
    cases σ
    · have e := (turn_eq_leg (show (1 : ℝ) ≤ 5 by norm_num)).2.2.2.2.1
      simp only [cond_false, e, abs_neg, abs_le] at h'
      linarith [h'.2]
    · have e := (turn_eq_leg (show (1 : ℝ) ≤ 5 by norm_num)).2.1
      simp only [cond_true, e, abs_le] at h'
      linarith [h'.2]
  have hT := (wallArcsWeb_eq (lo := fun _ : Fin 1 => (-5 : ℝ)) (hi := fun _ => 5)
    (X := fun _ => turnX) (Y := fun _ => turnY) (Z := fun _ => turnZ) (isWebParam_turn n)
    (fun _ => isWallArc_turn) fun _ _ => k₀)
  have hL := wallArcsWeb_eq (isWebParam_legs n) isWallArc_legs
    ![fun b => bif b then s 0 else k₀, fun b => bif b then k₀ else s 1]
  refine ⟨hT.2.1, hL.2.1, ?_, ?_, ?_⟩
  · refine sdiff_eq_left.2 (disjoint_left.2 fun p hp => ?_)
    rw [turnWeb, hT.2.2] at hp
    obtain ⟨i, σ, -, rfl⟩ := hp
    exact hout σ
  · ext p
    rw [legsWeb, turnWeb, hL.2.2, hT.2.2]
    have e1 := (turn_eq_leg (show (1 : ℝ) ≤ 5 by norm_num)).2.1
    have e2 := (turn_eq_leg (show (1 : ℝ) ≤ 5 by norm_num)).2.2.2.2.1
    constructor
    · rintro ⟨⟨i, σ, hk, rfl⟩, hp⟩
      fin_cases i <;> cases σ
      · exact ⟨0, false, hk, by simp [legsY, legsZ, legLo, e2, d]⟩
      · refine absurd ((mem_standardHalfBall_iff le_rfl).2 ⟨by norm_num, ?_, ?_⟩) hp <;>
          simp [legsY, legsZ, legHi, yi, zi] <;> norm_num
      · refine absurd ((mem_standardHalfBall_iff le_rfl).2 ⟨by norm_num, ?_, ?_⟩) hp <;>
          simp [legsY, legsZ, legLo, yi, zi] <;> norm_num
      · exact ⟨0, true, hk, by simp [legsY, legsZ, legHi, e1, c]⟩
    · rintro ⟨i, σ, hk, rfl⟩
      refine ⟨?_, hout σ⟩
      cases σ
      · exact ⟨0, false, hk, by simp [legsY, legsZ, legLo, e2, d]⟩
      · exact ⟨1, true, hk, by simp [legsY, legsZ, legHi, e1, c]⟩
  · ext p
    rw [legsWeb, hL.2.2]
    have hw : ∀ i : Fin 2, wallPoint (strandPos 2 i) = ((halfPoint 0 (legsY i (![1, -1] i)),
        legsZ i (![1, -1] i)) : EuclideanHalfSpace 2 × ℝ) := fun i => by
      fin_cases i <;> simp [wallPoint, strandPos, legsY, legsZ, yi, zi] <;> (try norm_num)
    constructor
    · rintro ⟨⟨i, σ, hk, rfl⟩, hp⟩
      refine ⟨?_, hp⟩
      fin_cases i <;> cases σ
      · have := ((mem_standardHalfBall_iff le_rfl).1 hp).2.1
        simp [legsY, legLo, abs_le] at this
        linarith
      · exact ⟨0, hk, (hw 0).symm⟩
      · exact ⟨1, hk, (hw 1).symm⟩
      · have := ((mem_standardHalfBall_iff le_rfl).1 hp).2.1
        simp [legsY, legHi, abs_le] at this
        linarith
    · rintro ⟨⟨i, hk, rfl⟩, hp⟩
      refine ⟨?_, hp⟩
      fin_cases i
      · exact ⟨0, true, hk, hw 0⟩
      · exact ⟨1, false, hk, hw 1⟩

/-- Both webs meet the wall only in the half-ball or at heights beyond `±1`. -/
theorem ends_turn_legs {n : ℕ} (k₀ : Fin n) (s : Fin 2 → Fin n)
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hx : x ∈ (turnWeb k₀).frames ∪ (legsWeb k₀ s).frames)
    (hb : x.1.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    x.1 ∈ standardHalfBall ∨ 1 < |x.1.2| := by
  obtain ⟨-, b9, c, d, -, -⟩ := end_heights
  have hend : ∀ {lo hi : ℝ} {X Y Z : ℝ → ℝ}, IsWallArc lo hi X Y Z → ∀ t ∈ Icc lo hi,
      (halfPoint (X t) (Y t)) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) → t = lo ∨ t = hi :=
    fun {lo hi X Y Z} h t ht hb' => by
    rw [mem_boundary_halfPlane, coe_halfPoint (h.nonneg ht)] at hb'
    by_contra hne
    obtain ⟨h1, h2⟩ := not_or.1 hne
    exact (h.pos t ⟨lt_of_le_of_ne ht.1 (Ne.symm h1), lt_of_le_of_ne ht.2 h2⟩).ne'
      (by simpa using hb')
  have habs : 1 < |legZ 5| := lt_of_lt_of_le (by linarith) (le_abs_self _)
  rw [frames_turnWeb, frames_legsWeb] at hx
  rcases hx with ⟨t, ht, a, b, cc, -, -, rfl⟩ | ⟨i, t, ht, a, b, cc, -, -, rfl⟩
  · rcases hend isWallArc_turn t ht hb with rfl | rfl
    · exact Or.inr (by simpa [arcPair, d] using habs)
    · exact Or.inr (by simpa [arcPair, c] using habs)
  · rcases hend (isWallArc_legs i) t ht hb with rfl | rfl <;> fin_cases i
    · exact Or.inr (by simpa [arcPair, legsZ, legLo] using habs)
    · exact Or.inl ((leg_mem_iff ⟨le_rfl, by norm_num⟩).2 (by norm_num))
    · refine Or.inl ?_
      have h := (mem_standardHalfBall_iff (isWallArc_leg.nonneg (t := -1)
        ⟨le_rfl, by norm_num⟩)).1 ((leg_mem_iff ⟨le_rfl, by norm_num⟩).2 (by norm_num))
      exact (mem_standardHalfBall_iff (isWallArc_legNeg.nonneg ⟨by norm_num, le_rfl⟩)).2
        ⟨by simpa [legsX, legHi] using h.1, by simpa [legsY, legHi] using h.2.1,
          by simpa [legsZ, legHi] using h.2.2⟩
    · exact Or.inr (by simpa [arcPair, legsZ, legHi] using habs)

end Skein.WebPicture

end
