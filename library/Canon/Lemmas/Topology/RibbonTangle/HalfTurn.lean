import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Topology.Knot.RibbonTangle.Functor

/-!
# The half turns of the standard cup and cap

The curves of the standard cup leave a level at unit speed, turn about a vertical line and come back
to the level, one curve for each distance of the ends from this line.

## Main definitions

* `RibbonTangle.stdStep`, `RibbonTangle.stdDepth`: the step and the depth in `stdCupPoint`.
* `RibbonTangle.halfTurn r t`: the point at the time `t` of the curve with ends at the distance `r`.

## Main results

* `RibbonTangle.halfTurn_injective`: different curves are disjoint, and each is embedded.
* `RibbonTangle.halfTurn_transverse`: the curves are not tangent to the direction across them.
-/

open Real Set

noncomputable section

namespace RibbonTangle

/-- The smooth step of the standard cup: `0` for `t ≤ 1/4` and `1` for `t ≥ 3/4`. -/
def stdStep (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

/-- The depth of the two legs of the standard cup: `t` near `t = 0` and `1 - t` near `t = 1`. -/
def stdDepth (t : ℝ) : ℝ := t + stdStep t * (1 - 2 * t)

/-- The curve with ends at the distance `r` from the vertical line. -/
def halfTurn (r t : ℝ) : ℝ × ℝ :=
  (r * cos (π * stdStep t), stdDepth t + r / 2 * sin (π * stdStep t))

/-- The step is smooth. -/
theorem contDiff_stdStep {n : ℕ∞} : ContDiff ℝ n stdStep :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The step is symmetric about the middle. -/
theorem stdStep_one_sub (t : ℝ) : stdStep (1 - t) = 1 - stdStep t := by
  rw [stdStep, stdStep, ← smoothTransition_one_sub]
  ring_nf

/-- The depth is the same from both ends. -/
theorem stdDepth_one_sub (t : ℝ) : stdDepth (1 - t) = stdDepth t := by
  rw [stdDepth, stdDepth, stdStep_one_sub]
  ring

/-- The second half of a curve mirrors the first. -/
theorem halfTurn_one_sub (r t : ℝ) :
    halfTurn r (1 - t) = (-(halfTurn r t).1, (halfTurn r t).2) := by
  rw [halfTurn, halfTurn, stdStep_one_sub, stdDepth_one_sub, mul_sub, mul_one, cos_pi_sub,
    sin_pi_sub]
  ring_nf

/-- The step is not negative. -/
theorem stdStep_nonneg (t : ℝ) : 0 ≤ stdStep t := smoothTransition.nonneg _

/-- The step is at most `1`. -/
theorem stdStep_le_one (t : ℝ) : stdStep t ≤ 1 := smoothTransition.le_one _

/-- The step increases. -/
theorem stdStep_mono : Monotone stdStep := fun _ _ h => smoothTransition.monotone (by linarith)

/-- The step is `0` near the first end. -/
theorem stdStep_of_le {t : ℝ} (h : t ≤ 1 / 4) : stdStep t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The step is `1` near the second end. -/
theorem stdStep_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : stdStep t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- Before the middle the step is below `1/2`. -/
theorem stdStep_lt_half {t : ℝ} (h : t < 1 / 2) : stdStep t < 1 / 2 :=
  smoothTransition_lt_half (by linarith)

/-- In the middle the step is `1/2`. -/
theorem stdStep_half : stdStep (1 / 2) = 1 / 2 := by
  rw [stdStep, show (2 : ℝ) * (1 / 2) - 1 / 2 = 1 / 2 by norm_num, smoothTransition_half]

/-- Before the middle the distance from the level grows. -/
theorem stdDepth_lt {t t' : ℝ} (h : t < t') (h' : t' < 1 / 2) : stdDepth t < stdDepth t' := by
  have h₁ := mul_pos (sub_pos.2 h)
    (show 0 < 1 - 2 * stdStep t by linarith [stdStep_lt_half (h.trans h')])
  have h₂ := mul_nonneg (sub_nonneg.2 (stdStep_mono h.le)) (show 0 ≤ 1 - 2 * t' by linarith)
  rw [stdDepth, stdDepth]
  linarith

/-- Before the middle a curve has turned by less than a right angle. -/
theorem cos_pos_of_lt {t : ℝ} (h : t < 1 / 2) : 0 < cos (π * stdStep t) :=
  cos_pos_of_mem_Ioo
    ⟨by nlinarith [pi_pos, stdStep_nonneg t], by nlinarith [pi_pos, stdStep_lt_half h]⟩

/-- In the first half no curve meets another, or itself, at a later time. -/
theorem halfTurn_ne_of_lt {r r' t t' : ℝ} (hr : 0 < r) (h : t < t') (h' : t' < 1 / 2) :
    halfTurn r t ≠ halfTurn r' t' := by
  intro e
  have e₁ : r * cos (π * stdStep t) = r' * cos (π * stdStep t') := congrArg Prod.fst e
  have e₂ : stdDepth t + r / 2 * sin (π * stdStep t) =
      stdDepth t' + r' / 2 * sin (π * stdStep t') := congrArg Prod.snd e
  have hθ : π * stdStep t ≤ π * stdStep t' :=
    mul_le_mul_of_nonneg_left (stdStep_mono h.le) pi_pos.le
  have h₀ : 0 ≤ π * stdStep t := mul_nonneg pi_pos.le (stdStep_nonneg t)
  have h₁ : π * stdStep t' ≤ π / 2 := by nlinarith [pi_pos, stdStep_lt_half h']
  have hc := cos_pos_of_lt h'
  have hcc : cos (π * stdStep t') ≤ cos (π * stdStep t) :=
    cos_le_cos_of_nonneg_of_le_pi h₀ (h₁.trans (by linarith [pi_pos])) hθ
  have hs : sin (π * stdStep t) ≤ sin (π * stdStep t') :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h₁ hθ
  have hs₀ : 0 ≤ sin (π * stdStep t) :=
    sin_nonneg_of_nonneg_of_le_pi h₀ (hθ.trans (h₁.trans (by linarith [pi_pos])))
  have hr' : r ≤ r' := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_lt_mul_of_pos_right hlt hc, mul_le_mul_of_nonneg_left hcc hr.le]
  have := mul_le_mul hr' hs hs₀ (hr.le.trans hr')
  linarith [stdDepth_lt h h']

/-- The first half of a curve is on one side of the vertical line. -/
theorem halfTurn_fst_pos {r t : ℝ} (hr : 0 < r) (h : t < 1 / 2) : 0 < (halfTurn r t).1 :=
  mul_pos hr (cos_pos_of_lt h)

/-- The second half is on the other side. -/
theorem halfTurn_fst_neg {r t : ℝ} (hr : 0 < r) (h : 1 / 2 < t) : (halfTurn r t).1 < 0 := by
  have h' := halfTurn_fst_pos hr (show 1 - t < 1 / 2 by linarith)
  rw [halfTurn_one_sub] at h'
  exact neg_pos.1 h'

/-- In the middle a curve is on the vertical line. -/
theorem halfTurn_half (r : ℝ) : halfTurn r (1 / 2) = (0, stdDepth (1 / 2) + r / 2) := by
  rw [halfTurn, stdStep_half, mul_one_div, cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one]

/-- In the first half the curves are disjoint and embedded. -/
theorem halfTurn_injective_of_lt {r r' t t' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : t < 1 / 2)
    (h' : t' < 1 / 2) (e : halfTurn r t = halfTurn r' t') : r = r' ∧ t = t' := by
  rcases lt_trichotomy t t' with hlt | rfl | hlt
  · exact absurd e (halfTurn_ne_of_lt hr hlt h')
  · exact ⟨mul_right_cancel₀ (cos_pos_of_lt h).ne' (congrArg Prod.fst e), rfl⟩
  · exact absurd e.symm (halfTurn_ne_of_lt hr' hlt h)

/-- **Different curves are disjoint, and each is embedded.** -/
theorem halfTurn_injective {r r' t t' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (e : halfTurn r t = halfTurn r' t') : r = r' ∧ t = t' := by
  have e₁ : (halfTurn r t).1 = (halfTurn r' t').1 := congrArg Prod.fst e
  rcases lt_trichotomy t (1 / 2) with h | rfl | h <;>
    rcases lt_trichotomy t' (1 / 2) with h' | rfl | h'
  · exact halfTurn_injective_of_lt hr hr' h h' e
  · exact absurd (e₁.trans (congrArg Prod.fst (halfTurn_half r'))) (halfTurn_fst_pos hr h).ne'
  · linarith [halfTurn_fst_pos hr h, halfTurn_fst_neg hr' h']
  · exact absurd (e₁.symm.trans (congrArg Prod.fst (halfTurn_half r))) (halfTurn_fst_pos hr' h').ne'
  · rw [halfTurn_half, halfTurn_half] at e
    exact ⟨by linarith [congrArg Prod.snd e], rfl⟩
  · exact absurd (e₁.symm.trans (congrArg Prod.fst (halfTurn_half r))) (halfTurn_fst_neg hr' h').ne
  · linarith [halfTurn_fst_neg hr h, halfTurn_fst_pos hr' h']
  · exact absurd (e₁.trans (congrArg Prod.fst (halfTurn_half r'))) (halfTurn_fst_neg hr h).ne
  · obtain ⟨h₁, h₂⟩ := halfTurn_injective_of_lt hr hr' (t := 1 - t) (t' := 1 - t') (by linarith)
      (by linarith) (by rw [halfTurn_one_sub, halfTurn_one_sub, e])
    exact ⟨h₁, by linarith⟩

/-- The slope of the step. -/
def stdSlope (t : ℝ) : ℝ := deriv stdStep t

/-- It is its derivative. -/
theorem hasDerivAt_stdStep (t : ℝ) : HasDerivAt stdStep (stdSlope t) t :=
  ((contDiff_stdStep (n := 1)).differentiable (by norm_num) t).hasDerivAt

/-- The slope is not negative. -/
theorem stdSlope_nonneg (t : ℝ) : 0 ≤ stdSlope t := stdStep_mono.deriv_nonneg

/-- In the middle the slope is `4`. -/
theorem stdSlope_half : stdSlope (1 / 2) = 4 := by
  have h := smoothTransition_hasDerivAt_half
  rw [show (1 / 2 : ℝ) = 2 * (1 / 2) - 1 / 2 by norm_num] at h
  have := HasDerivAt.comp (1 / 2 : ℝ) (by exact h)
    (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const (1 / 2))
  exact (HasDerivAt.deriv this).trans (by norm_num)

/-- The derivative of the depth. -/
theorem hasDerivAt_stdDepth (t : ℝ) :
    HasDerivAt stdDepth (1 - 2 * stdStep t + stdSlope t * (1 - 2 * t)) t := by
  have h := (hasDerivAt_id t).add
    ((hasDerivAt_stdStep t).mul (((hasDerivAt_id t).const_mul 2).const_sub 1))
  exact h.congr_deriv (by simp only [id]; ring)

/-- **The curves are not tangent to the direction across them**: this is the determinant of the two
velocities, up to sign. -/
theorem halfTurn_transverse {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 < π * stdSlope t * r / 2 +
      (1 - 2 * stdStep t + stdSlope t * (1 - 2 * t)) * cos (π * stdStep t) := by
  have h₀ : 0 ≤ π * stdSlope t * r / 2 := by
    have := mul_nonneg (mul_nonneg pi_pos.le (stdSlope_nonneg t)) hr.le
    linarith
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · refine add_pos_of_nonneg_of_pos h₀ (mul_pos ?_ (cos_pos_of_lt h))
    exact add_pos_of_pos_of_nonneg (by linarith [stdStep_lt_half h])
      (mul_nonneg (stdSlope_nonneg t) (by linarith))
  · rw [stdSlope_half, stdStep_half, show π * (1 / 2) = π / 2 by ring, cos_pi_div_two, mul_zero,
      add_zero]
    positivity
  · have h' : 1 - t < 1 / 2 := by linarith
    have hc := cos_pos_of_lt h'
    have hs := stdStep_lt_half h'
    rw [stdStep_one_sub] at hc hs
    rw [mul_sub, mul_one, cos_pi_sub] at hc
    refine add_pos_of_nonneg_of_pos h₀ (mul_pos_of_neg_of_neg ?_ (neg_pos.1 hc))
    exact add_neg_of_neg_of_nonpos (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos (stdSlope_nonneg t) (by linarith))

/-- The depth is at least the smaller one of the distances from the ends. -/
theorem min_le_stdDepth (t : ℝ) : min t (1 - t) ≤ stdDepth t := by
  have h₀ := stdStep_nonneg t
  have h₁ := stdStep_le_one t
  rcases min_cases t (1 - t) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, stdDepth] <;> nlinarith

/-- The depth is at most `1/2`. -/
theorem stdDepth_le_half (t : ℝ) : stdDepth t ≤ 1 / 2 := by
  rcases le_total t (1 / 2) with h | h
  · have : stdStep t ≤ 1 / 2 := stdStep_half ▸ stdStep_mono h
    rw [stdDepth]
    nlinarith
  · have : 1 / 2 ≤ stdStep t := stdStep_half ▸ stdStep_mono h
    rw [stdDepth]
    nlinarith

end RibbonTangle

end
