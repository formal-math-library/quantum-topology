import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smoothed ramps

The primitive of the smooth transition is a smoothed positive part `x ↦ max x 0`, equal to it
outside `(-1, 1)`. The difference of two of these is a smooth step from `0` to `1` that is
exactly linear away from two short intervals, and in them the slopes of a rising step and of a
falling one add up to a constant.
-/

noncomputable section

open Real Set intervalIntegral
open scoped ContDiff

namespace Canon.Braiding

/-- The slope of the smoothed positive part. -/
def rampSlope (x : ℝ) : ℝ := smoothTransition ((x + 1) / 2)

theorem rampSlope_eq_zero {x : ℝ} (h : x ≤ -1) : rampSlope x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem rampSlope_pos {x : ℝ} (h : -1 < x) : 0 < rampSlope x :=
  smoothTransition.pos_of_pos (by linarith)

theorem rampSlope_eq_one {x : ℝ} (h : 1 ≤ x) : rampSlope x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem rampSlope_lt_one {x : ℝ} (h : x < 1) : rampSlope x < 1 :=
  smoothTransition.lt_one_of_lt_one (by linarith)

theorem rampSlope_add_neg (x : ℝ) : rampSlope x + rampSlope (-x) = 1 := by
  have e : (-x + 1) / 2 = 1 - (x + 1) / 2 := by ring
  have h := smoothTransition.pos_denom ((x + 1) / 2)
  simp only [rampSlope, e, smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - (x + 1) / 2)), ← add_div, div_self h.ne']

theorem contDiff_rampSlope : ContDiff ℝ ∞ rampSlope :=
  smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

/-- The smoothed positive part. -/
def ramp (x : ℝ) : ℝ := ∫ y in (-1 : ℝ)..x, rampSlope y

theorem hasDerivAt_ramp (x : ℝ) : HasDerivAt ramp (rampSlope x) x :=
  (contDiff_rampSlope.continuous.integral_hasStrictDerivAt _ _).hasDerivAt

theorem contDiff_ramp : ContDiff ℝ ∞ ramp := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_ramp x).differentiableAt, ?_⟩
  rw [show deriv ramp = rampSlope from funext fun x => (hasDerivAt_ramp x).deriv]
  exact contDiff_rampSlope

theorem ramp_eq_zero {x : ℝ} (h : x ≤ -1) : ramp x = 0 := by
  refine integral_zero_ae (MeasureTheory.ae_of_all _ fun y hy => rampSlope_eq_zero ?_)
  rw [uIoc_of_ge h] at hy
  exact hy.2

theorem ramp_sub_ramp_neg (x : ℝ) : ramp x - ramp (-x) = x := by
  let g : ℝ → ℝ := fun y => ramp y - ramp (-y) - y
  have hg : ∀ y, HasDerivAt g 0 y := fun y => by
    have := ((hasDerivAt_ramp y).sub ((hasDerivAt_ramp (-y)).comp y (hasDerivAt_neg y))).sub
      (hasDerivAt_id y)
    convert! this using 1
    have := rampSlope_add_neg y
    linarith
  have := is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt) (fun y => (hg y).deriv) x 0
  simp only [g, neg_zero, sub_self, sub_zero] at this
  linarith

theorem ramp_eq_self {x : ℝ} (h : 1 ≤ x) : ramp x = x := by
  have := ramp_sub_ramp_neg x
  rw [ramp_eq_zero (by linarith : -x ≤ -1), sub_zero] at this
  exact this

/-- A smooth step from `0` to `1` over `[-e, 1 + e]`, with slope one on `[e, 1 - e]`. -/
def step (e x : ℝ) : ℝ := e * (ramp (x / e) - ramp ((x - 1) / e))

/-- The slope of the smooth step. -/
def stepSlope (e x : ℝ) : ℝ := rampSlope (x / e) - rampSlope ((x - 1) / e)

variable {e : ℝ}

theorem hasDerivAt_step (he : e ≠ 0) (x : ℝ) : HasDerivAt (step e) (stepSlope e x) x := by
  have := (((hasDerivAt_ramp (x / e)).comp x ((hasDerivAt_id x).div_const e)).sub
    ((hasDerivAt_ramp ((x - 1) / e)).comp x
      (((hasDerivAt_id x).sub_const 1).div_const e))).const_mul e
  convert! this using 1
  simp only [stepSlope]
  field_simp

theorem contDiff_step : ContDiff ℝ ∞ (step e) :=
  contDiff_const.mul ((contDiff_ramp.comp (contDiff_id.div_const e)).sub
    (contDiff_ramp.comp ((contDiff_id.sub contDiff_const).div_const e)))

theorem stepSlope_nonneg (he : 0 < e) (x : ℝ) : 0 ≤ stepSlope e x := by
  have hm : Monotone rampSlope := fun a b hab => smoothTransition.monotone (by linarith)
  exact sub_nonneg.2 (hm (by gcongr; linarith))

theorem stepSlope_pos (he : 0 < e) (he' : e < 1 / 2) {x : ℝ} (hx : -e < x) (hx' : x < 1 + e) :
    0 < stepSlope e x := by
  rcases lt_or_ge x e with h | h
  · have h1 : (x - 1) / e ≤ -1 := by
      rw [div_le_iff₀ he]; linarith
    have h2 : -1 < x / e := by rw [lt_div_iff₀ he]; linarith
    simpa [stepSlope, rampSlope_eq_zero h1] using rampSlope_pos h2
  · have h1 : 1 ≤ x / e := by rw [le_div_iff₀ he]; linarith
    have h2 : (x - 1) / e < 1 := by rw [div_lt_iff₀ he]; linarith
    simpa [stepSlope, rampSlope_eq_one h1] using rampSlope_lt_one h2

theorem monotone_step (he : 0 < e) : Monotone (step e) :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_step he.ne' x).differentiableAt) fun x => by
    rw [(hasDerivAt_step he.ne' x).deriv]; exact stepSlope_nonneg he x

theorem step_eq_zero (he : 0 < e) {x : ℝ} (hx : x ≤ -e) : step e x = 0 := by
  have h1 : x / e ≤ -1 := by rw [div_le_iff₀ he]; linarith
  have h2 : (x - 1) / e ≤ -1 := by rw [div_le_iff₀ he]; linarith
  simp [step, ramp_eq_zero h1, ramp_eq_zero h2]

theorem step_eq_one (he : 0 < e) {x : ℝ} (hx : 1 + e ≤ x) : step e x = 1 := by
  have h1 : 1 ≤ x / e := by rw [le_div_iff₀ he]; linarith
  have h2 : 1 ≤ (x - 1) / e := by rw [le_div_iff₀ he]; linarith
  rw [step, ramp_eq_self h1, ramp_eq_self h2]
  field_simp
  ring

theorem step_nonneg (he : 0 < e) (x : ℝ) : 0 ≤ step e x := by
  rcases le_total x (-e) with h | h
  · rw [step_eq_zero he h]
  · rw [← step_eq_zero he le_rfl]; exact monotone_step he h

theorem step_le_one (he : 0 < e) (x : ℝ) : step e x ≤ 1 := by
  rcases le_total x (1 + e) with h | h
  · rw [← step_eq_one he le_rfl]; exact monotone_step he h
  · rw [step_eq_one he h]

theorem step_eq_self (he : 0 < e) {x : ℝ} (hx : e ≤ x) (hx' : x ≤ 1 - e) : step e x = x := by
  have h1 : 1 ≤ x / e := by rw [le_div_iff₀ he]; linarith
  have h2 : (x - 1) / e ≤ -1 := by rw [div_le_iff₀ he]; linarith
  rw [step, ramp_eq_self h1, ramp_eq_zero h2]
  field_simp
  ring

theorem step_pos (he : 0 < e) (he' : e < 1 / 2) {x : ℝ} (hx : -e < x) : 0 < step e x := by
  have hy : min x e ∈ Ioc (-e) e := ⟨lt_min hx (by linarith), min_le_right _ _⟩
  have hm : StrictMonoOn (step e) (Icc (-e) e) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_step.continuous.continuousOn fun y hy => by
      rw [interior_Icc] at hy
      rw [(hasDerivAt_step he.ne' y).deriv]
      exact stepSlope_pos he he' hy.1 (by linarith [hy.2])
  calc 0 = step e (-e) := (step_eq_zero he le_rfl).symm
    _ < step e (min x e) := hm ⟨le_rfl, by linarith⟩ ⟨hy.1.le, hy.2⟩ hy.1
    _ ≤ step e x := monotone_step he (min_le_left _ _)

theorem step_le_of_le (he : 0 < e) (he' : e ≤ 1 / 2) {x : ℝ} (hx : x ≤ e) : step e x ≤ e :=
  (monotone_step he hx).trans_eq (step_eq_self he le_rfl (by linarith))

theorem stepSlope_add_neg (he : 0 < e) (he' : e ≤ 1 / 2) {x : ℝ} (hx : |x| ≤ e) :
    stepSlope e x + stepSlope e (-x) = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have a : (x - 1) / e ≤ -1 := by rw [div_le_iff₀ he]; linarith
  have b : (-x - 1) / e ≤ -1 := by rw [div_le_iff₀ he]; linarith
  simp only [stepSlope, rampSlope_eq_zero a, rampSlope_eq_zero b, sub_zero, neg_div]
  exact rampSlope_add_neg _

theorem stepSlope_eq_one (he : 0 < e) {x : ℝ} (hx : e ≤ x) (hx' : x ≤ 1 - e) :
    stepSlope e x = 1 := by
  have h1 : 1 ≤ x / e := by rw [le_div_iff₀ he]; linarith
  have h2 : (x - 1) / e ≤ -1 := by rw [div_le_iff₀ he]; linarith
  simp [stepSlope, rampSlope_eq_one h1, rampSlope_eq_zero h2]

end Canon.Braiding
