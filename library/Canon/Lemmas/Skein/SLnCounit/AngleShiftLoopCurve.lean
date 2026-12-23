/-
A curve once round the vertex.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftLines
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The loop

The leg that is swept round the vertex starts below it, turns up to the right of it, crosses over
it and runs down the line with the coordinate `-1/2`.  Its angle is defined by integration and
increases; at the end it is one turn more than the angle on this line.

## Main definitions

* `Skein.SLnCounit.loopPoint`, `Skein.SLnCounit.loopSq`, `Skein.SLnCounit.loopAngle`: the curve,
  the square of its distance and its angle.

## Main results

* `Skein.SLnCounit.polarPoint_loop`: the curve in polar coordinates.
* `Skein.SLnCounit.deriv_loopAngle_pos`: the angle increases.
* `Skein.SLnCounit.loopAngle_eq_lineAngle`: the angle at the end.
-/

open Real Set RibbonGraphB MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

/-- A lower bound for the derivative of the smooth transition. -/
theorem smoothTransition_mul_le_deriv (x : ℝ) :
    2 * (smoothTransition x * (1 - smoothTransition x)) ≤ deriv smoothTransition x := by
  rcases le_or_gt x 0 with h0 | h0
  · rw [smoothTransition.zero_of_nonpos h0]
    simpa using smoothTransition.monotone.deriv_nonneg
  rcases le_or_gt 1 x with h1 | h1
  · rw [smoothTransition.one_of_one_le h1]
    simpa using smoothTransition.monotone.deriv_nonneg
  have hf : ∀ y : ℝ, 0 < y → HasDerivAt expNegInvGlue (exp (-y⁻¹) * (y⁻¹) ^ 2) y := fun y hy => by
    refine (((hasDerivAt_inv hy.ne').neg).exp.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp
    · filter_upwards [eventually_gt_nhds hy] with z hz
      simp [expNegInvGlue, not_le.2 hz]
  have hg : HasDerivAt (fun y => expNegInvGlue (1 - y))
      (-(exp (-(1 - x)⁻¹) * ((1 - x)⁻¹) ^ 2)) x :=
    ((hf (1 - x) (sub_pos.2 h1)).comp x ((hasDerivAt_id x).const_sub 1)).congr_deriv (by ring)
  have hpos : (0 : ℝ) < exp (-x⁻¹) + exp (-(1 - x)⁻¹) := by positivity
  have e1 : expNegInvGlue x = exp (-x⁻¹) := by simp [expNegInvGlue, not_le.2 h0]
  have e2 : expNegInvGlue (1 - x) = exp (-(1 - x)⁻¹) := by
    simp [expNegInvGlue, not_le.2 h1]
  have hd : HasDerivAt smoothTransition (smoothTransition x * (1 - smoothTransition x) *
      ((x⁻¹) ^ 2 + ((1 - x)⁻¹) ^ 2)) x := by
    refine ((hf x h0).div ((hf x h0).add hg) (smoothTransition.pos_denom x).ne').congr_deriv ?_
    simp only [smoothTransition, Pi.add_apply, e1, e2]
    field_simp
    ring
  rw [hd.deriv, mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (smoothTransition.nonneg x)
    (sub_nonneg.2 (smoothTransition.le_one x)))
  nlinarith [one_le_inv_iff₀.2 ⟨h0, h1.le⟩,
    one_le_inv_iff₀.2 ⟨sub_pos.2 h1, show 1 - x ≤ 1 by linarith⟩]

/-- The derivative of a smooth step is bounded below by the step. -/
theorem smoothStep_mul_le_deriv {a b : ℝ} (h : a < b) (u : ℝ) :
    2 / (b - a) * (smoothStep a b u * (1 - smoothStep a b u)) ≤ deriv (smoothStep a b) u := by
  have hd : HasDerivAt (smoothStep a b)
      (deriv smoothTransition ((u - a) / (b - a)) * (1 / (b - a))) u :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp u
      (((hasDerivAt_id u).sub_const a).div_const (b - a))
  rw [hd.deriv, mul_one_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (smoothTransition_mul_le_deriv _) (sub_pos.2 h).le

/-- The step up beside the vertex. -/
def cupStep (u : ℝ) : ℝ :=
  smoothStep (1 / 4) (5 / 12) u

/-- The step down beside the vertex. -/
def capStep (u : ℝ) : ℝ :=
  smoothStep (11 / 12) 1 u

/-- **The loop**, seen from the vertex, at the time `u` from its start. -/
def loopPoint (u : ℝ) : ℝ × ℝ :=
  (1 / 2 * cupStep u - capStep u,
    -(7 / 60) - u + 2 * (u - 1 / 3) * cupStep u - 2 * (u - 23 / 24) * capStep u)

/-- The first part. -/
theorem loopPoint_of_le {u : ℝ} (h : u ≤ 1 / 4) : loopPoint u = (0, -(7 / 60) - u) := by
  have e1 : cupStep u = 0 := smoothStep_of_le (by norm_num) h
  have e2 : capStep u = 0 := smoothStep_of_le (by norm_num) (h.trans (by norm_num))
  simp [loopPoint, e1, e2]

/-- The part beside the vertex. -/
theorem loopPoint_of_mem {u : ℝ} (h1 : 5 / 12 ≤ u) (h2 : u ≤ 11 / 12) :
    loopPoint u = (1 / 2, u - 47 / 60) := by
  have e1 : cupStep u = 1 := smoothStep_of_ge (by norm_num) h1
  have e2 : capStep u = 0 := smoothStep_of_le (by norm_num) h2
  simp only [loopPoint, e1, e2]
  exact Prod.ext (by ring) (by ring)

/-- The last part. -/
theorem loopPoint_of_ge {u : ℝ} (h : 1 ≤ u) : loopPoint u = (-1 / 2, 17 / 15 - u) := by
  have e1 : cupStep u = 1 := smoothStep_of_ge (by norm_num) (le_trans (by norm_num) h)
  have e2 : capStep u = 1 := smoothStep_of_ge (by norm_num) h
  simp only [loopPoint, e1, e2]
  exact Prod.ext (by ring) (by ring)

/-- The loop crosses over the vertex at a positive height. -/
theorem loopPoint_snd_pos {u : ℝ} (h : u ∈ Icc (11 / 12 : ℝ) 1) : 0 < (loopPoint u).2 := by
  have h0 := smoothStep_nonneg (11 / 12) 1 u
  have h1 := smoothStep_le_one (11 / 12) 1 u
  simp only [loopPoint, cupStep, capStep,
    smoothStep_of_ge (show (1 / 4 : ℝ) < 5 / 12 by norm_num)
      (show (5 / 12 : ℝ) ≤ u by linarith [h.1])]
  nlinarith [h.1, h.2, mul_le_mul_of_nonneg_right (show u - 23 / 24 ≤ 1 / 24 by linarith [h.2]) h0]

/-- Up to the top the loop is right of the vertex. -/
theorem loopPoint_fst_pos {u : ℝ} (h1 : 1 / 4 < u) (h2 : u ≤ 11 / 12) : 0 < (loopPoint u).1 := by
  simp only [loopPoint, cupStep, capStep,
    smoothStep_of_le (show (11 / 12 : ℝ) < 1 by norm_num) h2, sub_zero]
  exact mul_pos (by norm_num) (smoothTransition.pos_of_pos
    (div_pos (sub_pos.2 h1) (by norm_num)))

/-- The loop is smooth. -/
theorem contDiff_loopPoint : ContDiff ℝ ∞ loopPoint := by
  have h1 : ContDiff ℝ ∞ cupStep := contDiff_smoothStep _ _
  have h2 : ContDiff ℝ ∞ capStep := contDiff_smoothStep _ _
  simp only [show loopPoint = fun u => (1 / 2 * cupStep u - capStep u,
    -(7 / 60) - u + 2 * (u - 1 / 3) * cupStep u - 2 * (u - 23 / 24) * capStep u) from rfl]
  fun_prop

/-- The velocity of the loop. -/
theorem hasDerivAt_loopPoint (u : ℝ) : HasDerivAt loopPoint
    (1 / 2 * deriv cupStep u - deriv capStep u,
      -1 + (2 * cupStep u + 2 * (u - 1 / 3) * deriv cupStep u) -
        (2 * capStep u + 2 * (u - 23 / 24) * deriv capStep u)) u := by
  have h1 : HasDerivAt cupStep (deriv cupStep u) u :=
    (((contDiff_smoothStep (1 / 4) (5 / 12)).differentiable (by simp)) u).hasDerivAt
  have h2 : HasDerivAt capStep (deriv capStep u) u :=
    (((contDiff_smoothStep (11 / 12) 1).differentiable (by simp)) u).hasDerivAt
  have hl : ∀ a : ℝ, HasDerivAt (fun u : ℝ => 2 * (u - a)) (2 * 1) u := fun a =>
    ((hasDerivAt_id u).sub_const a).const_mul 2
  refine ((h1.const_mul (1 / 2)).sub h2).prodMk
    (((((hasDerivAt_id u).const_sub (-(7 / 60))).add ((hl _).mul h1)).sub
      ((hl _).mul h2)).congr_deriv ?_)
  ring

/-- The square of the distance of the loop, kept positive before its start. -/
def loopSq (u : ℝ) : ℝ :=
  (loopPoint u).1 ^ 2 + (loopPoint u).2 ^ 2 + (1 - smoothStep (-1 / 20) 0 u)

/-- From the start on it is the square of the distance. -/
theorem loopSq_of_nonneg {u : ℝ} (h : 0 ≤ u) :
    loopSq u = (loopPoint u).1 ^ 2 + (loopPoint u).2 ^ 2 := by
  simp [loopSq, smoothStep_of_ge (show (-1 / 20 : ℝ) < 0 by norm_num) h]

/-- The loop does not pass through the vertex. -/
theorem loopSq_pos (u : ℝ) : 0 < loopSq u := by
  have hb := smoothStep_le_one (-1 / 20) 0 u
  have s1 := sq_nonneg (loopPoint u).1
  have s2 := sq_nonneg (loopPoint u).2
  rcases le_or_gt u (1 / 4) with h | h
  · rcases le_or_gt u (-1 / 20) with h' | h'
    · simp only [loopSq, smoothStep_of_le (show (-1 / 20 : ℝ) < 0 by norm_num) h']
      linarith
    · rw [loopSq, loopPoint_of_le h]
      simp only
      nlinarith
  · rcases le_or_gt u (11 / 12) with h' | h'
    · have := pow_pos (loopPoint_fst_pos h h') 2
      simp only [loopSq]
      linarith
    · rcases le_or_gt u 1 with h'' | h''
      · have := pow_pos (loopPoint_snd_pos ⟨h'.le, h''⟩) 2
        simp only [loopSq]
        linarith
      · rw [loopSq, loopPoint_of_ge h''.le]
        simp only
        nlinarith

/-- The square of the distance is smooth. -/
theorem contDiff_loopSq : ContDiff ℝ ∞ loopSq :=
  ((contDiff_loopPoint.fst.pow 2).add (contDiff_loopPoint.snd.pow 2)).add
    (contDiff_const.sub (contDiff_smoothStep _ _))

/-- The angular speed of the loop. -/
def loopTurn (u : ℝ) : ℝ :=
  ((loopPoint u).1 * (deriv loopPoint u).2 - (loopPoint u).2 * (deriv loopPoint u).1) / loopSq u

/-- The angular speed is smooth. -/
theorem contDiff_loopTurn : ContDiff ℝ ∞ loopTurn := by
  have hd : ContDiff ℝ ∞ (deriv loopPoint) := (contDiff_infty_iff_deriv.1 contDiff_loopPoint).2
  exact ((contDiff_loopPoint.fst.mul hd.snd).sub (contDiff_loopPoint.snd.mul hd.fst)).div
    contDiff_loopSq fun u => (loopSq_pos u).ne'

/-- In the first part the loop does not turn. -/
theorem loopTurn_of_lt {u : ℝ} (h : u < 1 / 4) : loopTurn u = 0 := by
  have hev : loopPoint =ᶠ[𝓝 u] fun u => ((0 : ℝ), -(7 / 60) - u) := by
    filter_upwards [eventually_lt_nhds h] with v hv using loopPoint_of_le hv.le
  rw [loopTurn, loopPoint_of_le h.le, hev.deriv_eq,
    ((hasDerivAt_const u (0 : ℝ)).prodMk ((hasDerivAt_id' u).const_sub (-(7 / 60)))).deriv]
  simp

/-- **After the first part the loop turns with positive speed.** -/
theorem loopTurn_pos {u : ℝ} (h : 1 / 4 < u) : 0 < loopTurn u := by
  refine div_pos ?_ (loopSq_pos u)
  rw [(hasDerivAt_loopPoint u).deriv]
  rcases le_or_gt u (11 / 12) with h' | h'
  · have e2 : capStep u = 0 := smoothStep_of_le (by norm_num) h'
    have e2' : deriv capStep u = 0 := by
      have hmin : IsLocalMin capStep u := Filter.Eventually.of_forall fun v => by
        rw [e2]
        exact smoothStep_nonneg _ _ _
      exact hmin.deriv_eq_zero
    simp only [loopPoint, e2, e2']
    have hS : 0 < cupStep u := smoothTransition.pos_of_pos (div_pos (sub_pos.2 h) (by norm_num))
    have hS1 : cupStep u ≤ 1 := smoothStep_le_one _ _ _
    have hlow : 12 * (cupStep u * (1 - cupStep u)) ≤ deriv cupStep u := by
      refine le_of_eq_of_le ?_ (smoothStep_mul_le_deriv (show (1 / 4 : ℝ) < 5 / 12 by norm_num) u)
      rw [cupStep]
      norm_num
    have d1 : 0 ≤ deriv cupStep u :=
      le_trans (mul_nonneg (by norm_num) (mul_nonneg hS.le (sub_nonneg.2 hS1))) hlow
    nlinarith [mul_le_mul_of_nonneg_left (show (11 / 30 : ℝ) ≤ u + 7 / 60 by linarith) d1,
      pow_pos hS 2]
  · have e1 : cupStep u = 1 := smoothStep_of_ge (by norm_num) (by linarith)
    have e1' : deriv cupStep u = 0 := by
      have hmax : IsLocalMax cupStep u := Filter.Eventually.of_forall fun v => by
        rw [e1]
        exact smoothStep_le_one _ _ _
      exact hmax.deriv_eq_zero
    simp only [loopPoint, e1, e1']
    have hlow : 24 * (capStep u * (1 - capStep u)) ≤ deriv capStep u := by
      refine le_of_eq_of_le ?_ (smoothStep_mul_le_deriv (show (11 / 12 : ℝ) < 1 by norm_num) u)
      rw [capStep]
      norm_num
    have h0 : 0 ≤ capStep u * (1 - capStep u) :=
      mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
    refine lt_of_lt_of_eq (show 0 < 1 / 2 - 2 * (capStep u * (1 - capStep u)) +
      7 / 40 * deriv capStep u by linarith) ?_
    ring

/-- **The angle of the loop.** -/
def loopAngle (u : ℝ) : ℝ :=
  -(π / 2) + ∫ x in (0 : ℝ)..u, loopTurn x

/-- The derivative of the angle. -/
theorem hasDerivAt_loopAngle (u : ℝ) : HasDerivAt loopAngle (loopTurn u) u :=
  ((contDiff_loopTurn.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add _

/-- The angle is smooth. -/
theorem contDiff_loopAngle : ContDiff ℝ ∞ loopAngle :=
  contDiff_infty_iff_deriv.2 ⟨fun u => (hasDerivAt_loopAngle u).differentiableAt,
    (funext fun u => (hasDerivAt_loopAngle u).deriv : deriv loopAngle = loopTurn) ▸
      contDiff_loopTurn⟩

/-- In the first part the angle is constant. -/
theorem loopAngle_of_le {u : ℝ} (h : u ≤ 1 / 4) : loopAngle u = -(π / 2) := by
  have h0 : loopAngle 0 = -(π / 2) := by simp [loopAngle]
  rw [← h0]
  refine (convex_Iic (1 / 4 : ℝ)).is_const_of_fderivWithin_eq_zero
    (contDiff_loopAngle.differentiable (by simp)).differentiableOn (fun x hx => ?_)
    (mem_Iic.2 h) (by norm_num)
  have hzero : loopTurn x = 0 := by
    rcases eq_or_lt_of_le (mem_Iic.1 hx) with rfl | hlt
    · have hc : Continuous loopTurn := contDiff_loopTurn.continuous
      refine tendsto_nhds_unique (hc.continuousWithinAt (s := Iio (1 / 4)))
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy using (loopTurn_of_lt hy).symm
    · exact loopTurn_of_lt hlt
  have := ((hasDerivAt_loopAngle x).hasFDerivAt.hasFDerivWithinAt
    (s := Iic (1 / 4))).fderivWithin (uniqueDiffOn_Iic _ x hx)
  rw [this, hzero]
  simp

/-- **After the first part the angle increases with positive speed.** -/
theorem deriv_loopAngle_pos {u : ℝ} (h : 1 / 4 < u) : 0 < deriv loopAngle u := by
  rw [(hasDerivAt_loopAngle u).deriv]
  exact loopTurn_pos h

/-- After the first part the angle increases. -/
theorem strictMonoOn_loopAngle : StrictMonoOn loopAngle (Ici (1 / 4)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_loopAngle.continuous.continuousOn
    fun u hu => deriv_loopAngle_pos (by simpa using hu)

/-- The angle increases. -/
theorem monotone_loopAngle : Monotone loopAngle := by
  refine monotone_of_deriv_nonneg (contDiff_loopAngle.differentiable (by simp)) fun u => ?_
  rw [(hasDerivAt_loopAngle u).deriv]
  rcases lt_trichotomy u (1 / 4) with h | rfl | h
  · exact (loopTurn_of_lt h).ge
  · exact ge_of_tendsto (contDiff_loopTurn.continuous.continuousWithinAt (s := Ioi (1 / 4)))
      (eventually_nhdsWithin_of_forall fun y hy => (loopTurn_pos hy).le)
  · exact (loopTurn_pos h).le

/-- **The loop in polar coordinates.** -/
theorem polarPoint_loop {u : ℝ} (hu : 0 ≤ u) :
    polarPoint √(loopSq u) (loopAngle u) = loopPoint u := by
  set a : ℝ → ℝ := fun u =>
    (loopPoint u).1 * cos (loopAngle u) + (loopPoint u).2 * sin (loopAngle u) with ha
  have hconst : a u / √(loopSq u) = a 0 / √(loopSq 0) := by
    refine (constant_of_has_deriv_right_zero (f := fun u => a u / √(loopSq u)) (a := 0) (b := u)
      ?_ ?_ u (right_mem_Icc.2 hu))
    · refine Continuous.continuousOn (Continuous.div ?_ contDiff_loopSq.continuous.sqrt
        fun x => (sqrt_pos.2 (loopSq_pos x)).ne')
      exact (contDiff_loopPoint.continuous.fst.mul
        (continuous_cos.comp contDiff_loopAngle.continuous)).add
          (contDiff_loopPoint.continuous.snd.mul
            (continuous_sin.comp contDiff_loopAngle.continuous))
    · rintro x ⟨hx, -⟩
      have hP := hasDerivAt_loopPoint x
      set d := deriv loopPoint x
      have hd : HasDerivAt loopPoint d x := (contDiff_loopPoint.differentiable (by simp) x).hasDerivAt
      have hX : HasDerivAt (fun u => (loopPoint u).1) d.1 x :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hd
      have hY : HasDerivAt (fun u => (loopPoint u).2) d.2 x :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hd
      have hA := hasDerivAt_loopAngle x
      have hQ : HasDerivWithinAt loopSq
          (2 * (loopPoint x).1 * d.1 + 2 * (loopPoint x).2 * d.2) (Ici x) x := by
        refine (((hX.pow 2).add (hY.pow 2)).congr_deriv (by ring)).hasDerivWithinAt.congr
          (fun y hy => loopSq_of_nonneg (hx.trans hy)) (loopSq_of_nonneg hx)
      have hq := sqrt_pos.2 (loopSq_pos x)
      have hdiv := (((hX.mul hA.cos).add (hY.mul hA.sin)).hasDerivWithinAt (s := Ici x)).div
        (hQ.sqrt (loopSq_pos x).ne') hq.ne'
      refine hdiv.congr_deriv ?_
      have hsq := sq_sqrt (loopSq_pos x).le
      have hQ0 := loopSq_of_nonneg hx
      simp only [Pi.add_apply, Pi.mul_apply, loopTurn]
      set q := √(loopSq x)
      have hQne := (loopSq_pos x).ne'
      field_simp
      rw [hsq, hQ0]
      ring
  have h0 : a 0 / √(loopSq 0) = 1 := by
    simp only [ha, loopSq_of_nonneg le_rfl, loopPoint_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num),
      loopAngle_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
    norm_num [Real.sqrt_sq]
  rw [h0, div_eq_one_iff_eq (sqrt_pos.2 (loopSq_pos u)).ne'] at hconst
  have hsq : √(loopSq u) ^ 2 = (loopPoint u).1 ^ 2 + (loopPoint u).2 ^ 2 := by
    rw [sq_sqrt (loopSq_pos u).le, loopSq_of_nonneg hu]
  set X := (loopPoint u).1
  set Y := (loopPoint u).2
  set c := cos (loopAngle u)
  set s := sin (loopAngle u)
  have hcs : s ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  have hb : -X * s + Y * c = 0 := by
    have : (-X * s + Y * c) ^ 2 = 0 := by
      have ha' : X * c + Y * s = √(loopSq u) := hconst
      linear_combination (X ^ 2 + Y ^ 2) * hcs - hsq -
        (X * c + Y * s + √(loopSq u)) * ha'
    exact (pow_eq_zero_iff two_ne_zero).1 this
  have ha' : X * c + Y * s = √(loopSq u) := hconst
  refine Prod.ext ?_ ?_
  · show √(loopSq u) * c = X
    linear_combination X * hcs + s * hb - c * ha'
  · show √(loopSq u) * s = Y
    linear_combination Y * hcs - c * hb - s * ha'

/-- The signs of the cosine and the sine of the angle are those of the coordinates. -/
theorem loopAngle_sign {u : ℝ} (hu : 0 ≤ u) :
    (0 < (loopPoint u).1 ↔ 0 < cos (loopAngle u)) ∧
      (0 < (loopPoint u).2 ↔ 0 < sin (loopAngle u)) ∧
      ((loopPoint u).1 < 0 ↔ cos (loopAngle u) < 0) := by
  have hq := sqrt_pos.2 (loopSq_pos u)
  rw [← polarPoint_loop hu, polarPoint]
  exact ⟨mul_pos_iff_of_pos_left hq, mul_pos_iff_of_pos_left hq,
    ⟨fun h => neg_of_mul_neg_right h hq.le, fun h => mul_neg_of_pos_of_neg hq h⟩⟩

/-- Up to the top the angle lies in the right half turn. -/
theorem loopAngle_mem_right {u : ℝ} (h : u ≤ 11 / 12) :
    loopAngle u ∈ Ico (-(π / 2)) (π / 2) := by
  have hlow : ∀ x, -(π / 2) ≤ loopAngle x := fun x => by
    rcases le_or_gt x (1 / 4) with hx | hx
    · exact (loopAngle_of_le hx).ge
    · exact (loopAngle_of_le le_rfl).ge.trans (monotone_loopAngle hx.le)
  refine ⟨hlow u, not_le.1 fun hle => ?_⟩
  have h0 : loopAngle (1 / 4) = -(π / 2) := loopAngle_of_le le_rfl
  rcases le_or_gt u (1 / 4) with h' | h'
  · linarith [loopAngle_of_le h', pi_pos]
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc h'.le contDiff_loopAngle.continuous.continuousOn
    ⟨show loopAngle (1 / 4) ≤ π / 2 by linarith [pi_pos], hle⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · linarith [pi_pos]
  · have := (loopAngle_sign (show 0 ≤ x by linarith)).1.1 (loopPoint_fst_pos hx1 (hx.2.trans h))
    simp [e] at this

/-- Up to the end of the crossing the angle is less than `π`. -/
theorem loopAngle_lt_pi {u : ℝ} (h : u ≤ 1) : loopAngle u < π := by
  refine not_le.1 fun hle => ?_
  rcases le_or_gt u (11 / 12) with h' | h'
  · linarith [(loopAngle_mem_right h').2, pi_pos]
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc h'.le contDiff_loopAngle.continuous.continuousOn
    ⟨show loopAngle (11 / 12) ≤ π by linarith [(loopAngle_mem_right le_rfl).2, pi_pos], hle⟩
  have := (loopAngle_sign (show 0 ≤ x by linarith [hx.1])).2.1.1
    (loopPoint_snd_pos ⟨hx.1, hx.2.trans h⟩)
  simp [e] at this

/-- After the crossing the angle lies in the left half turn. -/
theorem loopAngle_mem_left {u : ℝ} (h : 1 ≤ u) : loopAngle u ∈ Ioo (π / 2) (3 * π / 2) := by
  have hneg : ∀ x, 1 ≤ x → cos (loopAngle x) < 0 := fun x hx =>
    (loopAngle_sign (zero_le_one.trans hx)).2.2.1 (by norm_num [loopPoint_of_ge hx])
  have h1 : π / 2 < loopAngle 1 ∧ loopAngle 1 < π := by
    refine ⟨not_le.1 fun hle => (hneg 1 le_rfl).not_ge (cos_nonneg_of_mem_Icc ⟨?_, hle⟩),
      loopAngle_lt_pi le_rfl⟩
    linarith [(loopAngle_mem_right le_rfl).1,
      monotone_loopAngle (show (11 / 12 : ℝ) ≤ 1 by norm_num)]
  refine ⟨h1.1.trans_le (monotone_loopAngle h), not_le.1 fun hle => ?_⟩
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc h contDiff_loopAngle.continuous.continuousOn
    ⟨show loopAngle 1 ≤ 3 * π / 2 by linarith [h1.2, pi_pos], hle⟩
  have hc : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  have := hneg x hx.1
  rw [e, hc] at this
  exact lt_irrefl _ this

/-- Under the vertex the loop is deep. -/
theorem loopPoint_snd_lt {u : ℝ} (h : u ∈ Ioo (1 / 4 : ℝ) (5 / 12)) :
    (loopPoint u).2 < -(11 / 30) := by
  have e2 : capStep u = 0 := smoothStep_of_le (by norm_num) (by linarith [h.2])
  simp only [loopPoint, e2]
  rcases le_or_gt u (1 / 3) with hu | hu
  · nlinarith [h.1, smoothStep_nonneg (1 / 4) (5 / 12) u, show cupStep u = smoothStep _ _ u from rfl]
  · nlinarith [h.2, smoothStep_le_one (1 / 4) (5 / 12) u,
      show cupStep u = smoothStep _ _ u from rfl]

/-- Over the vertex the loop is high. -/
theorem lt_loopPoint_snd {u : ℝ} (h : u ∈ Ioo (11 / 12 : ℝ) 1) : 2 / 15 < (loopPoint u).2 := by
  have e1 : cupStep u = 1 := smoothStep_of_ge (by norm_num) (by linarith [h.1])
  simp only [loopPoint, e1]
  rcases le_or_gt u (23 / 24) with hu | hu
  · nlinarith [h.1, smoothStep_nonneg (11 / 12) 1 u, show capStep u = smoothStep _ _ u from rfl]
  · nlinarith [h.2, smoothStep_le_one (11 / 12) 1 u, show capStep u = smoothStep _ _ u from rfl]

/-- The loop keeps away from the vertex. -/
theorem le_loopSq {u : ℝ} (h : 1 / 4 ≤ u) : (2 / 15) ^ 2 ≤ loopSq u := by
  rw [loopSq_of_nonneg (by linarith)]
  have s1 := sq_nonneg (loopPoint u).1
  rcases le_or_gt u (11 / 12) with h1 | h1
  · rcases eq_or_lt_of_le h with rfl | h0
    · norm_num [loopPoint_of_le]
    rcases lt_or_ge u (5 / 12) with h2 | h2
    · nlinarith [loopPoint_snd_lt ⟨h0, h2⟩]
    · norm_num [loopPoint_of_mem h2 h1]
      nlinarith
  · rcases lt_or_ge u 1 with h2 | h2
    · nlinarith [lt_loopPoint_snd ⟨h1, h2⟩]
    · norm_num [loopPoint_of_ge h2]
      nlinarith

/-- Until it has reached the line the loop stays at bounded height. -/
theorem abs_loopPoint_snd_lt {u : ℝ} (h : u ∈ Icc (0 : ℝ) (4 / 3)) :
    |(loopPoint u).2| < 3 / 4 := by
  have a0 : 0 ≤ cupStep u := smoothStep_nonneg _ _ _
  have a1 : cupStep u ≤ 1 := smoothStep_le_one _ _ _
  have b0 : 0 ≤ capStep u := smoothStep_nonneg _ _ _
  have b1 : capStep u ≤ 1 := smoothStep_le_one _ _ _
  rw [abs_lt]
  rcases le_or_gt u (1 / 4) with h0 | h0
  · simp only [loopPoint_of_le h0]
    constructor <;> linarith [h.1]
  rcases le_or_gt u (5 / 12) with h1 | h1
  · have e2 : capStep u = 0 := smoothStep_of_le (by norm_num) (by linarith)
    simp only [loopPoint, e2]
    constructor <;> nlinarith [
      mul_le_mul_of_nonneg_right (show u - 1 / 3 ≤ 1 / 12 by linarith) a0,
      mul_le_mul_of_nonneg_right (show -(1 / 12) ≤ u - 1 / 3 by linarith) a0]
  rcases le_or_gt u 1 with h2 | h2
  · have e1 : cupStep u = 1 := smoothStep_of_ge (by norm_num) h1.le
    rcases le_or_gt u (11 / 12) with h3 | h3
    · simp only [loopPoint_of_mem h1.le h3]
      constructor <;> linarith
    · simp only [loopPoint, e1]
      constructor <;> nlinarith [
        mul_le_mul_of_nonneg_right (show u - 23 / 24 ≤ 1 / 24 by linarith) b0,
        mul_le_mul_of_nonneg_right (show -(1 / 24) ≤ u - 23 / 24 by linarith) b0]
  · simp only [loopPoint_of_ge h2.le]
    constructor <;> linarith [h.2]

/-- The horizontal coordinate of the loop is at most `1/2` in absolute value. -/
theorem abs_loopPoint_fst_le (u : ℝ) : |(loopPoint u).1| ≤ 1 / 2 := by
  have a0 : 0 ≤ cupStep u := smoothStep_nonneg _ _ _
  have a1 : cupStep u ≤ 1 := smoothStep_le_one _ _ _
  have b0 : 0 ≤ capStep u := smoothStep_nonneg _ _ _
  have b1 : capStep u ≤ 1 := smoothStep_le_one _ _ _
  rw [abs_le]
  rcases le_or_gt u (5 / 12) with h | h
  · have e2 : capStep u = 0 := smoothStep_of_le (by norm_num) (by linarith)
    simp only [loopPoint, e2]
    constructor <;> linarith
  · have e1 : cupStep u = 1 := smoothStep_of_ge (by norm_num) h.le
    simp only [loopPoint, e1]
    constructor <;> linarith

/-- Until it has reached the line the loop stays near the vertex. -/
theorem sq_loopPoint_lt_one {u : ℝ} (h : u ∈ Icc (0 : ℝ) (4 / 3)) :
    (loopPoint u).1 ^ 2 + (loopPoint u).2 ^ 2 < 1 := by
  nlinarith [abs_lt.1 (abs_loopPoint_snd_lt h), abs_le.1 (abs_loopPoint_fst_le u)]

/-- The angle stays within one turn above the downward direction. -/
theorem loopAngle_mem (u : ℝ) : loopAngle u ∈ Ico (-(π / 2)) (3 * π / 2) := by
  constructor
  · rcases le_or_gt u (1 / 4) with hu | hu
    · exact (loopAngle_of_le hu).ge
    · exact (loopAngle_of_le le_rfl).ge.trans (monotone_loopAngle hu.le)
  · rcases le_or_gt u 1 with hu | hu
    · linarith [loopAngle_lt_pi hu, pi_pos]
    · exact (loopAngle_mem_left hu.le).2

/-- **On the line the angle is one turn more than that of the ray.** -/
theorem loopAngle_eq_rayAngle {s : ℝ} (h : 1 < s) :
    loopAngle (s + 2 / 15) = rayAngle (-1 / 2) (s - 1) + 2 * π := by
  have hT := loopAngle_mem_left (show (1 : ℝ) ≤ s + 2 / 15 by linarith)
  have hA := rayAngle_mem_of_neg (show (-1 / 2 : ℝ) < 0 by norm_num) (sub_pos.2 h)
  have hp : polarPoint √((-1 / 2) ^ 2 + (s - 1) ^ 2) (rayAngle (-1 / 2) (s - 1)) =
      polarPoint √(loopSq (s + 2 / 15)) (loopAngle (s + 2 / 15)) := by
    rw [polarPoint_loop (by linarith), loopPoint_of_ge (by linarith),
      polarPoint_rayAngle (by linarith)]
    exact Prod.ext rfl (by ring)
  obtain ⟨-, k, hk⟩ := eq_of_polarPoint_eq (sqrt_pos.2 (by positivity))
    (sqrt_pos.2 (loopSq_pos _)) hp
  have hk1 : k = -1 := by
    have a : k < 0 := by
      by_contra hc
      have : (0 : ℝ) ≤ k := by exact_mod_cast not_lt.1 hc
      nlinarith [hT.1, hA.2, pi_pos]
    have b : -2 < k := by
      by_contra hc
      have : (k : ℝ) ≤ -2 := by exact_mod_cast not_lt.1 hc
      nlinarith [hT.2, hA.1, pi_pos]
    omega
  rw [hk1] at hk
  push_cast at hk
  linarith

/-- **At the end the angle is one turn more than the angle on the line.** -/
theorem loopAngle_eq_lineAngle {s : ℝ} (h : 21 / 20 ≤ s) :
    loopAngle (s + 2 / 15) = lineAngle (-1 / 2) s + 2 * π := by
  rw [loopAngle_eq_rayAngle (by linarith), lineAngle, lineGap_of_ge h]

end Skein.SLnCounit

end
