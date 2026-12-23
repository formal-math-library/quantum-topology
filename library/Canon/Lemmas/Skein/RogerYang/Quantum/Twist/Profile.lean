/-
The radius, the step and the spiral with which a full turn of a strand is drawn.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The profiles of a turned resolution

In polar coordinates a resolution is the band with the even radius `innerRadius`, the angle
`± π / 2 * (1 - middleStep)` and the height `-middleStep`, which is straight for `1 / 8 ≤ |x|`.
After a full turn of the upper strand it is turned by the angle `spiralTurn`, which is constant
near the middle, so that the two halves cross over the second axis at the radius `1 / 2`.  Near
the crossing the two halves make the angles `± crossAngle (|x| - 1 / 2)` with that axis.

## Main definitions

* `Skein.RogerYang.Quantum.innerRadius`, `middleStep`, `spiralTurn`, `crossAngle`.
-/

open scoped ContDiff Topology
open Set Real

noncomputable section

namespace Skein.RogerYang.Quantum

/-- The smooth transition is symmetric about the middle. -/
private theorem transition_one_sub (x : ℝ) :
    smoothTransition (1 - x) = 1 - smoothTransition x := by
  rw [eq_sub_iff_add_eq, smoothTransition, smoothTransition, sub_sub_cancel,
    add_comm (expNegInvGlue (1 - x)), ← add_div, add_comm (expNegInvGlue (1 - x)),
    div_self (smoothTransition.pos_denom x).ne']

/-! ### The step -/

/-- The odd step from `-1` to `1` over `[-1/8, 1/8]`. -/
def middleStep (x : ℝ) : ℝ :=
  2 * smoothTransition (4 * x + 1 / 2) - 1

theorem contDiff_middleStep : ContDiff ℝ ∞ middleStep :=
  (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).sub contDiff_const

@[simp]
theorem middleStep_neg (x : ℝ) : middleStep (-x) = -middleStep x := by
  have e : (4 : ℝ) * -x + 1 / 2 = 1 - (4 * x + 1 / 2) := by ring
  rw [middleStep, middleStep, e, transition_one_sub]
  ring

theorem middleStep_of_ge {x : ℝ} (hx : 1 / 8 ≤ x) : middleStep x = 1 := by
  rw [middleStep, smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem middleStep_of_le {x : ℝ} (hx : x ≤ -(1 / 8)) : middleStep x = -1 := by
  rw [middleStep, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem middleStep_mem (x : ℝ) : middleStep x ∈ Icc (-1 : ℝ) 1 := by
  have h0 := smoothTransition.nonneg (4 * x + 1 / 2)
  have h1 := smoothTransition.le_one (4 * x + 1 / 2)
  constructor <;> rw [middleStep] <;> linarith

theorem hasDerivAt_middleStep (x : ℝ) :
    HasDerivAt middleStep (8 * deriv smoothTransition (4 * x + 1 / 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ => 4 * y + 1 / 2) 4 x := by
    simpa using ((hasDerivAt_id x).const_mul 4).add_const (1 / 2)
  have h2 := (((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp x
    h1).const_mul 2 |>.sub_const 1
  exact h2.congr_deriv (by ring)

theorem deriv_middleStep_nonneg (x : ℝ) : 0 ≤ deriv middleStep x := by
  rw [(hasDerivAt_middleStep x).deriv]
  exact mul_nonneg (by norm_num) (deriv_smoothTransition_nonneg _)

theorem deriv_middleStep_pos {x : ℝ} (hx : |x| < 1 / 8) : 0 < deriv middleStep x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  rw [(hasDerivAt_middleStep x).deriv]
  exact mul_pos (by norm_num) (deriv_smoothTransition_pos (by linarith) (by linarith))

@[simp]
theorem middleStep_zero : middleStep 0 = 0 := by
  have := middleStep_neg 0
  rw [neg_zero] at this
  linarith

theorem middleStep_pos {x : ℝ} (hx : 0 < x) : 0 < middleStep x := by
  rcases le_or_gt (1 / 8) x with h | h
  · rw [middleStep_of_ge h]
    exact one_pos
  · rw [← middleStep_zero]
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) contDiff_middleStep.continuous.continuousOn
      (fun y hy => deriv_middleStep_pos ?_) (left_mem_Icc.2 hx.le) (right_mem_Icc.2 hx.le) hx
    rw [interior_Icc] at hy
    rw [abs_lt]
    constructor <;> linarith [hy.1, hy.2]

theorem middleStep_neg' {x : ℝ} (hx : x < 0) : middleStep x < 0 := by
  have := middleStep_pos (neg_pos.2 hx)
  rw [middleStep_neg] at this
  linarith

theorem middleStep_eq_zero_iff {x : ℝ} : middleStep x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ middleStep_zero⟩
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact absurd h (middleStep_neg' hx).ne
  · exact hx
  · exact absurd h (middleStep_pos hx).ne'

/-! ### The radius -/

/-- An even radius, equal to `|x|` for `1 / 8 ≤ |x|` and increasing with `|x|`. -/
def innerRadius (x : ℝ) : ℝ :=
  sqrt (x * x + hill (8 * x) / 256)

theorem innerRadicand_pos (x : ℝ) : 0 < x * x + hill (8 * x) / 256 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hill]
  · have := hill_nonneg (8 * x)
    have := mul_self_pos.2 hx
    linarith

theorem contDiff_innerRadius : ContDiff ℝ ∞ innerRadius :=
  ((contDiff_id.mul contDiff_id).add
    ((contDiff_hill.comp (contDiff_const.mul contDiff_id)).div_const 256)).sqrt
      fun x => (innerRadicand_pos x).ne'

theorem innerRadius_pos (x : ℝ) : 0 < innerRadius x :=
  sqrt_pos.2 (innerRadicand_pos x)

@[simp]
theorem innerRadius_neg (x : ℝ) : innerRadius (-x) = innerRadius x := by
  rw [innerRadius, innerRadius, neg_mul_neg, mul_neg, hill_neg]

theorem innerRadius_of_le {x : ℝ} (hx : 1 / 8 ≤ |x|) : innerRadius x = |x| := by
  rw [innerRadius, hill_of_one_le (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith),
    zero_div, add_zero, sqrt_mul_self_eq_abs]

theorem hasDerivAt_innerRadius (x : ℝ) :
    HasDerivAt innerRadius (x * (1 - deriv smoothTransition (1 - 8 * x * (8 * x)) / 4) /
      innerRadius x) x := by
  have h8 : HasDerivAt (fun y : ℝ => 1 - 8 * y * (8 * y)) (-(128 * x)) x := by
    have := (((hasDerivAt_id x).const_mul 8).mul ((hasDerivAt_id x).const_mul 8)).const_sub 1
    exact this.congr_deriv (by simp; ring)
  have hh : HasDerivAt (fun y : ℝ => hill (8 * y))
      (deriv smoothTransition (1 - 8 * x * (8 * x)) * -(128 * x)) x :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp x h8
  have h := (((hasDerivAt_id x).mul (hasDerivAt_id x)).add (hh.div_const 256)).sqrt
    (innerRadicand_pos x).ne'
  refine h.congr_deriv ?_
  have hp := (innerRadius_pos x).ne'
  simp only [Pi.add_apply, Pi.mul_apply, id_eq, one_mul, mul_one, innerRadius] at hp ⊢
  field_simp
  ring

theorem deriv_innerRadius_pos {x : ℝ} (hx : 0 < x) : 0 < deriv innerRadius x := by
  rw [(hasDerivAt_innerRadius x).deriv]
  have h2 := deriv_smoothTransition_le_two (1 - 8 * x * (8 * x))
  exact div_pos (mul_pos hx (by linarith)) (innerRadius_pos x)

theorem mul_deriv_innerRadius_nonneg (x : ℝ) : 0 ≤ x * deriv innerRadius x := by
  rw [(hasDerivAt_innerRadius x).deriv, ← mul_div_assoc, ← mul_assoc]
  have h2 := deriv_smoothTransition_le_two (1 - 8 * x * (8 * x))
  exact div_nonneg (mul_nonneg (mul_self_nonneg x) (by linarith)) (innerRadius_pos x).le

theorem deriv_innerRadius_ne_zero {x : ℝ} (hx : x ≠ 0) : deriv innerRadius x ≠ 0 := by
  rw [(hasDerivAt_innerRadius x).deriv]
  have h2 := deriv_smoothTransition_le_two (1 - 8 * x * (8 * x))
  exact div_ne_zero (mul_ne_zero hx (by linarith)) (innerRadius_pos x).ne'

theorem strictMonoOn_innerRadius : StrictMonoOn innerRadius (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_innerRadius.continuous.continuousOn
    fun x hx => deriv_innerRadius_pos (by rwa [interior_Ici] at hx)

theorem innerRadius_eq_iff {x y : ℝ} : innerRadius x = innerRadius y ↔ |x| = |y| := by
  have h : ∀ z, innerRadius z = innerRadius |z| := fun z => by
    rcases abs_cases z with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    rw [innerRadius_neg]
  rw [h x, h y]
  exact strictMonoOn_innerRadius.injOn.eq_iff (mem_Ici.2 (abs_nonneg x)) (mem_Ici.2 (abs_nonneg y))

theorem innerRadius_le {x r : ℝ} (hr : 1 / 8 ≤ r) (hx : |x| ≤ r) : innerRadius x ≤ r := by
  have h : innerRadius x = innerRadius |x| := innerRadius_eq_iff.2 (abs_abs x).symm
  have hr0 : |r| = r := abs_of_nonneg (by linarith)
  have h' : innerRadius r = r := by rw [innerRadius_of_le (by rwa [hr0]), hr0]
  rw [h, ← h']
  exact strictMonoOn_innerRadius.monotoneOn (mem_Ici.2 (abs_nonneg x))
    (mem_Ici.2 (le_trans (by norm_num) hr)) hx

/-! ### The spiral -/

/-- The rise from `0` at `1 / 4` to `1` at `3 / 4`. -/
def spiralStep (r : ℝ) : ℝ :=
  smoothTransition (2 * r - 1 / 2)

theorem contDiff_spiralStep : ContDiff ℝ ∞ spiralStep :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem spiralStep_of_le {r : ℝ} (hr : r ≤ 1 / 4) : spiralStep r = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem spiralStep_of_ge {r : ℝ} (hr : 3 / 4 ≤ r) : spiralStep r = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The angle of a half of the turned resolution against the second axis, as a function of the
radius measured from the crossing. -/
def crossAngle (u : ℝ) : ℝ :=
  π * (spiralStep (1 / 2 + u) - 1 / 2)

theorem contDiff_crossAngle : ContDiff ℝ ∞ crossAngle :=
  contDiff_const.mul ((contDiff_spiralStep.comp (contDiff_const.add contDiff_id)).sub
    contDiff_const)

@[simp]
theorem crossAngle_neg (u : ℝ) : crossAngle (-u) = -crossAngle u := by
  have e : (2 : ℝ) * (1 / 2 + -u) - 1 / 2 = 1 - (2 * u + 1 / 2) := by ring
  have e' : (2 : ℝ) * (1 / 2 + u) - 1 / 2 = 2 * u + 1 / 2 := by ring
  rw [crossAngle, crossAngle, spiralStep, spiralStep, e, e', transition_one_sub]
  ring

@[simp]
theorem crossAngle_zero : crossAngle 0 = 0 := by
  have := crossAngle_neg 0
  rw [neg_zero] at this
  linarith

theorem crossAngle_of_le {u : ℝ} (hu : u ≤ -(1 / 4)) : crossAngle u = -(π / 2) := by
  rw [crossAngle, spiralStep_of_le (by linarith)]
  ring

theorem crossAngle_of_ge {u : ℝ} (hu : 1 / 4 ≤ u) : crossAngle u = π / 2 := by
  rw [crossAngle, spiralStep_of_ge (by linarith)]
  ring

theorem abs_crossAngle_le (u : ℝ) : |crossAngle u| ≤ π / 2 := by
  have h0 := smoothTransition.nonneg (2 * (1 / 2 + u) - 1 / 2)
  have h1 := smoothTransition.le_one (2 * (1 / 2 + u) - 1 / 2)
  rw [crossAngle, spiralStep, abs_le]
  constructor <;> nlinarith [pi_pos]

theorem hasDerivAt_crossAngle (u : ℝ) :
    HasDerivAt crossAngle (2 * π * deriv smoothTransition (2 * u + 1 / 2)) u := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * (1 / 2 + y) - 1 / 2) 2 u := by
    exact ((((hasDerivAt_id u).const_add (1 / 2 : ℝ)).const_mul 2).sub_const (1 / 2)).congr_deriv
      (by simp)
  have h2 := ((((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp u
    h1).sub_const (1 / 2)).const_mul π
  exact h2.congr_deriv (by ring_nf)

theorem deriv_crossAngle_nonneg (u : ℝ) : 0 ≤ deriv crossAngle u := by
  rw [(hasDerivAt_crossAngle u).deriv]
  exact mul_nonneg (by positivity) (deriv_smoothTransition_nonneg _)

theorem deriv_crossAngle_pos {u : ℝ} (hu : |u| < 1 / 4) : 0 < deriv crossAngle u := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  rw [(hasDerivAt_crossAngle u).deriv]
  exact mul_pos (by positivity) (deriv_smoothTransition_pos (by linarith) (by linarith))

theorem monotone_crossAngle : Monotone crossAngle :=
  monotone_of_deriv_nonneg (contDiff_crossAngle.differentiable (by simp)) deriv_crossAngle_nonneg

theorem strictMonoOn_crossAngle : StrictMonoOn crossAngle (Icc (-(1 / 4)) (1 / 4)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_crossAngle.continuous.continuousOn
    fun x hx => by
      rw [interior_Icc] at hx
      exact deriv_crossAngle_pos (abs_lt.2 hx)

theorem abs_crossAngle_lt {u : ℝ} (hu : |u| < 1 / 4) : |crossAngle u| < π / 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  have ha := strictMonoOn_crossAngle (by constructor <;> norm_num : (-(1 / 4) : ℝ) ∈ _)
    ⟨h1.le, h2.le⟩ h1
  have hb := strictMonoOn_crossAngle ⟨h1.le, h2.le⟩
    (by constructor <;> norm_num : (1 / 4 : ℝ) ∈ Icc (-(1 / 4)) (1 / 4)) h2
  rw [crossAngle_of_le le_rfl] at ha
  rw [crossAngle_of_ge le_rfl] at hb
  exact abs_lt.2 ⟨ha, hb⟩

/-- The angle by which the turned resolution is turned: `π` in the middle, `2 π` on the left and
`0` on the right. -/
def spiralTurn (x : ℝ) : ℝ :=
  π * (1 + spiralStep (-x) - spiralStep x)

theorem contDiff_spiralTurn : ContDiff ℝ ∞ spiralTurn :=
  contDiff_const.mul ((contDiff_const.add (contDiff_spiralStep.comp contDiff_neg)).sub
    contDiff_spiralStep)

theorem spiralTurn_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 4) : spiralTurn x = π := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rw [spiralTurn, spiralStep_of_le (by linarith), spiralStep_of_le h2]
  ring

theorem spiralTurn_of_ge {x : ℝ} (hx : 3 / 4 ≤ x) : spiralTurn x = 0 := by
  rw [spiralTurn, spiralStep_of_le (by linarith), spiralStep_of_ge hx]
  ring

theorem spiralTurn_of_le {x : ℝ} (hx : x ≤ -(3 / 4)) : spiralTurn x = 2 * π := by
  rw [spiralTurn, spiralStep_of_ge (by linarith), spiralStep_of_le (by linarith : x ≤ 1 / 4)]
  ring

/-- The right half makes the angle `- crossAngle` with the second axis. -/
theorem spiralTurn_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    spiralTurn x = π / 2 - crossAngle (x - 1 / 2) := by
  rw [spiralTurn, spiralStep_of_le (show -x ≤ 1 / 4 by linarith), crossAngle, add_sub_cancel]
  ring

/-- The left half makes the angle `crossAngle` with the second axis. -/
theorem spiralTurn_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    spiralTurn x = π + (π / 2 + crossAngle (-x - 1 / 2)) := by
  rw [spiralTurn, spiralStep_of_le (show x ≤ 1 / 4 by linarith), crossAngle, add_sub_cancel]
  ring

end Skein.RogerYang.Quantum
