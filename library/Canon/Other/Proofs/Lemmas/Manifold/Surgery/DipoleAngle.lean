import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The angle of a dipole in the plane

The direction of a point seen from a first pole times the inverse of its direction seen from a
second one turns once positively round the first pole and once negatively round the second. Away
from the segment between them it has a small angle, which a bump function cuts off, so it is one
outside a disc.

## Main definitions

* `Canon.Dipole.poleA`, `Canon.Dipole.poleB`: the poles;
* `Canon.Dipole.angle`: the angle cut off outside the disc of radius `4`;
* `Canon.Dipole.turn`: the map to the circle;
* `Canon.Dipole.axisLift`: its lift along the imaginary axis, which passes between the poles.
-/

noncomputable section

open Set Filter Complex
open scoped Topology ContDiff Manifold ComplexConjugate

namespace Canon.Dipole

/-- The pole of turning number `1`. -/
def poleA : ℂ := -1 - I

/-- The pole of turning number `-1`. -/
def poleB : ℂ := 1 + I

/-- The cut-off, one on the disc of radius `3` and zero outside that of radius `4`. -/
def cutoff : ContDiffBump (0 : ℂ) := ⟨3, 4, by norm_num, by norm_num⟩

/-- The quotient whose direction is the turn. -/
def quotient (z : ℂ) : ℂ := (z - poleA) / (z - poleB)

/-- The angle, cut off. -/
def angle (z : ℂ) : ℝ := cutoff z * (quotient z).arg

/-- The map to the circle. -/
def turn (z : ℂ) : Circle := Circle.exp (angle z)

theorem norm_pole_lt : ‖poleA‖ < 2 ∧ ‖poleB‖ < 2 := by
  have h : ∀ z : ℂ, normSq z = 2 → ‖z‖ < 2 := fun z hz => by
    have := normSq_eq_norm_sq z
    nlinarith [norm_nonneg z]
  exact ⟨h _ (by norm_num [poleA, normSq_apply]), h _ (by norm_num [poleB, normSq_apply])⟩

/-- Outside the disc the turn is one. -/
theorem turn_eq_one {z : ℂ} (h : 4 ≤ ‖z‖) : turn z = 1 := by
  simp [turn, angle, cutoff.zero_of_le_dist (x := z) (by simpa [cutoff] using h)]

/-- Away from the segment the quotient avoids the cut of the argument. -/
theorem quotient_mem_slitPlane {z : ℂ} (h : 2 ≤ ‖z‖) : quotient z ∈ slitPlane := by
  by_contra hw
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hw
  obtain ⟨hre, him⟩ := hw
  have hzb : z - poleB ≠ 0 := fun e => by
    rw [sub_eq_zero.1 e] at h
    linarith [norm_pole_lt.2]
  have hq : quotient z = ((quotient z).re : ℂ) := Complex.ext rfl (by simpa using him)
  set c := (quotient z).re
  have hz : (1 - c : ℂ) * z = poleA - (c : ℂ) * poleB := by
    rw [quotient, div_eq_iff hzb] at hq
    linear_combination hq
  have hn : ‖(1 - c : ℂ) * z‖ ≤ ‖poleA‖ + -c * ‖poleB‖ := by
    rw [hz]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonpos hre]
  rw [norm_mul, show (1 - c : ℂ) = ((1 - c : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith)] at hn
  nlinarith [norm_pole_lt.1, norm_pole_lt.2]

/-- Inside the disc of radius `3` the turn is the direction of the quotient. -/
theorem coe_turn {z : ℂ} (h : ‖z‖ ≤ 3) (ha : z ≠ poleA) (hb : z ≠ poleB) :
    (turn z : ℂ) = quotient z / (‖quotient z‖ : ℂ) := by
  have h0 : quotient z ≠ 0 := div_ne_zero (sub_ne_zero.2 ha) (sub_ne_zero.2 hb)
  rw [turn, angle, cutoff.one_of_mem_closedBall (by simpa [cutoff] using h), one_mul,
    Circle.coe_exp, eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)), mul_comm]
  exact norm_mul_exp_arg_mul_I _

/-- Off the second pole the quotient is smooth. -/
theorem contDiffAt_quotient {z : ℂ} (hb : z ≠ poleB) : ContDiffAt ℝ ∞ quotient z :=
  ((contDiffAt_id.sub (contDiffAt_const (c := poleA))).div
    (contDiffAt_id.sub (contDiffAt_const (c := poleB))) (sub_ne_zero.2 hb)).restrict_scalars ℝ

/-- The argument composed with a smooth map into the plane off its cut is smooth. -/
theorem contDiffOn_arg_comp {U : Set ℂ} {q : ℂ → ℂ} (hq : ContDiffOn ℝ ∞ q U)
    (hs : ∀ w ∈ U, q w ∈ slitPlane) : ContDiffOn ℝ ∞ (fun w => (q w).arg) U := fun w hw =>
  (((Complex.imCLM.contDiff.contDiffAt.comp _
    ((Complex.contDiffAt_log (n := ∞) (hs w hw)).restrict_scalars ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (log_im x).symm))).comp_contDiffWithinAt w (hq w hw)

/-- Off the poles the turn has a smooth lift near every point. -/
theorem exists_lift {z : ℂ} (ha : z ≠ poleA) (hb : z ≠ poleB) :
    ∃ (F : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ w ∈ U, Circle.exp (2 * Real.pi * F w) = turn w := by
  by_cases h : 2 < ‖z‖
  · have hU : IsOpen {w : ℂ | 2 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hne : ∀ w : ℂ, 2 < ‖w‖ → w ≠ poleB := fun w hw e => by
      rw [e] at hw
      linarith [norm_pole_lt.2]
    refine ⟨fun w => angle w / (2 * Real.pi), _, hU, h,
      (cutoff.contDiff.contDiffOn.mul (contDiffOn_arg_comp
        (fun w hw => (contDiffAt_quotient (hne w hw)).contDiffWithinAt)
        fun w (hw : 2 < ‖w‖) => quotient_mem_slitPlane hw.le)).div_const _, fun w _ => ?_⟩
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', turn]
  · -- rotate the cut of the argument away
    set c : ℂ := (starRingEnd ℂ) (quotient z) with hcdef
    have h0 : quotient z ≠ 0 := div_ne_zero (sub_ne_zero.2 ha) (sub_ne_zero.2 hb)
    have hc : quotient z * c ∈ slitPlane := by
      rw [hcdef, mul_conj, mem_slitPlane_iff]
      exact .inl (by simpa using h0)
    obtain ⟨U, hUs, hUo, hzU⟩ := mem_nhds_iff.1 (inter_mem
      (((isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖z‖ < 3 by linarith [not_lt.1 h])))
      (inter_mem (isOpen_ne.mem_nhds ha) (inter_mem (isOpen_ne.mem_nhds hb)
        ((((contDiffAt_quotient hb).continuousAt.mul continuousAt_const).preimage_mem_nhds
          (t := slitPlane) (isOpen_slitPlane.mem_nhds hc))))))
    refine ⟨fun w => ((quotient w * c).arg - c.arg) / (2 * Real.pi), U, hUo, hzU,
      ((contDiffOn_arg_comp (fun w hw => ((contDiffAt_quotient (hUs hw).2.2.1).mul
        contDiffAt_const).contDiffWithinAt) fun w hw => (hUs hw).2.2.2).sub
          contDiffOn_const).div_const _, fun w hw => ?_⟩
    obtain ⟨hw, hwa, hwb, -⟩ := hUs hw
    have hw0 : quotient w ≠ 0 := div_ne_zero (sub_ne_zero.2 hwa) (sub_ne_zero.2 hwb)
    have hc0 : c ≠ 0 := by simpa [hcdef] using h0
    have hang : angle w = (quotient w).arg := by
      rw [angle, cutoff.one_of_mem_closedBall (by simpa [cutoff] using hw.le), one_mul]
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', turn, hang, ← Real.Angle.toCircle_coe,
      ← Real.Angle.toCircle_coe, Real.Angle.coe_sub, arg_mul_coe_angle hw0 hc0,
      add_sub_cancel_right]

/-- The direction of the quotient along the imaginary axis, in `(0, 2π)`. -/
def axisAngle (y : ℝ) : ℝ := Real.pi + Real.arctan (y + 1) + Real.arctan (y - 1)

/-- A lift of the turn along the imaginary axis, from `0` below the poles to `1` above. -/
def axisLift (y : ℝ) : ℝ :=
  (cutoff (y * I : ℂ) * axisAngle y +
    if y ≤ 0 then 0 else (1 - cutoff (y * I : ℂ)) * (2 * Real.pi)) / (2 * Real.pi)

/-- A number of real part one in polar form. -/
theorem one_add_mul_I (a : ℝ) : (1 : ℂ) + a * I = (√(1 + a ^ 2) : ℝ) * exp (Real.arctan a * I) := by
  have h : √(1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
  refine Complex.ext ?_ ?_ <;> simp <;> field_simp

/-- The argument of the quotient along the axis. -/
theorem arg_quotient_axis (y : ℝ) :
    (quotient (y * I)).arg = if y ≤ 0 then axisAngle y else axisAngle y - 2 * Real.pi := by
  have hs : ∀ a : ℝ, ((√(1 + a ^ 2) : ℝ) : ℂ) ≠ 0 := fun a =>
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hq : quotient (y * I) = (√(1 + (y + 1) ^ 2) / √(1 + (1 - y) ^ 2) : ℝ) *
      exp (axisAngle y * I) := by
    have hA : (y * I : ℂ) - poleA = 1 + ((y + 1 : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [poleA]
    have hB : (y * I : ℂ) - poleB = -(1 + ((1 - y : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp [poleB]
    have e : exp (axisAngle y * I) =
        -(exp (Real.arctan (y + 1) * I) / exp (Real.arctan (1 - y) * I)) := by
      rw [axisAngle, show y - 1 = -(1 - y) by ring, Real.arctan_neg, ofReal_add, ofReal_add,
        ofReal_neg, add_mul, add_mul, neg_mul, exp_add, exp_add, exp_neg, exp_pi_mul_I]
      ring
    rw [quotient, hA, hB, one_add_mul_I, one_add_mul_I, e, ofReal_div]
    have := hs (1 - y)
    have := exp_ne_zero (Real.arctan (1 - y) * I)
    field_simp
  have hr : 0 < √(1 + (y + 1) ^ 2) / √(1 + (1 - y) ^ 2) := by positivity
  have h1 := Real.arctan_lt_pi_div_two (y + 1)
  have h2 := Real.arctan_lt_pi_div_two (y - 1)
  have h3 := Real.neg_pi_div_two_lt_arctan (y + 1)
  have h4 := Real.neg_pi_div_two_lt_arctan (y - 1)
  have h5 : Real.arctan (y - 1) = -Real.arctan (1 - y) := by rw [← Real.arctan_neg, neg_sub]
  split_ifs with hy
  · have : Real.arctan (y + 1) ≤ Real.arctan (1 - y) :=
      Real.arctan_mono (by linarith)
    rw [hq, exp_mul_I, arg_mul_cos_add_sin_mul_I hr ⟨by unfold axisAngle; linarith,
      by unfold axisAngle; linarith⟩]
  · have : Real.arctan (1 - y) < Real.arctan (y + 1) :=
      Real.arctan_strictMono (by linarith)
    rw [hq, show (axisAngle y : ℂ) * I = ((axisAngle y - 2 * Real.pi : ℝ) : ℂ) * I +
      2 * Real.pi * I by push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one, exp_mul_I,
      arg_mul_cos_add_sin_mul_I hr ⟨by unfold axisAngle; linarith,
        by unfold axisAngle; linarith [Real.pi_pos]⟩]

/-- The lift lifts the turn. -/
theorem exp_axisLift (y : ℝ) : Circle.exp (2 * Real.pi * axisLift y) = turn (y * I) := by
  rw [axisLift, mul_div_cancel₀ _ Real.two_pi_pos.ne', turn, angle, arg_quotient_axis]
  split_ifs
  · rw [add_zero]
  · rw [show cutoff (y * I : ℂ) * axisAngle y + (1 - cutoff (y * I : ℂ)) * (2 * Real.pi) =
      cutoff (y * I : ℂ) * (axisAngle y - 2 * Real.pi) + 2 * Real.pi by ring, Circle.exp_add,
      Circle.exp_two_pi, mul_one]

/-- The lift is continuous. -/
theorem continuous_axisLift : Continuous axisLift := by
  have hc : Continuous fun y : ℝ => cutoff (y * I : ℂ) := cutoff.continuous.comp (by fun_prop)
  refine (((hc.mul ((continuous_const.add (Real.continuous_arctan.comp (by fun_prop))).add
    (Real.continuous_arctan.comp (by fun_prop)))).add ?_).div_const _)
  refine continuous_const.if_le ((continuous_const.sub hc).mul continuous_const) continuous_id
    continuous_const fun y hy => ?_
  rw [show y = 0 from hy]
  simp [cutoff.one_of_mem_closedBall (x := (0 : ℂ)) (by simp [cutoff])]

/-- Outside the disc the lift is constant: `0` below and `1` above. -/
theorem axisLift_eq {y : ℝ} :
    (y ≤ -4 → axisLift y = 0) ∧ (4 ≤ y → axisLift y = 1) := by
  constructor <;> intro h
  all_goals
    have hc : cutoff (y * I : ℂ) = 0 := cutoff.zero_of_le_dist (by
      simp only [cutoff, dist_zero_right, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
      cases abs_cases y <;> linarith)
    rw [axisLift, hc, zero_mul, zero_add]
  · rw [if_pos (by linarith), zero_div]
  · rw [if_neg (by linarith), sub_zero, one_mul, div_self Real.two_pi_pos.ne']

end Canon.Dipole

end
