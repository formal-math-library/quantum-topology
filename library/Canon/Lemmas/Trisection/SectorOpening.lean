/-
Opening the upper half plane onto a sector of angle `2π/3`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Opening a half plane onto a third of the plane

For an angle `φ` of the bisector, `Trisection.SectorOpening.opening φ` keeps the norm and
multiplies the angle from the imaginary axis by `2/3`: on the complement of the negative imaginary
axis it is a diffeomorphism onto the open sector of angle `4π/3` around it, which carries the
closed upper half plane onto the closed sector of angle `2π/3`.
-/

open Complex Real Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Trisection.SectorOpening

/-- Multiply the argument by `a`, keeping the norm. -/
def turn (a : ℝ) (u : ℂ) : ℂ :=
  (‖u‖ : ℂ) * Complex.exp (((a * u.arg : ℝ) : ℂ) * I)

theorem norm_turn (a : ℝ) (u : ℂ) : ‖turn a u‖ = ‖u‖ := by
  rw [turn, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]

theorem arg_turn {a : ℝ} {u : ℂ} (hu : u ≠ 0) (h : a * u.arg ∈ Ioc (-π) π) :
    (turn a u).arg = a * u.arg := by
  rw [turn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.arg_real_mul _ (norm_pos_iff.2 hu), Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.arg_cos_add_sin_mul_I h]

theorem turn_turn {a b : ℝ} {u : ℂ} (hab : a * b = 1) (h : b * u.arg ∈ Ioc (-π) π) :
    turn a (turn b u) = u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [turn]
  · conv_lhs => rw [turn, norm_turn, arg_turn hu h, ← mul_assoc, hab, one_mul]
    exact Complex.norm_mul_exp_arg_mul_I u

theorem contDiffAt_turn (a : ℝ) {u : ℂ} (hu : u ∈ slitPlane) :
    ContDiffAt ℝ ∞ (turn a) u := by
  have hl : ContDiffAt ℝ ∞ Complex.log u := (Complex.contDiffAt_log hu).restrict_scalars ℝ
  have ha : ContDiffAt ℝ ∞ (fun z : ℂ => ((a * z.arg : ℝ) : ℂ)) u := by
    have e : (fun z : ℂ => ((a * z.arg : ℝ) : ℂ)) =
        fun z => Complex.ofRealCLM (a * Complex.imCLM (Complex.log z)) := by
      funext z
      simp [Complex.log_im]
    rw [e]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp u
      (contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp u hl))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp u
    (contDiffAt_norm ℝ (Complex.slitPlane_ne_zero hu))).mul ((ha.mul contDiffAt_const).cexp)

theorem continuousAt_turn_zero (a : ℝ) : ContinuousAt (turn a) 0 := by
  rw [ContinuousAt, show turn a 0 = 0 by simp [turn], tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_turn]
  exact tendsto_norm_zero

/-- The open sector of angle `4π/3` around the positive real axis. -/
def wide : Set ℂ := {v | v ∈ slitPlane ∧ v.arg ∈ Ioo (-(2 * π / 3)) (2 * π / 3)}

theorem isOpen_wide : IsOpen wide :=
  (continuousOn_of_forall_continuousAt fun _ hz =>
    Complex.continuousAt_arg hz).isOpen_inter_preimage isOpen_slitPlane isOpen_Ioo

theorem turn_mem_wide {u : ℂ} (hu : u ∈ slitPlane) : turn (2 / 3) u ∈ wide := by
  obtain ⟨h, h'⟩ := Complex.mem_slitPlane_iff_arg.1 hu
  have h1 := u.neg_pi_lt_arg
  have h2 := lt_of_le_of_ne u.arg_le_pi h
  have hm : 2 / 3 * u.arg ∈ Ioc (-π) π := ⟨by linarith, by linarith [Real.pi_pos]⟩
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩, ?_⟩
  · rw [arg_turn h' hm]; linarith [Real.pi_pos]
  · rw [← norm_ne_zero_iff, norm_turn]; exact norm_ne_zero_iff.2 h'
  · rw [arg_turn h' hm]
    exact ⟨by linarith, by linarith⟩

theorem turn_mem_slitPlane {v : ℂ} (hv : v ∈ wide) : turn (3 / 2) v ∈ slitPlane := by
  obtain ⟨h, h1, h2⟩ := hv
  have h' := Complex.slitPlane_ne_zero h
  refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩
  · rw [arg_turn h' ⟨by linarith, by linarith⟩]; linarith
  · rw [← norm_ne_zero_iff, norm_turn]; exact norm_ne_zero_iff.2 h'

theorem turn_inv_left (u : ℂ) : turn (3 / 2) (turn (2 / 3) u) = u :=
  turn_turn (by norm_num) ⟨by linarith [u.neg_pi_lt_arg, Real.pi_pos],
    by linarith [u.arg_le_pi, Real.pi_pos]⟩

theorem turn_inv_right {v : ℂ} (hv : v ∈ wide) : turn (2 / 3) (turn (3 / 2) v) = v :=
  turn_turn (by norm_num) ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩

/-- The opening of the half plane, with bisector of angle `φ`. -/
def opening (φ : ℝ) (w : ℂ) : ℂ := Complex.exp (φ * I) * turn (2 / 3) (-I * w)

/-- The inverse of the opening. -/
def closing (φ : ℝ) (v : ℂ) : ℂ := I * turn (3 / 2) (Complex.exp (-(φ * I)) * v)

theorem norm_opening (φ : ℝ) (w : ℂ) : ‖opening φ w‖ = ‖w‖ := by
  simp [opening, norm_turn, Complex.norm_exp_ofReal_mul_I]

theorem norm_closing (φ : ℝ) (v : ℂ) : ‖closing φ v‖ = ‖v‖ := by
  simp [closing, norm_turn, Complex.norm_exp]

/-- On the closed upper half plane in polar coordinates. -/
theorem opening_polar (φ : ℝ) {r θ : ℝ} (hr : 0 ≤ r) (h : θ ∈ Icc 0 π) :
    opening φ (r * Complex.exp (θ * I)) = r * Complex.exp ((φ + 2 * (θ - π / 2) / 3 : ℝ) * I) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [opening, turn]
  have e : -I * ((r : ℂ) * Complex.exp (θ * I)) = r * Complex.exp ((θ - π / 2 : ℝ) * I) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
    field_simp
    simp
  have ha : ((r : ℂ) * Complex.exp ((θ - π / 2 : ℝ) * I)).arg = θ - π / 2 := by
    rw [Complex.arg_real_mul _ hr, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I
      ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩]
  rw [opening, e, turn, ha, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, mul_one, mul_left_comm, ← Complex.exp_add]
  push_cast
  ring_nf

theorem closing_opening (φ : ℝ) (w : ℂ) :
    closing φ (opening φ w) = w := by
  rw [closing, opening, ← mul_assoc (Complex.exp _), ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, one_mul, turn_inv_left, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg,
    one_mul]

theorem opening_closing (φ : ℝ) {v : ℂ} (hv : Complex.exp (-(φ * I)) * v ∈ wide) :
    opening φ (closing φ v) = v := by
  rw [closing, opening, ← mul_assoc (-I), neg_mul, Complex.I_mul_I, neg_neg, one_mul,
    turn_inv_right hv, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem contDiffAt_opening (φ : ℝ) {w : ℂ} (hw : -I * w ∈ slitPlane) :
    ContDiffAt ℝ ∞ (opening φ) w :=
  contDiffAt_const.mul ((contDiffAt_turn _ hw).comp w (contDiffAt_const.mul contDiffAt_id))

theorem contDiffAt_closing (φ : ℝ) {v : ℂ} (hv : Complex.exp (-(φ * I)) * v ∈ wide) :
    ContDiffAt ℝ ∞ (closing φ) v :=
  contDiffAt_const.mul ((contDiffAt_turn _ hv.1).comp v (contDiffAt_const.mul contDiffAt_id))

theorem continuousAt_opening (φ : ℝ) {w : ℂ} (hw : 0 ≤ w.im) : ContinuousAt (opening φ) w := by
  rcases eq_or_ne w 0 with rfl | h
  · exact continuousAt_const.mul (ContinuousAt.comp (g := turn (2 / 3))
      (by simpa using continuousAt_turn_zero (2 / 3)) (continuousAt_const.mul continuousAt_id))
  · refine (contDiffAt_opening φ ?_).continuousAt
    simp only [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im]
    by_cases h0 : w.im = 0
    · right
      simpa using fun hre : w.re = 0 => h (Complex.ext hre h0)
    · left
      simpa using lt_of_le_of_ne hw (Ne.symm h0)

end Trisection.SectorOpening

end
