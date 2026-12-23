import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Turns of complex numbers and periodic functions of them

The turn of a non-zero complex number is its argument in full turns, in `(-1/2, 1/2]`. A function
of period one becomes, read at the turn and faded out near zero, a smooth function on the plane.

## Main definitions

* `Canon.turn`
* `Canon.periodicTurn`
-/

noncomputable section

open Complex Filter Topology Set
open scoped Real ContDiff

namespace Canon

/-- The argument in full turns. -/
def turn (z : ℂ) : ℝ := arg z / (2 * π)

/-- A function of period one read at the turn and faded out near zero. -/
def periodicTurn (e : ℝ → ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (4 * normSq z - 1) * e (turn z)

theorem turn_mem_Ioc (z : ℂ) : turn z ∈ Ioc (-1 / 2 : ℝ) (1 / 2) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := arg_mem_Ioc z
  refine ⟨?_, ?_⟩ <;> simp only [turn]
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

theorem norm_mul_exp_turn (z : ℂ) :
    (‖z‖ : ℂ) * (Circle.exp (2 * π * turn z) : ℂ) = z := by
  rw [turn, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp, norm_mul_exp_arg_mul_I]

theorem exp_turn {z : ℂ} (hz : ‖z‖ = 1) : (Circle.exp (2 * π * turn z) : ℂ) = z := by
  simpa [hz] using norm_mul_exp_turn z

theorem turn_eq_of_abs_lt {z : ℂ} {θ : ℝ} (hz : z ≠ 0) (hθ : |θ| < 1 / 2)
    (h : (‖z‖ : ℂ) * (Circle.exp (2 * π * θ) : ℂ) = z) : turn z = θ := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hθ
  have : arg z = 2 * π * θ := by
    rw [← h, Circle.coe_exp, arg_real_mul _ (norm_pos_iff.2 hz), arg_exp_mul_I]
    rw [toIocMod_eq_self]
    constructor <;> nlinarith
  rw [turn, this, mul_div_cancel_left₀ _ (by positivity)]

/-- Two angles with the same point of the circle differ by a whole number. -/
theorem exists_int_of_exp_eq {s t : ℝ} (h : Circle.exp (2 * π * s) = Circle.exp (2 * π * t)) :
    ∃ n : ℤ, s = t + n := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  refine ⟨n, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  rw [hn]; ring

theorem contDiffAt_turn {z : ℂ} (hz : z ∈ slitPlane) : ContDiffAt ℝ ∞ turn z := by
  have h : turn = fun w => (log w).im / (2 * π) := funext fun w => by rw [turn, log_im]
  rw [h]
  exact (imCLM.contDiff.contDiffAt.comp z ((contDiffAt_log hz).restrict_scalars ℝ)).div_const _

theorem hasFDerivAt_turn_one : HasFDerivAt turn ((2 * π)⁻¹ • imCLM) (1 : ℂ) := by
  have h : turn = fun w => (log w).im * (2 * π)⁻¹ := funext fun w => by
    rw [turn, log_im, div_eq_mul_inv]
  have hd := (hasStrictDerivAt_log one_mem_slitPlane).hasDerivAt.complexToReal_fderiv
  have h2 := (imCLM.hasFDerivAt.comp (1 : ℂ) hd).mul_const (2 * π)⁻¹
  rw [h]
  refine h2.congr_fderiv ?_
  ext v
  simp

variable {e : ℝ → ℝ}

/-- A function of period one depends on the point of the circle only. -/
theorem periodic_eq_of_exp_eq (he : e.Periodic 1) {s t : ℝ}
    (h : Circle.exp (2 * π * s) = Circle.exp (2 * π * t)) : e s = e t := by
  obtain ⟨n, rfl⟩ := exists_int_of_exp_eq h
  simpa using he.int_mul n t

/-- Away from zero the faded function is the function at any angle of the point. -/
theorem periodicTurn_eq (he : e.Periodic 1) {z : ℂ} {θ : ℝ} (hz : 1 / 2 ≤ normSq z)
    (h : (‖z‖ : ℂ) * (Circle.exp (2 * π * θ) : ℂ) = z) : periodicTurn e z = e θ := by
  have hne : (‖z‖ : ℂ) ≠ 0 := by
    rw [ne_eq, ofReal_eq_zero, norm_eq_zero]
    rintro rfl
    simp at hz; linarith
  rw [periodicTurn, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  exact periodic_eq_of_exp_eq he
    (Circle.coe_injective (mul_left_cancel₀ hne ((norm_mul_exp_turn z).trans h.symm)))

theorem contDiff_periodicTurn (he : e.Periodic 1) (hc : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (periodicTurn e) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hsq : ContDiff ℝ ∞ fun w : ℂ => 4 * normSq w - 1 := by
    simp only [normSq_apply]
    exact (contDiff_const.mul ((reCLM.contDiff.mul reCLM.contDiff).add
      (imCLM.contDiff.mul imCLM.contDiff))).sub contDiff_const
  have hf : ContDiffAt ℝ ∞ (fun w : ℂ => Real.smoothTransition (4 * normSq w - 1)) z :=
    (Real.smoothTransition.contDiff.comp hsq).contDiffAt
  by_cases h0 : z = 0
  · subst h0
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hsq.continuous continuous_const).mem_nhds
      (show 4 * normSq (0 : ℂ) - 1 < 0 by simp)] with w hw
    rw [periodicTurn, Real.smoothTransition.zero_of_nonpos hw.le, zero_mul]
  refine hf.mul ?_
  by_cases hs : z ∈ slitPlane
  · exact hc.contDiffAt.comp z (contDiffAt_turn hs)
  have hs' : -z ∈ slitPlane := by
    rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hs
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    rw [neg_re]
    exact neg_pos.2 (lt_of_le_of_ne hs.1 fun h => h0 (Complex.ext h hs.2))
  have hneg : ∀ w : ℂ, w ≠ 0 → e (turn (-w) + 1 / 2) = e (turn w) := fun w hw => by
    refine periodic_eq_of_exp_eq he (Circle.coe_injective ?_)
    refine mul_left_cancel₀ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)) ?_
    rw [norm_mul_exp_turn, show 2 * π * (turn (-w) + 1 / 2) = 2 * π * turn (-w) + π by ring,
      Circle.exp_add, Circle.coe_mul, ← mul_assoc, ← norm_neg w, norm_mul_exp_turn,
      Circle.coe_exp, exp_pi_mul_I, mul_neg_one, neg_neg]
  refine (((hc.comp (contDiff_id.add (contDiff_const (c := (1 / 2 : ℝ))))).contDiffAt.comp z
    ((contDiffAt_turn hs').comp z contDiff_neg.contDiffAt))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h0] with w hw using (hneg w hw).symm

end Canon

end
