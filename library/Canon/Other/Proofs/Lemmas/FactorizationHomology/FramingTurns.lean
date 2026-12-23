import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Turns of a framing vector

A small change of a non-zero vector of the plane changes the argument by a small angle and a whole
number of turns, the number of times that the vector passes the negative real axis anticlockwise.

## Main results

* `Canon.turnCount_add`: the turns of successive small changes add.
-/

open Complex Real

noncomputable section

namespace Canon

/-- The number of turns made in a small change from `f` to `g`: the argument of `g` is that of `f`
and the small angle between them, less so many times `2π`. -/
def turnCount (f g : ℂ) : ℤ := toIocDiv two_pi_pos (-π) (arg f + arg (g / f))

theorem turnCount_self {f : ℂ} (hf : f ≠ 0) : turnCount f f = 0 := by
  rw [turnCount, div_self hf, arg_one, add_zero]
  exact toIocDiv_eq_of_sub_zsmul_mem_Ioc _ ⟨by simpa using neg_pi_lt_arg f,
    by simpa [two_mul] using arg_le_pi f⟩

theorem arg_add_arg_div {f g : ℂ} (hf : f ≠ 0) (hg : g ≠ 0) :
    arg f + arg (g / f) = arg g + turnCount f g • (2 * π) := by
  have h := arg_mul_coe_angle hf (div_ne_zero hg hf)
  rw [mul_div_cancel₀ g hf, ← Real.Angle.coe_add] at h
  have h' : toIocMod two_pi_pos (-π) (arg f + arg (g / f)) = arg g := by
    rw [← Real.Angle.toReal_coe, ← h, arg_coe_angle_toReal_eq_arg]
  rw [← h', turnCount]
  exact (toIocMod_add_toIocDiv_zsmul two_pi_pos (-π) _).symm

theorem abs_arg_div_lt {f g : ℂ} (hf : f ≠ 0) (h : ‖g - f‖ < ‖f‖) : |arg (g / f)| < π / 2 := by
  refine abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
  have : ‖g / f - 1‖ < 1 := by
    rwa [← div_self hf, ← sub_div, norm_div, div_lt_one (norm_pos_iff.2 hf)]
  have := (abs_re_le_norm (g / f - 1)).trans_lt this
  rw [sub_re, one_re, abs_lt] at this
  linarith

/-- The turns of two successive small changes add. -/
theorem turnCount_add {f g h : ℂ} (hf : f ≠ 0) (hgf : ‖g - f‖ < ‖f‖) (hhg : ‖h - g‖ < ‖g‖) :
    turnCount f h = turnCount f g + turnCount g h := by
  have hg : g ≠ 0 := fun e => by simp [e] at hgf
  have hh : h ≠ 0 := fun e => by simp [e] at hhg
  have h₁ := abs_lt.1 (abs_arg_div_lt hf hgf)
  have h₂ := abs_lt.1 (abs_arg_div_lt hg hhg)
  have hmul : arg (h / f) = arg (g / f) + arg (h / g) := by
    rw [← arg_mul (div_ne_zero hg hf) (div_ne_zero hh hg) ⟨by linarith, by linarith⟩]
    congr 1
    field_simp
  have e₁ := arg_add_arg_div hf hg
  have e₂ := arg_add_arg_div hg hh
  have e₃ := arg_add_arg_div hf hh
  rw [hmul] at e₃
  simp only [zsmul_eq_mul] at e₁ e₂ e₃
  have : ((turnCount f h : ℝ) - turnCount f g - turnCount g h) * (2 * π) = 0 := by linarith
  rcases mul_eq_zero.1 this with e | e
  · exact_mod_cast show (turnCount f h : ℝ) = turnCount f g + turnCount g h by linarith
  · exact absurd e two_pi_pos.ne'

end Canon

end
