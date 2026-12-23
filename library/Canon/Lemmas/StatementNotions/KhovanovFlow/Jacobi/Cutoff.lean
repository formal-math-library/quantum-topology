/-
Two smooth functions of a real variable.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A ramp and a step

Two smooth monotone functions of a real variable, made of `Real.smoothTransition`: a ramp, which is
the identity on the negative numbers and is constant from `1 / 2` on, and a step, which rises from
`0` at `-1 / 2` to `1` at `1 / 2` and is symmetric.
-/

open scoped ContDiff

namespace StatementNotions.KhovanovFlow

/-- A smooth monotone function that is the identity for `x ≤ 0` and is `1` for `x ≥ 1 / 2`. -/
noncomputable def ramp (x : ℝ) : ℝ :=
  1 - (1 - x) * (1 - Real.smoothTransition (2 * x))

/-- A smooth monotone function that is `0` for `x ≤ -1 / 2` and `1` for `x ≥ 1 / 2`. -/
noncomputable def step (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1 / 2)

variable {x y : ℝ}

theorem contDiff_ramp : ContDiff ℝ ∞ ramp := by
  unfold ramp
  have := Real.smoothTransition.contDiff (n := ⊤)
  fun_prop

theorem ramp_of_nonpos (h : x ≤ 0) : ramp x = x := by
  rw [ramp, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem ramp_of_half_le (h : 1 / 2 ≤ x) : ramp x = 1 := by
  rw [ramp, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem ramp_zero : ramp 0 = 0 :=
  ramp_of_nonpos le_rfl

theorem ramp_pos (h : 0 < x) : 0 < ramp x := by
  rcases le_total (1 / 2) x with h' | h'
  · rw [ramp_of_half_le h']
    exact one_pos
  · have h₁ := Real.smoothTransition.pos_of_pos (x := 2 * x) (by linarith)
    have h₂ := Real.smoothTransition.le_one (2 * x)
    unfold ramp
    nlinarith

theorem ramp_nonneg (h : 0 ≤ x) : 0 ≤ ramp x := by
  rcases h.eq_or_lt with rfl | h
  · exact ramp_zero.ge
  · exact (ramp_pos h).le

theorem monotone_ramp : Monotone ramp := by
  intro x y h
  have hx := Real.smoothTransition.le_one (2 * x)
  have hy := Real.smoothTransition.le_one (2 * y)
  rcases le_total (1 / 2) x with h' | h'
  · rw [ramp_of_half_le h', ramp_of_half_le (h'.trans h)]
  · have hm := Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left h zero_le_two)
    rcases le_total (1 / 2) y with h'' | h''
    · rw [ramp_of_half_le h'', ramp, sub_le_self_iff]
      exact mul_nonneg (by linarith) (by linarith)
    · unfold ramp
      exact sub_le_sub_left (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) _

theorem hasDerivAt_ramp_zero : HasDerivAt ramp 1 0 := by
  have h := (contDiff_ramp.differentiable (by decide) 0).hasDerivAt
  have h' : HasDerivWithinAt ramp 1 (Set.Iic 0) 0 :=
    (hasDerivWithinAt_id 0 _).congr (fun x hx => ramp_of_nonpos hx) ramp_zero
  rwa [(uniqueDiffWithinAt_Iic 0).eq_deriv _ h.hasDerivWithinAt h'] at h

theorem contDiff_step : ContDiff ℝ ∞ step := by
  unfold step
  have := Real.smoothTransition.contDiff (n := ⊤)
  fun_prop

theorem monotone_step : Monotone step :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

theorem step_of_le (h : x ≤ -1 / 2) : step x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_of_half_le (h : 1 / 2 ≤ x) : step x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem step_add_step_neg (x : ℝ) : step x + step (-x) = 1 := by
  have h := Real.smoothTransition.pos_denom (x + 1 / 2)
  unfold step Real.smoothTransition
  rw [show 1 - (-x + 1 / 2) = x + 1 / 2 by ring]
  rw [show 1 - (x + 1 / 2) = -x + 1 / 2 by ring] at h ⊢
  rw [add_comm (expNegInvGlue (-x + 1 / 2)), ← add_div, div_self h.ne']

end StatementNotions.KhovanovFlow
