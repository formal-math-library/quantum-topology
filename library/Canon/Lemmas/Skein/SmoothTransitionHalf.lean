/-
Where the smooth transition takes the value one half.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The middle of the smooth transition

`Real.smoothTransition` takes the value `1 / 2` at `1 / 2` only, with derivative `2` there.
-/

namespace Skein

open Filter
open scoped Topology

/-- The smooth transition takes the value `1 / 2` only at `1 / 2`. -/
theorem eq_half_of_smoothTransition {x : ℝ} (h : Real.smoothTransition x = 1 / 2) : x = 1 / 2 := by
  have h0 : 0 < x := by
    by_contra hx
    rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hx)] at h
    norm_num at h
  have h1 : x < 1 := by
    by_contra hx
    rw [Real.smoothTransition.one_of_one_le (not_lt.1 hx)] at h
    norm_num at h
  have hd : (expNegInvGlue x + expNegInvGlue (1 - x)) ≠ 0 :=
    (Real.smoothTransition.pos_denom x).ne'
  rw [Real.smoothTransition, div_eq_iff hd] at h
  have he : expNegInvGlue x = expNegInvGlue (1 - x) := by linarith
  rw [expNegInvGlue, expNegInvGlue, if_neg (not_le.2 h0), if_neg (by linarith),
    Real.exp_eq_exp, neg_inj, inv_inj] at he
  linarith

/-- At `1 / 2` the smooth transition has value `1 / 2`. -/
theorem smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have hd : (expNegInvGlue (1 / 2) + expNegInvGlue (1 - 1 / 2)) ≠ 0 :=
    (Real.smoothTransition.pos_denom _).ne'
  rw [Real.smoothTransition, div_eq_iff hd]
  norm_num
  ring

/-- At `1 / 2` the smooth transition has derivative `2`. -/
theorem hasDerivAt_smoothTransition_half : HasDerivAt Real.smoothTransition 2 (1 / 2) := by
  have hg : ∀ y : ℝ, 0 < y →
      HasDerivAt expNegInvGlue (Real.exp (-y⁻¹) * (y ^ 2)⁻¹) y := by
    intro y hy
    have h := ((hasDerivAt_inv hy.ne').neg).exp
    rw [neg_neg] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hy] with z hz
    simp [expNegInvGlue, not_le.2 hz]
  have h1 := hg (1 / 2) (by norm_num)
  have h2 : HasDerivAt (fun x : ℝ => expNegInvGlue (1 - x))
      (-(Real.exp (-(1 / 2 : ℝ)⁻¹) * ((1 / 2 : ℝ) ^ 2)⁻¹)) (1 / 2) := by
    have h := (hg (1 - 1 / 2) (by norm_num)).comp (1 / 2)
      ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)
    norm_num at h ⊢
    exact h
  have h := h1.div (h1.add h2) (Real.smoothTransition.pos_denom _).ne'
  refine h.congr_deriv ?_
  have he : expNegInvGlue (1 / 2) = Real.exp (-(1 / 2 : ℝ)⁻¹) := by norm_num [expNegInvGlue]
  have he' : expNegInvGlue (1 - 1 / 2) = Real.exp (-(1 / 2 : ℝ)⁻¹) := by norm_num [expNegInvGlue]
  simp only [Pi.add_apply, he, he']
  field_simp
  ring

/-- Where the bump `smoothTransition (2 - t * t)` takes the value `1 / 2`. -/
theorem sq_of_bump_eq_half {t : ℝ} (h : Real.smoothTransition (2 - t * t) = 1 / 2) :
    t * t = 3 / 2 := by
  linarith [eq_half_of_smoothTransition h]

/-- The derivative of the bump where it takes the value `1 / 2`. -/
theorem hasDerivAt_bump {t : ℝ} (ht : t * t = 3 / 2) :
    HasDerivAt (fun t => Real.smoothTransition (2 - t * t)) (-4 * t) t := by
  have hs : HasDerivAt (fun t : ℝ => 2 - t * t) (-(1 * t + t * 1)) t :=
    ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_sub 2
  have hx : (2 - t * t : ℝ) = 1 / 2 := by linarith
  refine ((hx.symm ▸ hasDerivAt_smoothTransition_half :
    HasDerivAt Real.smoothTransition 2 (2 - t * t)).comp t hs).congr_deriv ?_
  ring

end Skein
