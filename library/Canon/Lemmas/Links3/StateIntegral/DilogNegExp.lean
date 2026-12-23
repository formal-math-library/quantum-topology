import Canon.Lemmas.QuantisationTheory.FiveTwoIntegral.Exponent

/-!
# The dilogarithm of `-exp x`

The function `Li₂(-exp x)` is holomorphic in the strip `|Im x| < π`; its derivative is
`-log (1 + exp x)`.

* `Published3.Links.hasDerivAt_dilog_neg_exp`, `Published3.Links.deriv_deriv_dilog_neg_exp`: the
  first two derivatives.
* `Published3.Links.dilog_neg_one`: the value at `x = 0`.
-/

namespace Published3.Links

open Complex Filter Topology
open scoped Real

/-- The derivative of `Li₂(-exp x)` in the strip. -/
theorem hasDerivAt_dilog_neg_exp {x : ℂ} (hx : |x.im| < π) :
    HasDerivAt (fun y => dilog (-exp y)) (-log (1 + exp x)) x := by
  refine ((hasDerivAt_dilog_of_one_sub_mem_slitPlane (neg_ne_zero.2 (exp_ne_zero x))
    (by rw [sub_neg_eq_add]; exact AndersenKashaev.one_add_exp_mem_slitPlane hx)).comp x
    (Complex.hasDerivAt_exp x).neg).congr_deriv ?_
  have := exp_ne_zero x
  rw [sub_neg_eq_add]
  field_simp

/-- The second derivative of `Li₂(-exp x)`, near a point of the strip. -/
theorem deriv_deriv_dilog_neg_exp {x : ℂ} (hx : |x.im| < π) :
    deriv (deriv fun y => dilog (-exp y)) =ᶠ[𝓝 x] fun y => -(exp y / (1 + exp y)) := by
  have hopen : IsOpen {y : ℂ | |y.im| < π} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  have h : deriv (fun y => dilog (-exp y)) =ᶠ[𝓝 y] fun y => -log (1 + exp y) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact (hasDerivAt_dilog_neg_exp hz).deriv
  rw [h.deriv_eq]
  exact (AndersenKashaev.hasDerivAt_log_one_add_exp hy).neg.deriv

/-- The value of the dilogarithm at `-1`. -/
theorem dilog_neg_one : dilog (-1) = -(π ^ 2 / 12) := by
  have h := AndersenKashaev.sinhMoment_zero (u := 0) (by simp [Real.pi_pos])
  rw [QuantisationTheory.FiveTwo.sinhMoment_zero_zero, exp_zero] at h
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp at h
  linear_combination h / 24

end Published3.Links
