/-
Two explicit smooth functions of one variable used to bend a strand of a tangle into a dip: a
plateau and the height profile of the dip.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The profile of a dip

* `TangleB.plateau a b`: a smooth function with values in `[0, 1]` that is `1` on `[-a, a]` and
  `0` outside `(-b, b)`.
* `TangleB.dipHeight c r`: the height profile `t ↦ c / 4 + c / (2 r) (√(t² + r²) - r)` of a dip
  of the shape of a branch of a hyperbola.  It is smooth, even, and strictly increasing in `|t|`;
  its only critical point is a nondegenerate minimum at `0`.
-/

open scoped ContDiff

namespace TangleB

/-! ### The plateau -/

/-- A smooth plateau: `1` where `|ξ| ≤ a` and `0` where `b ≤ |ξ|`. -/
noncomputable def plateau (a b ξ : ℝ) : ℝ :=
  Real.smoothTransition ((b ^ 2 - ξ ^ 2) / (b ^ 2 - a ^ 2))

theorem contDiff_plateau (a b : ℝ) : ContDiff ℝ ∞ (plateau a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

theorem plateau_nonneg (a b ξ : ℝ) : 0 ≤ plateau a b ξ :=
  Real.smoothTransition.nonneg _

theorem plateau_le_one (a b ξ : ℝ) : plateau a b ξ ≤ 1 :=
  Real.smoothTransition.le_one _

theorem plateau_eq_one {a b ξ : ℝ} (ha : 0 ≤ a) (hab : a < b) (h : |ξ| ≤ a) :
    plateau a b ξ = 1 := by
  have h1 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have h2 : ξ ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs ξ]
    exact pow_le_pow_left₀ (abs_nonneg ξ) h 2
  exact Real.smoothTransition.one_of_one_le ((one_le_div h1).2 (by linarith))

theorem plateau_eq_zero {a b ξ : ℝ} (ha : 0 ≤ a) (hab : a < b) (h : b ≤ |ξ|) :
    plateau a b ξ = 0 := by
  have h1 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have h2 : b ^ 2 ≤ ξ ^ 2 := by
    rw [← sq_abs ξ]
    exact pow_le_pow_left₀ (by linarith) h 2
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)

/-! ### The height of the dip -/

/-- The height profile of a dip of depth parameter `c` and width parameter `r`. -/
noncomputable def dipHeight (c r t : ℝ) : ℝ :=
  c / 4 + c / (2 * r) * (Real.sqrt (t ^ 2 + r ^ 2) - r)

section

variable {c r : ℝ}

theorem dipHeight_zero (hr : 0 < r) : dipHeight c r 0 = c / 4 := by
  unfold dipHeight
  rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hr.le, sub_self, mul_zero, add_zero]

theorem contDiff_dipHeight (hr : 0 < r) : ContDiff ℝ ∞ (dipHeight c r) := by
  have h : ∀ t : ℝ, t ^ 2 + r ^ 2 ≠ 0 := fun t => by positivity
  exact contDiff_const.add (contDiff_const.mul
    ((((contDiff_id.pow 2).add contDiff_const).sqrt h).sub contDiff_const))

/-- The profile is strictly increasing in `|t|`. -/
theorem dipHeight_lt_iff (hc : 0 < c) (hr : 0 < r) {t t' : ℝ} :
    dipHeight c r t < dipHeight c r t' ↔ |t| < |t'| := by
  have h1 : 0 < c / (2 * r) := by positivity
  unfold dipHeight
  rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ h1, sub_lt_sub_iff_right,
    Real.sqrt_lt_sqrt_iff (by positivity), add_lt_add_iff_right, sq_lt_sq]

theorem dipHeight_le_iff (hc : 0 < c) (hr : 0 < r) {t t' : ℝ} :
    dipHeight c r t ≤ dipHeight c r t' ↔ |t| ≤ |t'| := by
  rw [← not_lt, ← not_lt, dipHeight_lt_iff hc hr]

theorem dipHeight_eq_iff (hc : 0 < c) (hr : 0 < r) {t t' : ℝ} :
    dipHeight c r t = dipHeight c r t' ↔ |t| = |t'| := by
  rw [le_antisymm_iff, le_antisymm_iff, dipHeight_le_iff hc hr, dipHeight_le_iff hc hr]

/-- The lowest value of the profile is `c / 4`. -/
theorem le_dipHeight (hc : 0 < c) (hr : 0 < r) (t : ℝ) : c / 4 ≤ dipHeight c r t := by
  rw [← dipHeight_zero (c := c) hr, dipHeight_le_iff hc hr, abs_zero]
  exact abs_nonneg t

/-- The profile grows at most linearly, with the slope `c / (2 r)`. -/
theorem dipHeight_le (hc : 0 < c) (hr : 0 < r) (t : ℝ) :
    dipHeight c r t ≤ c / 4 + c / (2 * r) * |t| := by
  have h1 : 0 < c / (2 * r) := by positivity
  have h2 : Real.sqrt (t ^ 2 + r ^ 2) ≤ |t| + r := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  unfold dipHeight
  nlinarith

/-- The derivative of the profile. -/
theorem hasDerivAt_dipHeight (hr : 0 < r) (t : ℝ) :
    HasDerivAt (dipHeight c r) (c / (2 * r) * (t / Real.sqrt (t ^ 2 + r ^ 2))) t := by
  have h0 : t ^ 2 + r ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + r ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id t).pow 2).add_const (r ^ 2)
  have h2 := h1.sqrt h0
  have h3 : 2 * t / (2 * Real.sqrt (t ^ 2 + r ^ 2)) = t / Real.sqrt (t ^ 2 + r ^ 2) := by
    rw [mul_div_mul_left _ _ two_ne_zero]
  rw [h3] at h2
  have h4 := ((h2.sub_const r).const_mul (c / (2 * r))).const_add (c / 4)
  exact h4

theorem deriv_dipHeight (hr : 0 < r) (t : ℝ) :
    deriv (dipHeight c r) t = c / (2 * r) * (t / Real.sqrt (t ^ 2 + r ^ 2)) :=
  (hasDerivAt_dipHeight hr t).deriv

theorem deriv_dipHeight_pos (hc : 0 < c) (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    0 < deriv (dipHeight c r) t := by
  rw [deriv_dipHeight hr]
  have : 0 < Real.sqrt (t ^ 2 + r ^ 2) := Real.sqrt_pos.2 (by positivity)
  positivity

theorem deriv_dipHeight_neg (hc : 0 < c) (hr : 0 < r) {t : ℝ} (ht : t < 0) :
    deriv (dipHeight c r) t < 0 := by
  rw [deriv_dipHeight hr]
  have h1 : 0 < Real.sqrt (t ^ 2 + r ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < c / (2 * r) := by positivity
  exact mul_neg_of_pos_of_neg h2 (div_neg_of_neg_of_pos ht h1)

theorem deriv_dipHeight_zero (hr : 0 < r) : deriv (dipHeight c r) 0 = 0 := by
  rw [deriv_dipHeight hr, zero_div, mul_zero]

/-- The critical point of the profile at `0` is nondegenerate: the second derivative there is
`c / (2 r²)`. -/
theorem iteratedDeriv_two_dipHeight_zero (hr : 0 < r) :
    iteratedDeriv 2 (dipHeight c r) 0 = c / (2 * r) * (1 / r) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have e : deriv (dipHeight c r) = fun t => c / (2 * r) * (t / Real.sqrt (t ^ 2 + r ^ 2)) :=
    funext fun t => deriv_dipHeight hr t
  rw [e]
  have h0 : (0 : ℝ) ^ 2 + r ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + r ^ 2) (2 * (0 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).add_const (r ^ 2)
  have h2 := h1.sqrt h0
  have hs : Real.sqrt ((0 : ℝ) ^ 2 + r ^ 2) = r := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hr.le]
  have h3 := (hasDerivAt_id (0 : ℝ)).div h2 (by rw [hs]; exact hr.ne')
  have h4 := h3.const_mul (c / (2 * r))
  have h5 : (1 * Real.sqrt ((0 : ℝ) ^ 2 + r ^ 2) -
      id (0 : ℝ) * (2 * 0 / (2 * Real.sqrt ((0 : ℝ) ^ 2 + r ^ 2)))) /
        Real.sqrt ((0 : ℝ) ^ 2 + r ^ 2) ^ 2 = 1 / r := by
    rw [hs]
    simp only [id, zero_mul, sub_zero, one_mul]
    field_simp
  rw [h5] at h4
  exact h4.deriv

theorem iteratedDeriv_two_dipHeight_zero_pos (hc : 0 < c) (hr : 0 < r) :
    0 < iteratedDeriv 2 (dipHeight c r) 0 := by
  rw [iteratedDeriv_two_dipHeight_zero hr]
  positivity

end

end TangleB
