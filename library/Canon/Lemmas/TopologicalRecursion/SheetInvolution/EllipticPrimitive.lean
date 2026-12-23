/-
The primitive of a Weierstrass form on a curve over a palindromic polynomial.
-/
import Canon.Analysis.Complex.TopologicalRecursion.LogCurve
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The Weierstrass forms of a palindromic curve

The curve `y ^ 2 = S(x)`, with `S` a palindromic polynomial of degree four, has the involution
`(x, y) ↦ (1 / x, y / x ^ 2)`.  For a root `a` of `S`, the form with a double pole at `a` and its
image under the involution add up to the differential of a function.

## Main definition

* `TopologicalRecursion.PalindromicCurve.form`: this form.

## Main result

* `TopologicalRecursion.PalindromicCurve.hasDerivAt_primitive`: the differential of the function.
-/

open Filter Set Polynomial
open scoped Topology Manifold ContDiff

noncomputable section

namespace TopologicalRecursion.PalindromicCurve

variable {S : ℂ[X]} {a : ℂ}

/-- The coefficient of the Weierstrass form with its double pole at the root `a` of `S`. -/
def coefficient (S : ℂ[X]) (a x : ℂ) : ℂ :=
  (derivative S).eval a / (4 * (x - a)) + (derivative (derivative S)).eval a / 24

/-- The function of `x` and `y` with the differential of the form and its image. -/
def primitive (a x y : ℂ) : ℂ :=
  y * (1 / a - a) / (2 * (x - a) * (x - 1 / a))

/-- The coefficient is continuous off the root. -/
theorem continuousAt_coefficient {z : ℂ} (hz : z ≠ a) : ContinuousAt (coefficient S a) z := by
  have h : 4 * (z - a) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.2 hz)
  unfold coefficient
  fun_prop (disch := assumption)

/-- A palindromic polynomial of degree four by its coefficients. -/
theorem exists_eq_of_reverse (hS : S.Monic) (h4 : S.natDegree = 4) (hr : S.reverse = S) :
    ∃ b c : ℂ, S = X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C b * X + 1 := by
  refine ⟨S.coeff 1, S.coeff 2, ?_⟩
  have h (n : ℕ) (hn : n ≤ 4) : S.coeff n = S.coeff (4 - n) := by
    conv_lhs => rw [← hr, coeff_reverse, h4, revAt_le hn]
  have h0 : S.coeff 4 = 1 := by rw [← h4]; exact hS
  conv_lhs => rw [S.as_sum_range_C_mul_X_pow' (n := 5) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h 0 (by norm_num), h 3 (by norm_num), h0]
  simp
  ring

/-- The derivative of the primitive along a path in the curve. -/
theorem hasDerivAt_primitive (hS : S.Monic) (h4 : S.natDegree = 4) (hr : S.reverse = S)
    (ha : S.eval a = 0) {x y : ℝ → ℂ} {x' y' : ℂ} {t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) (h : ∀ᶠ s in 𝓝 t, y s ^ 2 = S.eval (x s)) (h0 : x t ≠ 0) (h1 : x t ≠ a)
    (h2 : x t ≠ a⁻¹) (h3 : y t ≠ 0) :
    HasDerivAt (fun s => primitive a (x s) (y s))
      ((coefficient S a (x t) - coefficient S a (x t)⁻¹) * x' / y t) t := by
  obtain ⟨b, c, rfl⟩ := exists_eq_of_reverse hS h4 hr
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have hd1 : x t - a ≠ 0 := sub_ne_zero.2 h1
  have hd2 : x t - 1 / a ≠ 0 := sub_ne_zero.2 (by rwa [one_div])
  have hd3 : x t * a - 1 ≠ 0 := fun h4 => h2 (eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h4))
  have hy' : 2 * y t * y' = (4 * x t ^ 3 + 3 * b * x t ^ 2 + 2 * c * x t + b) * x' := by
    have h5 := (hy.pow 2).unique (HasDerivAt.congr_of_eventuallyEq
      (f := fun s => x s ^ 4 + b * x s ^ 3 + c * x s ^ 2 + b * x s + 1)
      (((((hx.pow 4).add ((hx.pow 3).const_mul b)).add ((hx.pow 2).const_mul c)).add
        (hx.const_mul b)).add_const 1) (h.mono fun s hs => by simp [hs]))
    simp at h5
    linear_combination h5
  have h6 := ((hy.mul_const (1 / a - a)).div (((hx.sub_const a).const_mul 2).mul
    (hx.sub_const (1 / a))) (mul_ne_zero (mul_ne_zero two_ne_zero hd1) hd2))
  refine h6.congr_deriv ?_
  have hv : y t ^ 2 = x t ^ 4 + b * x t ^ 3 + c * x t ^ 2 + b * x t + 1 := by
    simp [h.self_of_nhds]
  have hc : c = -(a ^ 4 + b * a ^ 3 + b * a + 1) / a ^ 2 := by
    have h7 : a ^ 4 + b * a ^ 3 + c * a ^ 2 + b * a + 1 = 0 := by simpa using ha
    field_simp
    linear_combination h7
  have hk : coefficient (X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C b * X + 1) a (x t) -
      coefficient (X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C b * X + 1) a (x t)⁻¹ =
      (4 * a ^ 3 + 3 * b * a ^ 2 + 2 * c * a + b) / 4 * (1 / (x t - a) + x t / (x t * a - 1)) := by
    have h8 : (x t)⁻¹ - a = (x t * a - 1) * -(x t)⁻¹ := by
      field_simp
      ring
    rw [coefficient, coefficient, h8]
    simp
    field_simp
    ring
  rw [eq_div_iff h3, hk, Pi.mul_apply]
  generalize x t = u at *
  generalize y t = v at *
  have h9 : (y' * (1 / a - a) * (2 * (u - a) * (u - 1 / a)) - v * (1 / a - a) *
      (2 * x' * (u - 1 / a) + 2 * (u - a) * x')) / (2 * (u - a) * (u - 1 / a)) ^ 2 * v =
      ((2 * v * y') / 2 * (1 / a - a) * (2 * (u - a) * (u - 1 / a)) - v ^ 2 * (1 / a - a) *
      (2 * x' * (u - 1 / a) + 2 * (u - a) * x')) / (2 * (u - a) * (u - 1 / a)) ^ 2 := by ring
  refine h9.trans ?_
  rw [hy', hv, hc]
  field_simp
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The Weierstrass form on the curve, with its double pole over the root `a` of `S`. -/
def form (S : ℂ[X]) (a : ℂ) (x y : M → ℂ) (p : M) : ℂ :=
  coefficient S a (x p) * x p / y p * dlog x p

end TopologicalRecursion.PalindromicCurve

end
