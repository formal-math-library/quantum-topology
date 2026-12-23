/-
A geodesic and a horocycle in hyperbolic space in horospherical coordinates.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Links3.Riemannian.WarpedRicci
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two curves in hyperbolic space

In the upper half-space with the height `y = e^{-r}` the metric of hyperbolic space is
`dr² + e^{2r} (dμ² + dλ²)`. This file computes its Christoffel symbols and the derivatives of two
curves:

* the half circle `μ² + y² = 1`, `λ = 0`, which is `t ↦ (log (cosh t), tanh t, 0)`;
* the horocycle `y = 1`, `λ = 0`, which is `t ↦ (0, t, 0)`, with the vectors `(sin t, cos t, 0)`.
-/

namespace Published3.Riemannian.HyperbolicCurves

open _root_.Riemannian (christoffel warpedMetric)

/-- The Christoffel symbols of the metric `dr² + e^{2r} (dμ² + dλ²)`. -/
theorem christoffel_exp (y u v : EuclideanSpace ℝ (Fin 3)) :
    christoffel (warpedMetric Real.exp Real.exp) y u v =
      !₂[-(Real.exp (y 0) ^ 2 * (u 1 * v 1 + u 2 * v 2)), u 0 * v 1 + u 1 * v 0,
        u 0 * v 2 + u 2 * v 0] := by
  rw [Warped.christoffel_eq Real.differentiableAt_exp Real.differentiableAt_exp
    (Real.exp_ne_zero _) (Real.exp_ne_zero _), _root_.Riemannian.warpedChristoffel]
  ext i
  fin_cases i <;> simp
  ring

/-- The derivative of the hyperbolic tangent. -/
theorem hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh ((Real.cosh t ^ 2)⁻¹) t := by
  have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have he : Real.tanh = Real.sinh / Real.cosh := funext fun s => Real.tanh_eq_sinh_div_cosh s
  rw [he]
  refine h.congr_deriv ?_
  rw [div_eq_mul_inv, ← sq, ← sq, Real.cosh_sq_sub_sinh_sq, one_mul]

/-- The velocity of the half circle. -/
theorem hasDerivAt_halfCircle (t : ℝ) :
    HasDerivAt (fun t : ℝ => !₂[Real.log (Real.cosh t), Real.tanh t, 0])
      !₂[Real.tanh t, (Real.cosh t ^ 2)⁻¹, 0] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · simpa [Real.tanh_eq_sinh_div_cosh] using
      (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
  · simpa using hasDerivAt_tanh t
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- The velocity of the half circle as a function of the time. -/
theorem deriv_halfCircle :
    deriv (fun t : ℝ => !₂[Real.log (Real.cosh t), Real.tanh t, 0]) =
      fun t => !₂[Real.tanh t, (Real.cosh t ^ 2)⁻¹, 0] :=
  funext fun t => (hasDerivAt_halfCircle t).deriv

/-- The second derivative of the half circle. -/
theorem hasDerivAt_deriv_halfCircle (t : ℝ) :
    HasDerivAt (fun t : ℝ => !₂[Real.tanh t, (Real.cosh t ^ 2)⁻¹, 0])
      !₂[(Real.cosh t ^ 2)⁻¹, -(2 * Real.tanh t * (Real.cosh t ^ 2)⁻¹), 0] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · simpa using hasDerivAt_tanh t
  · have h := ((Real.hasDerivAt_cosh t).pow 2).inv (pow_ne_zero 2 (Real.cosh_pos t).ne')
    refine h.congr_deriv ?_
    have hc := (Real.cosh_pos t).ne'
    simp [Real.tanh_eq_sinh_div_cosh]
    field_simp
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- The acceleration of the half circle: it solves the equation `c'' = -Γ(c', c')`. -/
theorem acceleration_halfCircle (t : ℝ) :
    !₂[(Real.cosh t ^ 2)⁻¹, -(2 * Real.tanh t * (Real.cosh t ^ 2)⁻¹), 0] =
      -christoffel (warpedMetric Real.exp Real.exp) !₂[Real.log (Real.cosh t), Real.tanh t, 0]
        !₂[Real.tanh t, (Real.cosh t ^ 2)⁻¹, 0] !₂[Real.tanh t, (Real.cosh t ^ 2)⁻¹, 0] := by
  have hc := (Real.cosh_pos t).ne'
  rw [christoffel_exp]
  ext i
  fin_cases i
  · simp [Real.exp_log (Real.cosh_pos t)]
    field_simp
  · simp
    ring
  · simp

/-- The velocity of the horocycle. -/
theorem hasDerivAt_horocycle (t : ℝ) :
    HasDerivAt (fun t : ℝ => !₂[0, t, 0]) !₂[0, 1, 0] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_id' t
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- The velocity of the horocycle as a function of the time. -/
theorem deriv_horocycle :
    deriv (fun t : ℝ => !₂[0, t, 0]) = fun _ => (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) :=
  funext fun t => (hasDerivAt_horocycle t).deriv

/-- The derivative of the turning vectors along the horocycle. -/
theorem hasDerivAt_turning (t : ℝ) :
    HasDerivAt (fun t : ℝ => !₂[Real.sin t, Real.cos t, 0]) !₂[Real.cos t, -Real.sin t, 0] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · simpa using Real.hasDerivAt_sin t
  · simpa using Real.hasDerivAt_cos t
  · simpa using hasDerivAt_const t (0 : ℝ)

end Published3.Riemannian.HyperbolicCurves
