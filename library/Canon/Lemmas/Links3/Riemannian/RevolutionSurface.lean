/-
An example for second derivatives of the curvature: the metric dr² + r⁴ dμ² + dλ².
-/
import Canon.Lemmas.Links3.Riemannian.ConnectionDerivative
import Canon.Lemmas.Links3.Riemannian.InverseMetric
import Canon.Lemmas.Links3.Riemannian.WarpedRicci
import Canon.Published3.Riemannian.Hessian
import Canon.Published3.Riemannian.RoughLaplacian
import Canon.Published3.Riemannian.ScalarCurvature
import Canon.Published3.Riemannian.TwoTensor

/-!
# The metric `dr² + r⁴ dμ² + dλ²`

The product of a surface of revolution of the curvature `-2 / r²` and a line. Its Ricci tensor is
not parallel, so it tells apart expressions in the derivatives of the curvature.
-/

namespace Published3.Riemannian.RevolutionSurface

open Filter Topology
open _root_.Riemannian (E3 warpedMetric christoffel ricci)

/-- The metric `dr² + r⁴ dμ² + dλ²` in the coordinates `(r, μ, λ)`, where `r ≠ 0`. -/
noncomputable def metric : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  warpedMetric (fun r => r ^ 2) fun _ => 1

variable {z : E3}

/-- The metric in coordinates. -/
theorem metric_apply (u v : E3) :
    metric z u v = u 0 * v 0 + z 0 ^ 4 * (u 1 * v 1) + u 2 * v 2 := by
  rw [metric, _root_.Riemannian.warpedMetric_apply]
  ring

/-- The derivatives of the function `r²`. -/
theorem deriv_sq (s : ℝ) :
    deriv (fun r : ℝ => r ^ 2) s = 2 * s ∧ deriv (deriv fun r : ℝ => r ^ 2) s = 2 := by
  have h : deriv (fun r : ℝ => r ^ 2) = fun r => 2 * r := by
    funext r
    simp
  simp [h]

/-- The Christoffel symbols. -/
theorem christoffel_eq (hz : z 0 ≠ 0) (u v : E3) :
    christoffel metric z u v =
      !₂[-(2 * z 0 ^ 3 * (u 1 * v 1)), 2 / z 0 * (u 0 * v 1 + u 1 * v 0), 0] := by
  rw [metric, Warped.christoffel_eq (f := fun r => r ^ 2) (by fun_prop) (by fun_prop) (by simpa)
    one_ne_zero, _root_.Riemannian.warpedChristoffel]
  ext i
  fin_cases i <;> simp [(deriv_sq (z 0)).1] <;> left
  · ring
  · field_simp

/-- The inverse of the metric. -/
theorem inverseMetric_eq (hz : z 0 ≠ 0) :
    inverseMetric metric z = Matrix.diagonal ![1, 1 / z 0 ^ 4, 1] := by
  rw [metric, inverseMetric_warpedMetric (f := fun r => r ^ 2) (by simpa) one_ne_zero]
  congr 2
  ext k
  fin_cases k <;> simp
  ring

/-- The curvature tensor. -/
theorem curvature_eq (hz : z 0 ≠ 0) (u v w : E3) :
    _root_.Riemannian.curvature metric z u v w =
      !₂[-(2 * z 0 ^ 2 * (u 0 * v 1 - u 1 * v 0) * w 1),
        2 / z 0 ^ 2 * (u 0 * v 1 - u 1 * v 0) * w 0, 0] := by
  ext k
  rw [metric, Warped.curvature_coord (f := fun r => r ^ 2) (by fun_prop) (by fun_prop) (by simpa)
    one_ne_zero, (deriv_sq (z 0)).2]
  fin_cases k <;> simp

/-- The Ricci tensor. -/
theorem ricci_eq (hz : z 0 ≠ 0) (v w : E3) :
    ricci metric z v w = -(2 / z 0 ^ 2 * (v 0 * w 0) + 2 * z 0 ^ 2 * (v 1 * w 1)) := by
  rw [metric, Warped.ricci_eq (f := fun r => r ^ 2) (by fun_prop) (by fun_prop) (by simpa)
    one_ne_zero, (deriv_sq (z 0)).2]
  simp

/-- The derivative of a function of the coordinate `r`. -/
theorem fderiv_coord {F : E3 → ℝ} {φ : ℝ → ℝ} {φ' : ℝ} (hF : F =ᶠ[𝓝 z] fun w => φ (w 0))
    (hφ : HasDerivAt φ φ' (z 0)) (u : E3) : fderiv ℝ F z u = φ' * u 0 := by
  have hp : HasFDerivAt (fun w : E3 => w 0) (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have h : HasFDerivAt (fun w : E3 => φ (w 0)) (φ' • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)) z :=
    hφ.comp_hasFDerivAt z hp
  rw [hF.fderiv_eq, h.fderiv]
  simp

/-- The points where the metric is of the same form are a neighbourhood. -/
theorem eventually_ne (hz : z 0 ≠ 0) : ∀ᶠ w : E3 in 𝓝 z, w 0 ≠ 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.eventually_ne hz

/-- The components of the Ricci tensor: `-2 / r²` and `-2 r²`. -/
theorem ricciComponents_eq (hz : z 0 ≠ 0) (i j : Fin 3) :
    ricciComponents metric ![i, j] z =
      !![-(2 / z 0 ^ 2), 0, 0; 0, -(2 * z 0 ^ 2), 0; 0, 0, 0] i j := by
  rw [ricciComponents, ricci_eq hz]
  fin_cases i <;> fin_cases j <;> simp

/-- The derivatives of the components of the Ricci tensor. -/
theorem fderiv_ricciComponents (hz : z 0 ≠ 0) (i j : Fin 3) (u : E3) :
    fderiv ℝ (ricciComponents metric ![i, j]) z u =
      !![4 / z 0 ^ 3, 0, 0; 0, -(4 * z 0), 0; 0, 0, 0] i j * u 0 := by
  refine fderiv_coord (φ := fun r => !![-(2 / r ^ 2), 0, 0; 0, -(2 * r ^ 2), 0; 0, 0, 0] i j)
    ((eventually_ne hz).mono fun w hw => ricciComponents_eq hw i j) ?_ u
  have h1 : HasDerivAt (fun r : ℝ => -(2 / r ^ 2)) (4 / z 0 ^ 3) (z 0) := by
    have := ((hasDerivAt_pow 2 (z 0)).inv (pow_ne_zero 2 hz)).const_mul (-2)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    · field_simp
      ring
    · simp [div_eq_mul_inv]
  have h2 : HasDerivAt (fun r : ℝ => -(2 * r ^ 2)) (-(4 * z 0)) (z 0) :=
    ((hasDerivAt_pow 2 (z 0)).const_mul 2).neg.congr_deriv (by ring)
  fin_cases i <;> fin_cases j <;> simp [h1, h2, hasDerivAt_const]

/-- The covariant derivative of the Ricci tensor: the components `4 / r³` and `4 r`. -/
theorem connectionDerivative_ricci (hz : z 0 ≠ 0) (a i j : Fin 3) :
    connectionDerivative (christoffel metric) (ricciComponents metric) ![a, i, j] z =
      if a = 0 then !![4 / z 0 ^ 3, 0, 0; 0, 4 * z 0, 0; 0, 0, 0] i j else 0 := by
  rw [connectionDerivative_two, fderiv_ricciComponents hz]
  simp only [Fin.sum_univ_three, christoffel_eq hz, ricciComponents_eq hz]
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- The derivatives of the covariant derivative of the Ricci tensor. -/
theorem fderiv_connectionDerivative_ricci (hz : z 0 ≠ 0) (a i j : Fin 3) (u : E3) :
    fderiv ℝ (connectionDerivative (christoffel metric) (ricciComponents metric) ![a, i, j]) z u =
      if a = 0 then !![-(12 / z 0 ^ 4), 0, 0; 0, 4, 0; 0, 0, 0] i j * u 0 else 0 := by
  have h1 : HasDerivAt (fun r : ℝ => 4 / r ^ 3) (-(12 / z 0 ^ 4)) (z 0) := by
    have := ((hasDerivAt_pow 3 (z 0)).inv (pow_ne_zero 3 hz)).const_mul 4
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    · field_simp
      ring
    · simp [div_eq_mul_inv]
  have h2 : HasDerivAt (fun r : ℝ => 4 * r) 4 (z 0) :=
    ((hasDerivAt_id (z 0)).const_mul 4).congr_deriv (by ring)
  rw [fderiv_coord
    (φ := fun r => if a = 0 then !![4 / r ^ 3, 0, 0; 0, 4 * r, 0; 0, 0, 0] i j else 0)
    (φ' := if a = 0 then !![-(12 / z 0 ^ 4), 0, 0; 0, 4, 0; 0, 0, 0] i j else 0)
    ((eventually_ne hz).mono fun w hw => connectionDerivative_ricci hw a i j) _ u]
  · split_ifs <;> simp
  · split_ifs
    · fin_cases i <;> fin_cases j <;> simp [h1, h2, hasDerivAt_const]
    · exact hasDerivAt_const _ _

/-- The rough Laplacian of the Ricci tensor is `-4 / r⁴` times the metric of the surface. -/
theorem roughLaplacian_ricci (hz : z 0 ≠ 0) (i j : Fin 3) :
    roughLaplacian (christoffel metric) (inverseMetric metric) (ricciComponents metric) ![i, j] z =
      !![-(4 / z 0 ^ 4), 0, 0; 0, -4, 0; 0, 0, 0] i j := by
  have hc : ∀ a b, (Fin.cons a (Fin.cons b ![i, j]) : Fin 4 → Fin 3) = ![a, b, i, j] :=
    fun _ _ => rfl
  simp only [roughLaplacian, hc, inverseMetric_eq hz, connectionDerivative_three,
    Fin.sum_univ_three, fderiv_connectionDerivative_ricci hz, connectionDerivative_ricci hz,
    christoffel_eq hz]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- The inverse of the metric as a linear map. -/
theorem inverse_metric (hz : z 0 ≠ 0) :
    (metric z).inverse = _root_.Riemannian.warpedInverse (fun r => r ^ 2) (fun _ => 1) z :=
  _root_.Riemannian.inverse_warpedMetric (f := fun r => r ^ 2) (by simpa) one_ne_zero

/-- The Ricci endomorphism is `-2 / r²` on the surface. -/
theorem ricciEndomorphism_eq (hz : z 0 ≠ 0) (v : E3) :
    ricciEndomorphism metric z v = !₂[-(2 / z 0 ^ 2 * v 0), -(2 / z 0 ^ 2 * v 1), 0] := by
  rw [ricciEndomorphism, inverse_metric hz, _root_.Riemannian.warpedInverse_apply,
    Fin.sum_univ_three]
  ext i
  fin_cases i <;> simp [ricci_eq hz]
  field_simp

/-- The scalar curvature is `-4 / r²`. -/
theorem scalarCurvature_eq (hz : z 0 ≠ 0) : scalarCurvature metric z = -(4 / z 0 ^ 2) := by
  simp [scalarCurvature, ricciEndomorphism_eq hz, Fin.sum_univ_three]
  ring

/-- The differential of the scalar curvature is `8 / r³ dr`. -/
theorem fderiv_scalarCurvature (hz : z 0 ≠ 0) : fderiv ℝ (scalarCurvature metric) z =
    (8 / z 0 ^ 3) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) := by
  have hd : HasDerivAt (fun r : ℝ => -(4 / r ^ 2)) (8 / z 0 ^ 3) (z 0) := by
    have := ((hasDerivAt_pow 2 (z 0)).inv (pow_ne_zero 2 hz)).const_mul (-4)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    · field_simp
      ring
    · simp [div_eq_mul_inv]
  ext u
  rw [fderiv_coord ((eventually_ne hz).mono fun w hw => scalarCurvature_eq hw) hd u]
  simp

/-- The gradient of the scalar curvature is `8 / r³ ∂_r`. -/
theorem gradient_scalarCurvature (hz : z 0 ≠ 0) :
    gradient metric (scalarCurvature metric) z = !₂[8 / z 0 ^ 3, 0, 0] := by
  rw [gradient_eq_inverse, inverse_metric hz, _root_.Riemannian.warpedInverse_apply,
    fderiv_scalarCurvature hz]
  ext i
  fin_cases i <;> simp

/-- The Hessian of the scalar curvature. -/
theorem hessian_scalarCurvature (hz : z 0 ≠ 0) (i j : Fin 3) :
    hessian metric (scalarCurvature metric) z (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = !![-(24 / z 0 ^ 4), 0, 0; 0, 16, 0; 0, 0, 0] i j := by
  have h2 : fderiv ℝ (fderiv ℝ (scalarCurvature metric)) z =
      (-(24 / z 0 ^ 4) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) := by
    have hd : HasDerivAt (fun r : ℝ => 8 / r ^ 3) (-(24 / z 0 ^ 4)) (z 0) := by
      have := ((hasDerivAt_pow 3 (z 0)).inv (pow_ne_zero 3 hz)).const_mul 8
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      · field_simp
        ring
      · simp [div_eq_mul_inv]
    have hp : HasFDerivAt (fun w : E3 => w 0) (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    have hF : fderiv ℝ (scalarCurvature metric) =ᶠ[𝓝 z]
        fun w => (8 / w 0 ^ 3) • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) :=
      (eventually_ne hz).mono fun w hw => fderiv_scalarCurvature hw
    rw [hF.fderiv_eq]
    exact ((hd.comp_hasFDerivAt z hp).smul_const (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)).fderiv
  rw [hessian, h2, fderiv_scalarCurvature hz, christoffel_eq hz]
  fin_cases i <;> fin_cases j <;> simp
  field_simp
  norm_num

/-- The curvature tensor acts on the Ricci tensor by `4 / r⁴` times the metric of the surface. -/
theorem curvatureAction_ricci (hz : z 0 ≠ 0) (i j : Fin 3) :
    curvatureAction metric (ricciComponents metric) ![i, j] z =
      !![4 / z 0 ^ 4, 0, 0; 0, 4, 0; 0, 0, 0] i j := by
  simp only [curvatureAction, inverseMetric_eq hz, ricciComponents_eq hz, curvature_eq hz,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> norm_num

/-- The square of the Ricci tensor is `4 / r⁴` times the metric of the surface. -/
theorem composeTwoTensors_ricci (hz : z 0 ≠ 0) (i j : Fin 3) :
    composeTwoTensors metric (ricciComponents metric) (ricciComponents metric) ![i, j] z =
      !![4 / z 0 ^ 4, 0, 0; 0, 4, 0; 0, 0, 0] i j := by
  simp only [composeTwoTensors, inverseMetric_eq hz, ricciComponents_eq hz, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> norm_num

end Published3.Riemannian.RevolutionSurface
