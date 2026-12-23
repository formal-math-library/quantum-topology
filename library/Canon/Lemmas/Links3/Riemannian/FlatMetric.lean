/-
Curvature, Hessian, Laplacian and gradient for constant metrics, and the Gaussian potential.
-/
import Canon.Published3.Riemannian.Laplacian
import Canon.Published3.Riemannian.ScalarCurvature
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-!
# Flat space

Values of the notions of `Canon.Published3.Riemannian` for a metric with constant coefficients, for
the metric of Euclidean space, and for the Gaussian potential `|x|² / (4τ)`.
-/

namespace Published3.Riemannian.FlatMetric

section Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Christoffel symbols of a constant metric vanish. -/
theorem christoffel_eq_zero (B : E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) :
    _root_.Riemannian.christoffel (fun _ => B) y u v = 0 := by
  simp [_root_.Riemannian.christoffel, _root_.Riemannian.christoffelLower]

/-- The Hessian for a constant metric is the second derivative. -/
theorem hessian_eq (B : E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (y u v : E) :
    hessian (fun _ => B) f y u v = fderiv ℝ (fderiv ℝ f) y u v := by
  rw [hessian, christoffel_eq_zero, map_zero, sub_zero]

/-- The Hessian of a constant function vanishes. -/
theorem hessian_const (g : E → E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (y u v : E) :
    hessian g (fun _ => c) y u v = 0 := by
  simp [hessian]

end Constant

variable {n : ℕ}

/-- The Ricci tensor of a constant metric vanishes. -/
theorem ricci_eq_zero (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y v w : EuclideanSpace ℝ (Fin n)) : _root_.Riemannian.ricci (fun _ => B) y v w = 0 := by
  simp [_root_.Riemannian.ricci, _root_.Riemannian.curvature, christoffel_eq_zero]

/-- The scalar curvature of a constant metric vanishes. -/
theorem scalarCurvature_eq_zero
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : scalarCurvature (fun _ => B) y = 0 := by
  simp [scalarCurvature, ricciEndomorphism, ricci_eq_zero]

/-- The Laplacian of a constant function vanishes. -/
theorem laplacian_const (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : laplacian g (fun _ => c) y = 0 := by
  simp [laplacian, hessian_const]

/-- The gradient of a constant function vanishes. -/
theorem gradient_const (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : gradient g (fun _ => c) y = 0 := by
  simp [gradient_eq_inverse]

/-- The Laplacian for the metric of Euclidean space is the sum of the second partial derivatives. -/
theorem laplacian_eq (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    laplacian (fun _ => innerSL ℝ) f y = ∑ i, fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) := by
  have h : (Matrix.of fun i j : Fin n => innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))) = 1 := by
    ext i j
    rw [Matrix.of_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left, Matrix.one_apply]
    simp
  simp only [laplacian, h, inv_one, Matrix.one_apply, hessian_eq, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- If `a` represents the differential of `f`, it is the gradient for the metric of Euclidean
space. -/
theorem gradient_eq {f : EuclideanSpace ℝ (Fin n) → ℝ} {y a : EuclideanSpace ℝ (Fin n)}
    (h : fderiv ℝ f y = innerSL ℝ a) : gradient (fun _ => innerSL ℝ) f y = a := by
  have hinv : (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] _).IsInvertible :=
    ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv, rfl⟩
  rw [gradient_eq_inverse, h, hinv.inverse_apply_self]

/-- The differential of the Gaussian potential `|x|² / (4τ)`. -/
theorem fderiv_gaussian (τ : ℝ) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2 / (4 * τ)) =
      ((2 * τ)⁻¹ • innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] _) := by
  funext x
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const ((4 * τ)⁻¹)
  simp only [← div_eq_mul_inv] at h
  rw [h.fderiv]
  ext u
  simp
  ring

/-- The Hessian of the Gaussian potential `|x|² / (4τ)` is the inner product divided by `2τ`. -/
theorem hessian_gaussian (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (τ : ℝ) (y u v : EuclideanSpace ℝ (Fin n)) :
    hessian (fun _ => B) (fun x => ‖x‖ ^ 2 / (4 * τ)) y u v = inner ℝ u v / (2 * τ) := by
  rw [hessian_eq, fderiv_gaussian, ContinuousLinearMap.fderiv, smul_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, inv_mul_eq_div]

/-- The Laplacian of the Gaussian potential on Euclidean space is `n / (2τ)`. -/
theorem laplacian_gaussian (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    laplacian (fun _ => innerSL ℝ) (fun x => ‖x‖ ^ 2 / (4 * τ)) y = n / (2 * τ) := by
  simp only [laplacian_eq, ← hessian_eq (innerSL ℝ), hessian_gaussian]
  simp [div_eq_mul_inv]

/-- The gradient of the Gaussian potential on Euclidean space is `x / (2τ)`. -/
theorem gradient_gaussian (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gradient (fun _ => innerSL ℝ) (fun x => ‖x‖ ^ 2 / (4 * τ)) y = (2 * τ)⁻¹ • y :=
  gradient_eq (by rw [fderiv_gaussian, map_smul, smul_apply])

/-- The Laplacian on Euclidean space of a function of one coordinate is its second derivative. -/
theorem laplacian_coord {φ : ℝ → ℝ} {i : Fin n} {y : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ (y i)) :
    laplacian (fun _ => innerSL ℝ) (fun x => φ (x i)) y = deriv (deriv φ) (y i) := by
  let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have h1 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => φ (x i)) =ᶠ[nhds y]
      fun z => deriv φ (p z) • p := by
    filter_upwards [p.continuous.continuousAt.eventually (hφ.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z p.hasFDerivAt).fderiv
  have h2 : HasDerivAt (deriv φ) (deriv (deriv φ) (y i)) (p y) :=
    ((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have h3 : fderiv ℝ (fun z => deriv φ (p z) • p) y = _ :=
    ((h2.comp_hasFDerivAt y p.hasFDerivAt).smul_const p).fderiv
  rw [laplacian_eq, h1.fderiv_eq, h3,
    Finset.sum_eq_single i (fun j _ hj => by simp [p, hj.symm]) (by simp)]
  simp [p]

end Published3.Riemannian.FlatMetric
