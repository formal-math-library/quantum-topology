/-
Scalar curvature and Laplacian of conformally flat metrics on the plane, and the cigar soliton.
-/
import Canon.Lemmas.Links3.Riemannian.ConformalChange
import Canon.Lemmas.Links3.Riemannian.FlatMetric
import Canon.Lemmas.Links3.Riemannian.ScalarCurvatureSum

/-!
# Conformal metrics on the plane

For a function `φ` on the plane let `g = e^{2φ} (dx² + dy²)`, and let `Δ₀` be the flat Laplacian.

* `Published3.Riemannian.ConformalPlane.laplacian_eq`: the Laplacian of `g` is `e^{-2φ} Δ₀`.
* `Published3.Riemannian.ConformalPlane.scalarCurvature_eq`: the scalar curvature of `g` is
  `-2 e^{-2φ} Δ₀φ`.
* `Published3.Riemannian.ConformalPlane.scalarCurvature_cigar`: the cigar soliton, the metric with
  `e^{2φ} = 1 / (1 + x² + y²)`, has the scalar curvature `4 / (1 + x² + y²)`.
-/

open Set
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace Published3.Riemannian.ConformalPlane

open _root_.Riemannian (IsMetricOn christoffel ricci)

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The flat metric of the plane. -/
noncomputable abbrev flat : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ := fun _ => innerSL ℝ

variable {φ f : Plane → ℝ} {y : Plane}

/-- The flat metric is a metric on the plane. -/
theorem isMetricOn_flat : IsMetricOn flat univ where
  isOpen := isOpen_univ
  contDiffOn := contDiffOn_const
  symm _ u v := real_inner_comm v u
  pos _ _ _ hu := real_inner_self_pos.2 hu

/-- The flat metric on two basis vectors. -/
theorem flat_single (y : Plane) (i j : Fin 2) :
    flat y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = if i = j then 1 else 0 := by
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp

/-- The flat gradient has the partial derivatives as components. -/
theorem gradient_flat_apply (φ : Plane → ℝ) (y : Plane) (i : Fin 2) :
    gradient flat φ y i = fderiv ℝ φ y (EuclideanSpace.single i 1) := by
  rw [← metric_gradient_apply isMetricOn_flat (mem_univ y), innerSL_apply_apply,
    EuclideanSpace.inner_single_right]
  simp

/-- The inverse of the conformal metric. -/
theorem inverseMetric_eq (φ : Plane → ℝ) (y : Plane) :
    inverseMetric (conformalMetric flat φ) y = Real.exp (-(2 * φ y)) • 1 := by
  have h : (Matrix.of fun i j => conformalMetric flat φ y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) = Real.exp (2 * φ y) • 1 := by
    ext i j
    rw [Matrix.of_apply, conformalMetric_apply, flat_single y, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
  rw [inverseMetric, h, Real.exp_neg]
  refine Matrix.inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, inv_mul_cancel₀ (Real.exp_ne_zero _), one_smul, one_mul]

/-- **The Laplacian of a conformal metric on the plane** is the flat one times `e^{-2φ}`. -/
theorem laplacian_eq (hφ : DifferentiableAt ℝ φ y) :
    laplacian (conformalMetric flat φ) f y = Real.exp (-(2 * φ y)) * laplacian flat f y := by
  have h : ∀ i : Fin 2, christoffel (conformalMetric flat φ) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) =
        (2 * fderiv ℝ φ y (EuclideanSpace.single i 1)) • EuclideanSpace.single i 1 -
          gradient flat φ y := fun i => by
    rw [christoffel_conformalMetric isMetricOn_flat (mem_univ y) hφ, flat_single y,
      FlatMetric.christoffel_eq_zero]
    simp
    module
  have hg := gradient_flat_apply φ y
  have hs : gradient flat φ y = ∑ i, fderiv ℝ φ y (EuclideanSpace.single i 1) •
      EuclideanSpace.single i (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [hg]
  change ∑ i, ∑ j, inverseMetric (conformalMetric flat φ) y i j * _ = _
  rw [inverseMetric_eq, FlatMetric.laplacian_eq]
  simp only [hessian, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, h, hs]
  simp
  ring

/-- **The scalar curvature of a conformal metric on the plane** is `-2 e^{-2φ} Δ₀φ`. -/
theorem scalarCurvature_eq (hφ : ContDiff ℝ 2 φ) (y : Plane) :
    scalarCurvature (conformalMetric flat φ) y =
      -2 * Real.exp (-(2 * φ y)) * laplacian flat φ y := by
  have hA : ∀ (u : Plane) (i : Fin 2), conformalEndomorphism flat φ y u i =
      conformalTensor flat φ y u (EuclideanSpace.single i 1) := fun u i => by
    rw [← metric_conformalEndomorphism isMetricOn_flat (mem_univ y) hφ.contDiffAt,
      innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp
  have hn : flat y (gradient flat φ y) (gradient flat φ y) =
      ∑ i, fderiv ℝ φ y (EuclideanSpace.single i 1) ^ 2 := by
    rw [innerSL_apply_apply, PiLp.inner_apply]
    simp [gradient_flat_apply, sq]
  have hc : ∀ u v w : Plane, _root_.Riemannian.curvature flat y u v w = 0 := fun u v w => by
    simp [_root_.Riemannian.curvature, FlatMetric.christoffel_eq_zero]
  have hT : ∀ i j : Fin 2, conformalTensor flat φ y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          fderiv ℝ φ y (EuclideanSpace.single i 1) * fderiv ℝ φ y (EuclideanSpace.single j 1) +
            1 / 2 * (∑ k, fderiv ℝ φ y (EuclideanSpace.single k 1) ^ 2) *
              if i = j then 1 else 0 := fun i j => by
    rw [conformalTensor, hn, flat_single y, FlatMetric.hessian_eq]
  have hr : ∀ i j : Fin 2, ricci (conformalMetric flat φ) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = if i = j then -laplacian flat φ y else 0 := fun i j => by
    simp only [ricci, curvature_conformalMetric isMetricOn_flat (mem_univ y) hφ.contDiffOn, hc,
      FlatMetric.laplacian_eq, Fin.sum_univ_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      hA, flat_single y, hT]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [scalarCurvature_eq_sum_inverseMetric]
  · rw [inverseMetric_eq]
    simp [hr, Matrix.one_apply]
    ring
  · intro u v
    simp only [conformalMetric_apply]
    rw [isMetricOn_flat.symm y u v]
  · intro u hu
    exact mul_pos (Real.exp_pos _) (isMetricOn_flat.pos y (mem_univ y) u hu)

/-- The function `log (1 + |x|²)` on the plane has the Laplacian `4 / (1 + |x|²)²`. -/
theorem laplacian_log (y : Plane) :
    laplacian flat (fun x => Real.log (1 + ‖x‖ ^ 2)) y = 4 / (1 + ‖y‖ ^ 2) ^ 2 := by
  have hpos : ∀ x : Plane, 1 + ‖x‖ ^ 2 ≠ 0 := fun x => by positivity
  have h0 : ∀ x : Plane, HasFDerivAt (fun x : Plane => 1 + ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
      fun x => by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h1 : fderiv ℝ (fun x : Plane => Real.log (1 + ‖x‖ ^ 2)) =
      fun x => (2 * (1 + ‖x‖ ^ 2)⁻¹) • (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ) x := by
    funext x
    rw [((h0 x).log (hpos x)).fderiv, smul_smul, mul_comm]
  have h2 := (((hasDerivAt_inv (hpos y)).comp_hasFDerivAt y (h0 y)).const_mul 2).smul
    (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).hasFDerivAt
  have h3 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have h4 : ∀ (x : Plane) (i : Fin 2),
      (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ) x (EuclideanSpace.single i 1) = x i := fun x i => by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp
  rw [FlatMetric.laplacian_eq, h1, show fderiv ℝ (fun x : Plane => (2 * (1 + ‖x‖ ^ 2)⁻¹) •
    (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ) x) y = _ from h2.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, h4, Fin.sum_univ_two,
    Function.comp_apply]
  have h5 : (1 : ℝ) + (y 0 ^ 2 + y 1 ^ 2) ≠ 0 := by positivity
  simp [h3]
  field_simp
  ring

/-- A constant factor comes out of the flat Laplacian. -/
theorem laplacian_const_mul (c : ℝ) (f : Plane → ℝ) (y : Plane) :
    laplacian flat (fun x => c * f x) y = c * laplacian flat f y := by
  have h : (fun x => c * f x) = c • f := rfl
  simp [FlatMetric.laplacian_eq, h, fderiv_const_smul_field, mul_add]

/-- The conformal factor of the cigar soliton. -/
theorem exp_cigar (y : Plane) :
    Real.exp (-(2 * (-(1 / 2) * Real.log (1 + ‖y‖ ^ 2)))) = 1 + ‖y‖ ^ 2 := by
  rw [show -(2 * (-(1 / 2) * Real.log (1 + ‖y‖ ^ 2))) = Real.log (1 + ‖y‖ ^ 2) by ring,
    Real.exp_log (by positivity)]

/-- The exponent of the cigar soliton is smooth. -/
theorem contDiff_cigar : ContDiff ℝ ∞ fun x : Plane => -(1 / 2) * Real.log (1 + ‖x‖ ^ 2) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun x => by positivity)

/-- The cigar soliton `(dx² + dy²) / (1 + x² + y²)` has the scalar curvature `4 / (1 + x² + y²)`. -/
theorem scalarCurvature_cigar (y : Plane) :
    scalarCurvature (conformalMetric flat fun x => -(1 / 2) * Real.log (1 + ‖x‖ ^ 2)) y =
      4 / (1 + ‖y‖ ^ 2) := by
  rw [scalarCurvature_eq (contDiff_cigar.of_le (by norm_cast)), exp_cigar,
    laplacian_const_mul, laplacian_log]
  field_simp

/-- On the cigar soliton the logarithm of the scalar curvature `R` has the Laplacian `-R`. -/
theorem laplacian_log_scalarCurvature_cigar (y : Plane) :
    laplacian (conformalMetric flat fun x => -(1 / 2) * Real.log (1 + ‖x‖ ^ 2))
      (fun z => Real.log (scalarCurvature (conformalMetric flat fun x =>
        -(1 / 2) * Real.log (1 + ‖x‖ ^ 2)) z)) y =
        -(4 / (1 + ‖y‖ ^ 2)) := by
  have h : (fun z => Real.log (scalarCurvature (conformalMetric flat fun x =>
      -(1 / 2) * Real.log (1 + ‖x‖ ^ 2)) z)) =
        fun x => Real.log 4 + (-1) * Real.log (1 + ‖x‖ ^ 2) := by
    funext x
    rw [scalarCurvature_cigar, Real.log_div (by norm_num) (by positivity)]
    ring
  have h' : laplacian flat (fun x => Real.log 4 + (-1) * Real.log (1 + ‖x‖ ^ 2)) y =
      laplacian flat (fun x => (-1) * Real.log (1 + ‖x‖ ^ 2)) y := by
    have h : fderiv ℝ (fun x : Plane => Real.log 4 + (-1) * Real.log (1 + ‖x‖ ^ 2)) =
        fderiv ℝ fun x => (-1) * Real.log (1 + ‖x‖ ^ 2) := funext fun x => fderiv_const_add _
    rw [FlatMetric.laplacian_eq, FlatMetric.laplacian_eq, h]
  rw [h, laplacian_eq (contDiff_cigar.differentiable (by simp) y), exp_cigar, h',
    laplacian_const_mul, laplacian_log]
  field_simp

end Published3.Riemannian.ConformalPlane
