/-
The curvature of a conformally changed metric in coordinates.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Conformal change of a metric

For a metric `g` in coordinates and a function `φ`, the metric `e^{2φ} g`, its Christoffel symbols
and its curvature. With `h = ∇²φ` and `H = h - dφ ⊗ dφ + ½ |dφ|² g`,

`R̃(u, v) w = R(u, v) w - H(v, w) u + H(u, w) v - g(v, w) H♯u + g(u, w) H♯v`.

* `Riemannian.ConformalChange.christoffel_metric`, `Riemannian.ConformalChange.curvature_metric`.
* `Riemannian.ConformalChange.apply_curvature_metric`: the quadratic form behind sectional curvature.
* `Riemannian.ConformalChange.sectionalCurvature_metric`: for a `g`-orthonormal pair `u`, `v`,
  `K̃ = e^{-2φ} (K - H(u, u) - H(v, v))`.
-/

open scoped ContDiff Topology
open Filter

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace ConformalChange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The metric `e^{2φ} g`. -/
noncomputable def metric (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  Real.exp (2 * φ z) • g z

/-- The gradient of `φ` with respect to `g`. -/
noncomputable def grad (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (z : E) : E :=
  (g z).inverse (fderiv ℝ φ z)

/-- The covariant derivative `∇_u` of the gradient of `φ`. -/
noncomputable def covGrad (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (y u : E) : E :=
  fderiv ℝ (grad g φ) y u + christoffel g y u (grad g φ y)

/-- The Hessian `∇²φ(u, v)`. -/
noncomputable def hessian (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (y u v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) y u v - fderiv ℝ φ y (christoffel g y u v)

/-- The tensor `H = ∇²φ - dφ ⊗ dφ + ½ |dφ|² g` of a conformal change. -/
noncomputable def tensor (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (y u v : E) : ℝ :=
  hessian g φ y u v - fderiv ℝ φ y u * fderiv ℝ φ y v
    + fderiv ℝ φ y (grad g φ y) / 2 * g y u v

/-- The endomorphism `H♯` of a conformal change. -/
noncomputable def raised (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (y u : E) : E :=
  covGrad g φ y u - fderiv ℝ φ y u • grad g φ y + (fderiv ℝ φ y (grad g φ y) / 2) • u

variable {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {φ : E → ℝ} {y : E}

/-- A conformal change of a metric is a metric. -/
theorem isMetricOn (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) :
    IsMetricOn (metric g φ) U where
  isOpen := hg.isOpen
  contDiffOn := ((contDiffOn_const.mul hφ).exp).smul hg.contDiffOn
  symm z u v := by simp [metric, hg.symm z u v]
  pos z hz u hu := by simpa [metric] using mul_pos (Real.exp_pos _) (hg.pos z hz u hu)

variable [FiniteDimensional ℝ E]

/-- The gradient represents the differential. -/
theorem apply_grad (hg : IsMetricOn g U) (hy : y ∈ U) (t : E) :
    g y (grad g φ y) t = fderiv ℝ φ y t := by
  rw [grad, (hg.isInvertible hy).self_apply_inverse]

/-- The gradient of a smooth function is differentiable. -/
theorem differentiableAt_grad (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hy : y ∈ U) :
    DifferentiableAt ℝ (grad g φ) y := by
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ φ) y :=
    (hφ.contDiffAt (hg.isOpen.mem_nhds hy)).fderiv_right (by simp)
  exact (((hg.isInvertible hy).contDiffAt_map_inverse.comp y (hg.contDiffAt hy)).clm_apply
    h2).differentiableAt (by simp)

/-- The covariant derivative of the gradient lowers to the Hessian. -/
theorem apply_covGrad (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hy : y ∈ U) (u t : E) :
    g y (covGrad g φ y u) t = hessian g φ y u t := by
  have hA := (differentiableAt_grad hg hφ hy).hasFDerivAt
  have hgd := ((hg.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    (((hφ.contDiffAt (hg.isOpen.mem_nhds hy)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)).hasFDerivAt
  have e1 := (hgd.clm_apply hA).clm_apply (hasFDerivAt_const t y)
  have e2 := (h2.clm_apply (hasFDerivAt_const t y))
  have := congrArg (fun L : E →L[ℝ] ℝ => L u) (e1.unique (e2.congr_of_eventuallyEq
    (eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => apply_grad hg hz t)))
  simp at this
  rw [fderiv_eq_christoffel hg.symm (hg.isInvertible hy), apply_grad hg hy] at this
  simp only [covGrad, hessian, map_add, add_apply]
  linarith

/-- The raised tensor of a conformal change lowers to the tensor. -/
theorem apply_raised (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hy : y ∈ U) (u t : E) :
    g y (raised g φ y u) t = tensor g φ y u t := by
  simp only [raised, tensor, map_add, map_sub, map_smul, add_apply, sub_apply,
    smul_apply, smul_eq_mul, apply_covGrad hg hφ hy, apply_grad hg hy]

omit [FiniteDimensional ℝ E] in
/-- The Hessian of a smooth function is symmetric. -/
theorem hessian_comm (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hy : y ∈ U) (u v : E) :
    hessian g φ y u v = hessian g φ y v u := by
  rw [hessian, hessian, christoffel_comm hg.symm y u v,
    (((hφ.contDiffAt (hg.isOpen.mem_nhds hy)).of_le (m := 2)
      (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq u v]

omit [FiniteDimensional ℝ E] in
/-- The tensor of a conformal change is symmetric. -/
theorem tensor_comm (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hy : y ∈ U) (u v : E) :
    tensor g φ y u v = tensor g φ y v u := by
  rw [tensor, tensor, hessian_comm hg hφ hy u v, hg.symm y u v]
  ring

/-- The Christoffel symbols of `e^{2φ} g`. -/
theorem christoffel_metric (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hy : y ∈ U)
    (u v : E) :
    christoffel (metric g φ) y u v =
      christoffel g y u v + fderiv ℝ φ y u • v + fderiv ℝ φ y v • u - g y u v • grad g φ y := by
  have hm := isMetricOn hg hφ
  have hd : ∀ w p q : E, fderiv ℝ (metric g φ) y w p q = Real.exp (2 * φ y) *
      (fderiv ℝ g y w p q + 2 * fderiv ℝ φ y w * g y p q) := fun w p q => by
    have hφd := ((hφ.contDiffAt (hg.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hgd := ((hg.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
    have h : HasFDerivAt (metric g φ) _ y := ((hφd.const_mul 2).exp).smul hgd
    rw [h.fderiv]
    simp
    ring
  have key : christoffelLower (metric g φ) y u v = metric g φ y
      (christoffel g y u v + fderiv ℝ φ y u • v + fderiv ℝ φ y v • u - g y u v • grad g φ y) := by
    refine ContinuousLinearMap.ext fun t => ?_
    rw [christoffelLower_eq, hd, hd, hd]
    simp only [metric, smul_apply, map_add, map_sub, map_smul, add_apply,
      sub_apply, smul_eq_mul, apply_grad hg hy]
    rw [show g y (christoffel g y u v) t = christoffelLower g y u v t by
      rw [christoffel, (hg.isInvertible hy).self_apply_inverse], christoffelLower_eq]
    ring
  rw [christoffel, key, (hm.isInvertible hy).inverse_apply_self]

/-- The derivative of a Christoffel vector of `e^{2φ} g`. -/
theorem fderiv_christoffel_metric (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hy : y ∈ U)
    (u v w : E) :
    fderiv ℝ (fun z => christoffel (metric g φ) z v w) y u =
      fderiv ℝ (fun z => christoffel g z v w) y u + fderiv ℝ (fderiv ℝ φ) y u v • w
        + fderiv ℝ (fderiv ℝ φ) y u w • v
        - ((g y (christoffel g y u v) w + g y v (christoffel g y u w)) • grad g φ y
          + g y v w • fderiv ℝ (grad g φ) y u) := by
  have hC : HasFDerivAt (fun z => christoffel g z v w)
      (fderiv ℝ (fun z => christoffel g z v w) y) y := by
    refine DifferentiableAt.hasFDerivAt ?_
    simpa using ((hg.differentiableAt_christoffelCLM hy).clm_apply
      (differentiableAt_const v)).clm_apply (differentiableAt_const w)
  have hA := (differentiableAt_grad hg hφ hy).hasFDerivAt
  have hgd := ((hg.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    (((hφ.contDiffAt (hg.isOpen.mem_nhds hy)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)).hasFDerivAt
  have ha := fun p : E => h2.clm_apply (hasFDerivAt_const p y)
  have hgvw := (hgd.clm_apply (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y)
  have tot := ((hC.add ((ha v).smul_const w)).add ((ha w).smul_const v)).sub (hgvw.smul hA)
  have := congrArg (fun L : E →L[ℝ] E => L u) (tot.congr_of_eventuallyEq
    (eventually_of_mem (hg.isOpen.mem_nhds hy)
      fun z hz => christoffel_metric hg hφ hz v w)).fderiv
  rw [this, ← fderiv_eq_christoffel hg.symm (hg.isInvertible hy)]
  simp
  abel

/-- **The curvature of `e^{2φ} g`.** -/
theorem curvature_metric (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hy : y ∈ U)
    (u v w : E) :
    curvature (metric g φ) y u v w =
      curvature g y u v w - tensor g φ y v w • u + tensor g φ y u w • v
        - g y v w • raised g φ y u + g y u w • raised g φ y v := by
  have hs := (((hφ.contDiffAt (hg.isOpen.mem_nhds hy)).of_le (m := 2)
    (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq u v
  simp only [curvature, fderiv_christoffel_metric hg hφ hy, christoffel_metric hg hφ hy,
    ← christoffelCLM_apply g y, map_add, map_sub, map_smul, smul_eq_mul]
  simp only [tensor, raised, covGrad, hessian, ← christoffelCLM_apply g y, hs,
    hg.symm y v u, hg.symm y _ (grad g φ y), apply_grad hg hy,
    show christoffelCLM g y v u = christoffelCLM g y u v from christoffel_comm hg.symm y v u]
  module

/-- The quadratic form of the curvature of `e^{2φ} g` on a pair of vectors. -/
theorem apply_curvature_metric (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hy : y ∈ U)
    (u v : E) :
    metric g φ y (curvature (metric g φ) y u v v) u =
      Real.exp (2 * φ y) * (g y (curvature g y u v v) u - tensor g φ y v v * g y u u
        + 2 * tensor g φ y u v * g y u v - g y v v * tensor g φ y u u) := by
  simp only [metric, curvature_metric hg hφ hy, smul_apply, map_add, map_sub, map_smul, add_apply,
    sub_apply, smul_eq_mul, apply_raised hg hφ hy, hg.symm y v u, tensor_comm hg hφ hy v u]
  ring

/-- **The sectional curvature of `e^{2φ} g`** on the plane of a `g`-orthonormal pair. -/
theorem sectionalCurvature_metric (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) (hy : y ∈ U)
    {u v : E} (hu : g y u u = 1) (hv : g y v v = 1) (huv : g y u v = 0) :
    sectionalCurvature (metric g φ) y u v =
      (sectionalCurvature g y u v - tensor g φ y u u - tensor g φ y v v) /
        Real.exp (2 * φ y) := by
  have h1 := (isMetricOn hg hφ).apply_curvature_swap hy u v u v
  have h2 := hg.apply_curvature_swap hy u v u v
  rw [sectionalCurvature, sectionalCurvature, h1, h2, apply_curvature_metric hg hφ hy]
  simp only [metric, smul_apply, smul_eq_mul, hu, hv, huv]
  field_simp
  ring

end ConformalChange

end Riemannian
