/-
The Levi-Civita connection and the curvature of a conformally changed metric.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Published3.Riemannian.ConformalChange

/-!
# Connection and curvature after a conformal change

Let `g` be a Riemannian metric in coordinates on the open set `U` and `φ` a function that is twice
continuously differentiable on `U`.

* `Published3.Riemannian.metric_hessianEndomorphism`: `g (∇_u grad φ, v) = ∇²φ (u, v)`.
* `Published3.Riemannian.christoffel_conformalMetric`: the Christoffel symbols of `e^{2φ} g` are
  `Γ (u, v) + dφ (u) v + dφ (v) u − g (u, v) grad φ`.
* `Published3.Riemannian.curvature_conformalMetric`: the curvature tensor of `e^{2φ} g`.
* `Published3.Riemannian.metric_conformalEndomorphism`: the endomorphism and the symmetric tensor of
  a conformal change correspond to each other.
-/

open Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Published3.Riemannian

open _root_.Riemannian (IsMetricOn christoffel christoffelCLM christoffelCLM_apply curvature
  christoffel_comm fderiv_eq_christoffel christoffel_eq_of_compatible)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E} {φ : E → ℝ}

/-- The gradient represents the differential. -/
theorem metric_gradient_apply (hg : IsMetricOn g U) (hy : y ∈ U) (w : E) :
    g y (gradient g φ y) w = fderiv ℝ φ y w := by
  rw [gradient_eq_inverse, (hg.isInvertible hy).self_apply_inverse]

/-- The gradient of a twice continuously differentiable function is differentiable. -/
theorem differentiableAt_gradient (hg : IsMetricOn g U) (hy : y ∈ U) (hφ : ContDiffAt ℝ 2 φ y) :
    DifferentiableAt ℝ (gradient g φ) y := by
  rw [funext (gradient_eq_inverse g φ)]
  exact DifferentiableAt.clm_apply
    (((hg.isInvertible hy).contDiffAt_map_inverse.comp y (hg.contDiffAt hy)).differentiableAt
      (by simp))
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))

/-- Lowering the index of the Hessian as an endomorphism gives the Hessian as a bilinear form. -/
theorem metric_hessianEndomorphism (hg : IsMetricOn g U) (hy : y ∈ U) (hφ : ContDiffAt ℝ 2 φ y)
    (u v : E) : g y (hessianEndomorphism g φ y u) v = hessian g φ y u v := by
  have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
    ((hg.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hG := (differentiableAt_gradient hg hy hφ).hasFDerivAt
  have hφ2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h1 := (hgd.clm_apply hG).clm_apply (hasFDerivAt_const v y)
  have h2 := hφ2.clm_apply (hasFDerivAt_const v y)
  have h3 := congrArg (fun L : E →L[ℝ] ℝ => L u) (h2.unique (h1.congr_of_eventuallyEq
    (eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => (metric_gradient_apply hg hz v).symm)))
  have h4 := fderiv_eq_christoffel hg.symm (hg.isInvertible hy) u (gradient g φ y) v
  have h5 := metric_gradient_apply (φ := φ) hg hy (christoffel g y u v)
  simp at h3
  rw [hessianEndomorphism, hessian, map_add, add_apply, h3, ← h5]
  linarith

omit [FiniteDimensional ℝ E] in
/-- The values of a conformally changed metric. -/
@[simp]
theorem conformalMetric_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (y u v : E) :
    conformalMetric g φ y u v = Real.exp (2 * φ y) * g y u v :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- A conformal change of a Riemannian metric by a smooth function is a Riemannian metric. -/
theorem isMetricOn_conformalMetric (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) :
    IsMetricOn (conformalMetric g φ) U where
  isOpen := hg.isOpen
  contDiffOn := (contDiffOn_const.mul hφ).exp.smul hg.contDiffOn
  symm z u v := by simp [hg.symm z u v]
  pos z hz u hu := mul_pos (Real.exp_pos _) (hg.pos z hz u hu)

/-- **The connection after a conformal change**: the Christoffel symbols of `e^{2φ} g` are
`Γ (u, v) + dφ (u) v + dφ (v) u − g (u, v) grad φ`. -/
theorem christoffel_conformalMetric (hg : IsMetricOn g U) (hy : y ∈ U)
    (hφ : DifferentiableAt ℝ φ y) (u v : E) :
    christoffel (conformalMetric g φ) y u v = christoffel g y u v + fderiv ℝ φ y u • v
      + fderiv ℝ φ y v • u - g y u v • gradient g φ y := by
  have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
    ((hg.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hd : fderiv ℝ (conformalMetric g φ) y = _ :=
    ((hφ.hasFDerivAt.const_mul 2).exp.smul hgd).fderiv
  have hinv : (conformalMetric g φ y).IsInvertible :=
    _root_.Riemannian.isInvertible_of_pos _ fun u hu =>
      mul_pos (Real.exp_pos _) (hg.pos y hy u hu)
  refine christoffel_eq_of_compatible (fun z u v => by simp [hg.symm z u v]) hinv
    (Γ := fun u v => christoffel g y u v + fderiv ℝ φ y u • v
      + fderiv ℝ φ y v • u - g y u v • gradient g φ y)
    (fun u v => ?_) (fun w u v => ?_) u v
  · simp only [christoffel_comm hg.symm y u v, hg.symm y u v]
    module
  · have hG := metric_gradient_apply (φ := φ) hg hy
    rw [hd]
    simp [hG, fderiv_eq_christoffel hg.symm (hg.isInvertible hy) w u v,
      hg.symm y u (gradient g φ y)]
    rw [hg.symm y w v, hg.symm y w u]
    ring

/-- **The curvature after a conformal change**: with the tensor `T = ∇²φ − dφ ⊗ dφ + ½ |dφ|² g` and
its endomorphism `A`, the curvature tensor of `e^{2φ} g` is
`R (u, v) w − T (v, w) u + T (u, w) v − g (v, w) A u + g (u, w) A v`. -/
theorem curvature_conformalMetric (hg : IsMetricOn g U) (hy : y ∈ U) (hφ : ContDiffOn ℝ 2 φ U)
    (u v w : E) :
    curvature (conformalMetric g φ) y u v w = curvature g y u v w
      - conformalTensor g φ y v w • u + conformalTensor g φ y u w • v
      - g y v w • conformalEndomorphism g φ y u + g y u w • conformalEndomorphism g φ y v := by
  have hU := hg.isOpen.mem_nhds hy
  have hφy : ContDiffAt ℝ 2 φ y := hφ.contDiffAt hU
  have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
    ((hg.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hCd := (hg.differentiableAt_christoffelCLM hy).hasFDerivAt
  have hGd := (differentiableAt_gradient hg hy hφy).hasFDerivAt
  have hφ2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hΓ : ∀ z ∈ U, ∀ a b, christoffel (conformalMetric g φ) z a b = christoffelCLM g z a b
      + fderiv ℝ φ z a • b + fderiv ℝ φ z b • a - g z a b • gradient g φ z := fun z hz a b =>
    christoffel_conformalMetric hg hz
      ((hφ.contDiffAt (hg.isOpen.mem_nhds hz)).differentiableAt (by simp)) a b
  have hd : ∀ a b c, fderiv ℝ (fun z => christoffel (conformalMetric g φ) z a b) y c =
      fderiv ℝ (christoffelCLM g) y c a b + fderiv ℝ (fderiv ℝ φ) y c a • b
        + fderiv ℝ (fderiv ℝ φ) y c b • a - (fderiv ℝ g y c a b • gradient g φ y
          + g y a b • fderiv ℝ (gradient g φ) y c) := fun a b c => by
    have e := ((((hCd.clm_apply (hasFDerivAt_const a y)).clm_apply (hasFDerivAt_const b y)).add
      ((hφ2.clm_apply (hasFDerivAt_const a y)).smul_const b)).add
      ((hφ2.clm_apply (hasFDerivAt_const b y)).smul_const a)).sub
      (((hgd.clm_apply (hasFDerivAt_const a y)).clm_apply (hasFDerivAt_const b y)).smul hGd)
    rw [(e.congr_of_eventuallyEq (eventually_of_mem hU fun z hz => hΓ z hz a b)).fderiv]
    simp
    module
  have hG := metric_gradient_apply (φ := φ) hg hy
  have hG' : ∀ a, g y a (gradient g φ y) = fderiv ℝ φ y a := fun a => by rw [hg.symm, hG]
  have hC : christoffelCLM g y v u = christoffelCLM g y u v := by
    simp [christoffel_comm hg.symm y u v]
  have hD : fderiv ℝ (fderiv ℝ φ) y v u = fderiv ℝ (fderiv ℝ φ) y u v :=
    (hφy.isSymmSndFDerivAt (by simp)).eq v u
  have hg1 := fderiv_eq_christoffel hg.symm (hg.isInvertible hy)
  rw [curvature, hd, hd, hΓ y hy v w, hΓ y hy u w, hΓ y hy, hΓ y hy, hg.curvature_eq hy, hg1 u v w,
    hg1 v u w, conformalTensor, conformalTensor, conformalEndomorphism, conformalEndomorphism,
    hessian, hessian, hessianEndomorphism, hessianEndomorphism]
  simp only [← christoffelCLM_apply, map_add, map_sub, map_smul, hG, hG', hC, hD, smul_eq_mul,
    hg.symm y v u]
  module

/-- Lowering the index of the endomorphism of a conformal change gives its symmetric tensor. -/
theorem metric_conformalEndomorphism (hg : IsMetricOn g U) (hy : y ∈ U) (hφ : ContDiffAt ℝ 2 φ y)
    (u v : E) : g y (conformalEndomorphism g φ y u) v = conformalTensor g φ y u v := by
  simp [conformalEndomorphism, conformalTensor, metric_hessianEndomorphism hg hy hφ,
    metric_gradient_apply hg hy]

end Published3.Riemannian
