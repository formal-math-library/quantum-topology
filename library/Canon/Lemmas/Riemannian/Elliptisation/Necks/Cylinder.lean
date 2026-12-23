/-
The round cylinder as a metric on punctured space, and its Ricci tensor.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Lemmas.Riemannian.Surgery.Necks.Basic
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapMetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The round cylinder on punctured space

The metric `2 |x|⁻² |dx|²` on `ℝ³ ∖ 0`: the product of the round sphere of radius `√2` with the
line, with axial coordinate `√2 log |x|`. Its Ricci tensor is half the part of the metric along
the spheres: `Ric (v, w) = (⟪v, w⟫ - ⟪x, v⟫ ⟪x, w⟫ / |x|²) / |x|²`.

* `Riemannian.Neck.isMetricOn_cylinder`: `Riemannian.Surgery.cylinder` is a metric off the origin.
* `Riemannian.Neck.ricci_cylinder`.
* `Riemannian.Neck.cylinder_smul`: invariance under dilations.
-/

open Set
open scoped ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

namespace Riemannian.Neck

open Surgery (cylinder)

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The logarithm `½ log (2 / |x|²)` of the conformal factor of the cylinder. -/
noncomputable def logScale (x : E) : ℝ := (Real.log 2 - Real.log (‖x‖ ^ 2)) / 2

/-- The logarithm of the factor is smooth off the origin. -/
theorem contDiffOn_logScale : ContDiffOn ℝ ∞ (logScale (E := E)) {0}ᶜ :=
  ((contDiffOn_const.sub ((contDiff_norm_sq ℝ).contDiffOn.log fun _ hx =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 hx))).div_const 2)

/-- The Euclidean metric of punctured space is a metric. -/
theorem isMetricOn_flat_compl : IsMetricOn (StandardCap.flat : E → E →L[ℝ] E →L[ℝ] ℝ) {0}ᶜ :=
  { StandardCap.isMetricOn_flat with
    isOpen := isOpen_compl_singleton
    contDiffOn := contDiffOn_const
    pos := fun z _ => StandardCap.isMetricOn_flat.pos z (mem_univ z) }

/-- The cylinder is the Euclidean metric scaled by `exp (2 logScale)`. -/
theorem cylinder_eq_metric {x : E} (hx : x ≠ 0) :
    cylinder x = ConformalChange.metric StandardCap.flat logScale x := by
  have h : 0 < ‖x‖ ^ 2 := by positivity
  have : Real.exp (2 * logScale x) = 2 / ‖x‖ ^ 2 := by
    rw [logScale, mul_div_cancel₀ _ two_ne_zero, Real.exp_sub, Real.exp_log two_pos,
      Real.exp_log h]
  ext u v
  simp [Surgery.cylinder_apply, ConformalChange.metric, this, StandardCap.flat_apply]

/-- The cylinder is a metric on punctured space. -/
theorem isMetricOn_cylinder : IsMetricOn (cylinder (E := E)) {0}ᶜ where
  isOpen := isOpen_compl_singleton
  contDiffOn :=
    (ConformalChange.isMetricOn isMetricOn_flat_compl contDiffOn_logScale).contDiffOn.congr
      fun _ hx => cylinder_eq_metric hx
  symm := fun x u v => by rw [Surgery.cylinder_apply, Surgery.cylinder_apply, real_inner_comm]
  pos := fun x hx u hu => by
    have : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [Surgery.cylinder_apply, real_inner_self_eq_norm_sq]
    positivity

/-- The cylinder is invariant under dilations. -/
theorem cylinder_smul {x : E} (hx : x ≠ 0) {r : ℝ} (hr : r ≠ 0) (u v : E) :
    cylinder (r • x) (r • u) (r • v) = cylinder x u v := by
  rw [Surgery.cylinder_apply, Surgery.cylinder_apply, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- The differential of `logScale`. -/
theorem hasFDerivAt_logScale {x : E} (hx : x ≠ 0) :
    HasFDerivAt logScale (-(‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x := by
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.log
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))).const_sub (Real.log 2)).mul_const (2⁻¹ : ℝ)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_fderiv ?_
  · simp [logScale, div_eq_mul_inv]
  ext v
  simp
  ring

/-- The value of the differential of `logScale`. -/
theorem fderiv_logScale {x : E} (hx : x ≠ 0) (u : E) :
    fderiv ℝ logScale x u = -(‖x‖ ^ 2)⁻¹ * ⟪x, u⟫ := by
  simp [(hasFDerivAt_logScale hx).fderiv, innerSL_apply_apply]

/-- The second differential of `logScale`. -/
theorem fderiv_fderiv_logScale {x : E} (hx : x ≠ 0) (u v : E) :
    fderiv ℝ (fderiv ℝ logScale) x u v =
      2 * (‖x‖ ^ 2)⁻¹ ^ 2 * ⟪x, u⟫ * ⟪x, v⟫ - (‖x‖ ^ 2)⁻¹ * ⟪u, v⟫ := by
  have hr : HasFDerivAt (fun z : E => -(‖z‖ ^ 2)⁻¹)
      (((‖x‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ x)) x := by
    refine ((hasDerivAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))).comp_hasFDerivAt
      (f := fun z : E => ‖z‖ ^ 2) x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).neg.congr_fderiv ?_
    ext w
    simp
  have h : HasFDerivAt (fun z : E => -(‖z‖ ^ 2)⁻¹ • (innerSL ℝ z : E →L[ℝ] ℝ)) _ x :=
    hr.smul (innerSL ℝ).hasFDerivAt
  rw [(Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hx)
    fun z hz => (hasFDerivAt_logScale hz).fderiv).fderiv_eq, h.fderiv]
  simp
  rw [show (innerSL ℝ u) v = ⟪u, v⟫ from rfl]
  ring

variable [FiniteDimensional ℝ E]

/-- The gradient of `logScale`. -/
theorem grad_logScale {x : E} (hx : x ≠ 0) :
    ConformalChange.grad StandardCap.flat logScale x = -(‖x‖ ^ 2)⁻¹ • x := by
  refine (isMetricOn_flat_compl.isInvertible hx).inverse_apply_eq.2 ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [fderiv_logScale hx, StandardCap.flat_apply]

/-- The tensor of the conformal change that gives the cylinder. -/
theorem tensor_logScale {x : E} (hx : x ≠ 0) (u v : E) :
    ConformalChange.tensor StandardCap.flat logScale x u v =
      (‖x‖ ^ 2)⁻¹ ^ 2 * (⟪x, u⟫ * ⟪x, v⟫) - (‖x‖ ^ 2)⁻¹ / 2 * ⟪u, v⟫ := by
  have h0 : christoffel (StandardCap.flat : E → E →L[ℝ] E →L[ℝ] ℝ) x u v = 0 :=
    StandardCap.christoffel_flat x u v
  simp only [ConformalChange.tensor, ConformalChange.hessian, grad_logScale hx, h0,
    fderiv_fderiv_logScale hx, fderiv_logScale hx, real_inner_smul_right,
    real_inner_self_eq_norm_sq, StandardCap.flat_apply, inner_zero_right]
  field_simp
  ring

end General

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Metrics that agree near a point have the same Ricci tensor there. -/
theorem ricci_congr {G H : E → E →L[ℝ] E →L[ℝ] ℝ} {U V : Set E} (hG : IsMetricOn G U)
    (hH : IsMetricOn H V) {x : E} (hx : x ∈ U) (hx' : x ∈ V) (h : G =ᶠ[𝓝 x] H) (u v : E) :
    ricci G x u v = ricci H x u v := by
  have hp : PullsBackNear G H (fun z : E => z) x := h.mono fun z hz p q => by
    simp [hz]
  simpa using (ricci_pullback hG hH hx hx' contDiffAt_id hp u v).symm

/-- **The Ricci tensor of the round cylinder.** -/
theorem ricci_cylinder {x : E} (hx : x ≠ 0) (v w : E) :
    ricci cylinder x v w = (⟪v, w⟫ - ⟪x, v⟫ * ⟪x, w⟫ / ‖x‖ ^ 2) / ‖x‖ ^ 2 := by
  set C := ConformalChange.metric (StandardCap.flat : E → E →L[ℝ] E →L[ℝ] ℝ) logScale with hCdef
  rw [ricci_congr isMetricOn_cylinder
    (ConformalChange.isMetricOn isMetricOn_flat_compl contDiffOn_logScale) hx hx
    (Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hx) fun z hz =>
      cylinder_eq_metric hz)]
  have hc : ∀ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ),
      curvature C x (EuclideanSpace.single i 1) v w⟫ =
        -ConformalChange.tensor StandardCap.flat logScale x v w
          + ConformalChange.tensor StandardCap.flat logScale x (EuclideanSpace.single i 1) w * v i
          - ⟪v, w⟫ * ConformalChange.tensor StandardCap.flat logScale x
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
          + w i * ConformalChange.tensor StandardCap.flat logScale x v
              (EuclideanSpace.single i 1) := by
    intro i
    have hra : ∀ a b : E, ⟪a, ConformalChange.raised StandardCap.flat logScale x b⟫ =
        ConformalChange.tensor StandardCap.flat logScale x b a := fun a b => by
      rw [← ConformalChange.apply_raised isMetricOn_flat_compl contDiffOn_logScale hx b a,
        StandardCap.flat_apply, real_inner_comm]
    rw [hCdef, ConformalChange.curvature_metric isMetricOn_flat_compl contDiffOn_logScale hx,
      show curvature (StandardCap.flat : E → E →L[ℝ] E →L[ℝ] ℝ) x _ v w = 0 from
        by simp [curvature, StandardCap.christoffel_flat]]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, hra, inner_zero_right,
      StandardCap.flat_apply]
    simp [EuclideanSpace.inner_single_left]
  have hl : ricci C x v w = ∑ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ),
      curvature C x (EuclideanSpace.single i 1) v w⟫ := by
    simp [ricci, EuclideanSpace.inner_single_left]
  rw [hl, Finset.sum_congr rfl fun i _ => hc i]
  have hS : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hi : ∀ a b : E, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have hne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  simp only [tensor_logScale hx, Fin.sum_univ_three]
  rw [hS] at hne ⊢
  simp only [hi]
  simp
  field_simp
  ring

end Riemannian.Neck
