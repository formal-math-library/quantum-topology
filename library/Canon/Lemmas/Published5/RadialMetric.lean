/-
The curvature of the metrics `f(|y|²) |dy|²`.
-/
import Canon.Lemmas.Riemannian.ConstantCurvature
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Rotationally symmetric metrics in conformal coordinates

On an inner product space consider the metric `f(|y|²) |dy|²`. Let `φ = f' / f`, and `q = |y|²`.

* `Published5.christoffel_radialMetric`, `curvature_radialMetric`: Christoffel symbols and
  curvature.
* `Published5.sectionalCurvature_radialMetric_nonneg`: if the function `p = -q φ` has values
  in `[0, 2]` and is nondecreasing, then the sectional curvatures are at least zero.
* `Published5.scal_radialMetric`: in dimension three the scalar curvature is
  `-2 (6 φ + q φ² + 4 q φ') / f`; it is `2 / c` for the cylinder `f = c / q`.
-/

open scoped RealInnerProductSpace Topology ContDiff
open Filter

namespace Published5

open Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The metric `f(|y|²) |dy|²`. -/
noncomputable def radialMetric (f : ℝ → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ := f (‖y‖ ^ 2) • innerSL ℝ

/-- The value of the metric on two vectors. -/
theorem radialMetric_apply (f : ℝ → ℝ) (y u v : E) :
    radialMetric f y u v = f (‖y‖ ^ 2) * ⟪u, v⟫ := rfl

/-- The derivative of the squared norm. -/
theorem hasFDerivAt_norm_sq' (y : E) :
    HasFDerivAt (fun z : E => ‖z‖ ^ 2) (2 • (innerSL ℝ y : E →L[ℝ] ℝ)) y :=
  (hasStrictFDerivAt_norm_sq y).hasFDerivAt

/-- The derivative of a function times a constant vector. -/
theorem hasFDerivAt_smul_const {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {c : E → ℝ}
    {c' : E →L[ℝ] ℝ} {y : E} (hc : HasFDerivAt c c' y) (B : G) :
    HasFDerivAt (fun z => c z • B) (c'.smulRight B) y :=
  hc.smul_const B

variable {f φ : ℝ → ℝ} {φ' : ℝ} {y : E}

/-- The derivative of the metric. -/
theorem fderiv_radialMetric_apply (hf : HasDerivAt f (φ (‖y‖ ^ 2) * f (‖y‖ ^ 2)) (‖y‖ ^ 2))
    (w u v : E) : fderiv ℝ (radialMetric f) y w u v =
      2 * φ (‖y‖ ^ 2) * f (‖y‖ ^ 2) * ⟪y, w⟫ * ⟪u, v⟫ := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have h : HasFDerivAt (radialMetric f) _ y :=
    hasFDerivAt_smul_const (hf.comp_hasFDerivAt y (hasFDerivAt_norm_sq' y)) B
  rw [h.fderiv]
  change φ (‖y‖ ^ 2) * f (‖y‖ ^ 2) * (2 • ⟪y, w⟫) * ⟪u, v⟫ = _
  rw [two_nsmul]
  ring

/-- The Christoffel symbols of the metric. -/
theorem christoffel_radialMetric [FiniteDimensional ℝ E] (h0 : 0 < f (‖y‖ ^ 2))
    (hf : HasDerivAt f (φ (‖y‖ ^ 2) * f (‖y‖ ^ 2)) (‖y‖ ^ 2)) (u v : E) :
    christoffel (radialMetric f) y u v =
      φ (‖y‖ ^ 2) • (⟪y, u⟫ • v + ⟪y, v⟫ • u - ⟪u, v⟫ • y) := by
  refine christoffel_eq_of_compatible
    (fun z u v => congrArg (f (‖z‖ ^ 2) * ·) (real_inner_comm v u))
    (isInvertible_of_pos _ fun u hu => mul_pos h0 (real_inner_self_pos.2 hu))
    (Γ := fun u v => φ (‖y‖ ^ 2) • (⟪y, u⟫ • v + ⟪y, v⟫ • u - ⟪u, v⟫ • y))
    (fun u v => by rw [add_comm, real_inner_comm u v]) (fun w u v => ?_) u v
  rw [fderiv_radialMetric_apply hf, radialMetric_apply, radialMetric_apply]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, RCLike.conj_to_real]
  rw [real_inner_comm w u, real_inner_comm y u]
  ring

/-- The derivative of the Christoffel symbols of the metric. -/
theorem fderiv_radialChristoffel (hφ : HasDerivAt φ φ' (‖y‖ ^ 2)) (a b c : E) :
    fderiv ℝ (fun z : E => φ (‖z‖ ^ 2) • (⟪z, a⟫ • b + ⟪z, b⟫ • a - ⟪a, b⟫ • z)) y c =
      (2 * φ' * ⟪y, c⟫) • (⟪y, a⟫ • b + ⟪y, b⟫ • a - ⟪a, b⟫ • y) +
        φ (‖y‖ ^ 2) • (⟪c, a⟫ • b + ⟪c, b⟫ • a - ⟪a, b⟫ • c) := by
  have hp : ∀ a : E, HasFDerivAt (fun z : E => ⟪z, a⟫) (innerSL ℝ a : E →L[ℝ] ℝ) y := fun a => by
    have := (innerSL ℝ a : E →L[ℝ] ℝ).hasFDerivAt (x := y)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    exact real_inner_comm _ _
  have h : HasFDerivAt (fun z : E => φ (‖z‖ ^ 2) • (⟪z, a⟫ • b + ⟪z, b⟫ • a - ⟪a, b⟫ • z)) _ y :=
    (hφ.comp_hasFDerivAt y (hasFDerivAt_norm_sq' y)).smul
      ((((hp a).smul_const b).add ((hp b).smul_const a)).sub ((hasFDerivAt_id y).const_smul ⟪a, b⟫))
  rw [h.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, FunLike.coe_sub,
    Pi.sub_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  rw [real_inner_comm a c, real_inner_comm b c, two_nsmul]
  module

/-- The curvature tensor of the metric. -/
theorem curvature_radialMetric [FiniteDimensional ℝ E]
    (hf : ∀ᶠ q in 𝓝 (‖y‖ ^ 2), 0 < f q ∧ HasDerivAt f (φ q * f q) q)
    (hφ : HasDerivAt φ φ' (‖y‖ ^ 2)) (u v w : E) :
    curvature (radialMetric f) y u v w =
      (2 * φ (‖y‖ ^ 2) + ‖y‖ ^ 2 * φ (‖y‖ ^ 2) ^ 2) • (⟪u, w⟫ • v - ⟪v, w⟫ • u) +
        (2 * φ' - φ (‖y‖ ^ 2) ^ 2) • (⟪y, w⟫ • (⟪y, u⟫ • v - ⟪y, v⟫ • u) -
          (⟪y, u⟫ * ⟪v, w⟫ - ⟪y, v⟫ * ⟪u, w⟫) • y) := by
  have hev : ∀ a b : E, (fun z => christoffel (radialMetric f) z a b) =ᶠ[𝓝 y]
      fun z => φ (‖z‖ ^ 2) • (⟪z, a⟫ • b + ⟪z, b⟫ • a - ⟪a, b⟫ • z) := fun a b => by
    have hc : ContinuousAt (fun z : E => ‖z‖ ^ 2) y := (continuous_norm.pow 2).continuousAt
    filter_upwards [hc.eventually hf] with z hz
    exact christoffel_radialMetric hz.1 hz.2 a b
  unfold curvature
  rw [(hev v w).fderiv_eq, (hev u w).fderiv_eq, fderiv_radialChristoffel hφ,
    fderiv_radialChristoffel hφ]
  simp only [christoffel_radialMetric hf.self_of_nhds.1 hf.self_of_nhds.2]
  simp only [inner_smul_right, inner_add_right, inner_sub_right]
  rw [real_inner_self_eq_norm_sq, real_inner_comm u v, real_inner_comm y v, real_inner_comm y u]
  module

/-- The squared norm of the part of `y` in the plane of `u` and `v` is at most `|y|²`. -/
theorem gram_three_nonneg (y u v : E) :
    ⟪y, u⟫ ^ 2 * ⟪v, v⟫ - 2 * ⟪y, u⟫ * ⟪y, v⟫ * ⟪u, v⟫ + ⟪y, v⟫ ^ 2 * ⟪u, u⟫ ≤
      ‖y‖ ^ 2 * (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) := by
  have h := (Matrix.posSemidef_gram ℝ ![y, u, v]).det_nonneg
  rw [Matrix.det_fin_three] at h
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  rw [real_inner_comm y u, real_inner_comm y v, real_inner_comm u v,
    real_inner_self_eq_norm_sq y] at h
  linarith

/-- A criterion for nonnegative sectional curvature. -/
theorem sectionalCurvature_radialMetric_nonneg [FiniteDimensional ℝ E]
    (hf : ∀ᶠ q in 𝓝 (‖y‖ ^ 2), 0 < f q ∧ HasDerivAt f (φ q * f q) q)
    (hφ : HasDerivAt φ φ' (‖y‖ ^ 2))
    (h1 : 2 * φ (‖y‖ ^ 2) + ‖y‖ ^ 2 * φ (‖y‖ ^ 2) ^ 2 ≤ 0)
    (h2 : φ (‖y‖ ^ 2) + ‖y‖ ^ 2 * φ' ≤ 0) (u v : E) :
    0 ≤ sectionalCurvature (radialMetric f) y u v := by
  have h0 := hf.self_of_nhds.1
  have hG : 0 ≤ ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
    have := real_inner_mul_inner_self_le u v
    rw [← pow_two] at this
    linarith
  have hW := gram_three_nonneg y u v
  have hW0 : 0 ≤ ⟪y, u⟫ ^ 2 * ⟪v, v⟫ - 2 * ⟪y, u⟫ * ⟪y, v⟫ * ⟪u, v⟫ + ⟪y, v⟫ ^ 2 * ⟪u, u⟫ := by
    have := real_inner_self_nonneg (x := ⟪y, u⟫ • v - ⟪y, v⟫ • u)
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real] at this
    rw [real_inner_comm u v] at this
    linarith
  unfold sectionalCurvature
  rw [curvature_radialMetric hf hφ]
  simp only [radialMetric_apply]
  simp only [inner_smul_left, inner_add_left, inner_sub_left, RCLike.conj_to_real]
  rw [real_inner_comm u v]
  set G := ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 with hGdef
  set W := ⟪y, u⟫ ^ 2 * ⟪v, v⟫ - 2 * ⟪y, u⟫ * ⟪y, v⟫ * ⟪u, v⟫ + ⟪y, v⟫ ^ 2 * ⟪u, u⟫ with hWdef
  set A := 2 * φ (‖y‖ ^ 2) + ‖y‖ ^ 2 * φ (‖y‖ ^ 2) ^ 2
  set B := 2 * φ' - φ (‖y‖ ^ 2) ^ 2 with hB
  have key : 0 ≤ -(A * G + B * W) := by
    rcases le_total B 0 with hB0 | hB0
    · nlinarith
    · have : A + ‖y‖ ^ 2 * B ≤ 0 := by
        rw [hB]
        simp only [A]
        linarith
      nlinarith
  refine div_nonneg ?_ ?_
  · have e := mul_nonneg h0.le key
    refine e.trans_eq ?_
    simp only [hGdef, hWdef]
    ring
  · have e := mul_nonneg (mul_nonneg h0.le h0.le) hG
    refine e.trans_eq ?_
    ring

/-- The scalar curvature of the metric in dimension three. -/
theorem scal_radialMetric {y : EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ᶠ q in 𝓝 (‖y‖ ^ 2), 0 < f q ∧ HasDerivAt f (φ q * f q) q)
    (hφ : HasDerivAt φ φ' (‖y‖ ^ 2)) : Coord.scal (radialMetric f) y =
      -2 * (6 * φ (‖y‖ ^ 2) + ‖y‖ ^ 2 * φ (‖y‖ ^ 2) ^ 2 + 4 * ‖y‖ ^ 2 * φ') / f (‖y‖ ^ 2) := by
  have hg : Coord.gram (radialMetric f) y = f (‖y‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp [Coord.gram, radialMetric_apply, EuclideanSpace.inner_single_left, Matrix.one_apply]
  have hi : (Coord.gram (radialMetric f) y)⁻¹ = (f (‖y‖ ^ 2))⁻¹ •
    (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hg, smul_mul_smul_comm, mul_inv_cancel₀ hf.self_of_nhds.1.ne', one_mul, one_smul]
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [Coord.scal, Coord.ginv, hi, Coord.ric, Coord.riem, curvature_radialMetric hf hφ]
  simp [Fin.sum_univ_three, EuclideanSpace.inner_single_right, Matrix.one_apply]
  rw [hn]
  ring

/-- The logarithmic derivative of the factor `c / q`. -/
theorem hasDerivAt_const_div {c q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun q => c / q) (-q⁻¹ * (c / q)) q :=
  ((hasDerivAt_inv hq.ne').const_mul c).congr_deriv (by field_simp)

/-- The scalar curvature of the cylinder `c |dy|² / |y|²`. -/
theorem scal_radialMetric_div {c : ℝ} (hc : 0 < c) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    Coord.scal (radialMetric fun q => c / q) y = 2 / c := by
  have h0 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy) 2
  rw [scal_radialMetric (φ := fun q => -q⁻¹) (eventually_of_mem (Ioi_mem_nhds h0) fun q hq =>
    ⟨div_pos hc hq, hasDerivAt_const_div hq⟩) (hasDerivAt_inv h0.ne').neg]
  field_simp
  ring

/-- The cylinder `c |dy|² / |y|²` is flat in the planes that contain the direction of the line. -/
theorem curvature_radialMetric_div [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 < c) (hy : y ≠ 0)
    (v w : E) : curvature (radialMetric fun q => c / q) y y v w = 0 := by
  have h0 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy) 2
  rw [curvature_radialMetric (φ := fun q => -q⁻¹) (eventually_of_mem (Ioi_mem_nhds h0) fun q hq =>
    ⟨div_pos hc hq, hasDerivAt_const_div hq⟩) (hasDerivAt_inv h0.ne').neg,
      real_inner_self_eq_norm_sq]
  generalize ‖y‖ ^ 2 = q at h0
  match_scalars <;> field_simp <;> ring

/-- The spheres in the cylinder `c |dy|² / |y|²` have curvature `1 / c`. -/
theorem sectionalCurvature_radialMetric_div [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 < c)
    (hy : y ≠ 0)
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (hyu : ⟪y, u⟫ = 0) (hyv : ⟪y, v⟫ = 0) (huv : ⟪u, v⟫ = 0) :
    sectionalCurvature (radialMetric fun q => c / q) y u v = 1 / c := by
  have h0 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy) 2
  have hu0 : ⟪u, u⟫ ≠ 0 := (real_inner_self_pos.2 hu).ne'
  have hv0 : ⟪v, v⟫ ≠ 0 := (real_inner_self_pos.2 hv).ne'
  rw [sectionalCurvature, curvature_radialMetric (φ := fun q => -q⁻¹)
    (eventually_of_mem (Ioi_mem_nhds h0) fun q hq => ⟨div_pos hc hq, hasDerivAt_const_div hq⟩)
    (hasDerivAt_inv h0.ne').neg, hyu, hyv, real_inner_comm u v, huv]
  simp only [radialMetric_apply, inner_smul_left, inner_add_left, inner_sub_left,
    RCLike.conj_to_real, huv, hyv]
  field_simp
  ring

set_option maxSynthPendingDepth 3 in
/-- Where its factor is smooth and positive, the metric is a Riemannian metric. -/
theorem isMetricOn_radialMetric [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ f (‖y‖ ^ 2)) (h0 : ∀ y ∈ U, 0 < f (‖y‖ ^ 2)) :
    IsMetricOn (radialMetric f : E → E →L[ℝ] E →L[ℝ] ℝ) U where
  isOpen := hU
  contDiffOn y hy := (((hf y hy).comp y (contDiff_norm_sq ℝ).contDiffAt).smul
    contDiffAt_const).contDiffWithinAt
  symm y u v := congrArg (f (‖y‖ ^ 2) * ·) (real_inner_comm v u)
  pos y hy _ hu := mul_pos (h0 y hy) (real_inner_self_pos.2 hu)

end Published5
