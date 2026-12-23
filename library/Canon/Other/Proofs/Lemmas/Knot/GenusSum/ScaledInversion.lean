import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SpaceDiffeo
import Canon.Other.Proofs.Lemmas.Knot.Tie.Inversion
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The inversion followed by a scaling, as a diffeomorphism

The inversion that makes long knots, followed by multiplication by a positive number, is an
orientation-preserving diffeomorphism of space less the origin. It keeps the half-planes through
the first axis and scales upward vectors at their points.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Topology
open Set Filter

namespace Canon.GenusSum

open Tie

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The reflection in the first coordinate as a linear map. -/
def reflectX : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single 0 1)

/-- The coordinates of a reflected vector. -/
lemma reflectX_apply (v : E) : reflectX v = !₂[-v 0, v 1, v 2] := by
  ext j; fin_cases j <;> simp [reflectX] ; ring

/-- The derivative of the inversion. -/
lemma hasFDerivAt_inversion {p : E} (hp : p ≠ 0) :
    HasFDerivAt inversion
      ((‖p‖ ^ 2)⁻¹ • reflectX +
        ((-((‖p‖ ^ 2) ^ 2)⁻¹) • (2 : ℝ) • innerSL ℝ p).smulRight (reflectX p)) p := by
  have h1 : HasFDerivAt (fun q : E => (‖q‖ ^ 2)⁻¹)
      ((-((‖p‖ ^ 2) ^ 2)⁻¹) • (2 : ℝ) • innerSL ℝ p) p := by
    have h := (hasStrictFDerivAt_norm_sq p).hasFDerivAt
    refine ((hasDerivAt_inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hp))).comp_hasFDerivAt p h).congr_fderiv ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  refine (h1.smul reflectX.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  simp [inversion, reflectX_apply]

/-- The inversion has positive Jacobian determinant away from the origin. -/
lemma det_fderiv_inversion_pos {p : E} (hp : p ≠ 0) : 0 < (fderiv ℝ inversion p).det := by
  have hne : ∀ q : E, q ≠ 0 → (fderiv ℝ inversion q).det ≠ 0 := fun q hq h0 => by
    have h1 := ((contDiffAt_inversion (n := 1) (inversion_ne_zero hq)).differentiableAt
      one_ne_zero).hasFDerivAt.comp q
      ((contDiffAt_inversion (n := 1) hq).differentiableAt one_ne_zero).hasFDerivAt
    rw [show inversion ∘ inversion = id from funext inversion_inversion] at h1
    have h2 := congrArg ContinuousLinearMap.det (h1.unique (hasFDerivAt_id q))
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at h2
    simp only [ContinuousLinearMap.det] at h0
    rw [h0, mul_zero] at h2
    exact zero_ne_one (h2.trans LinearMap.det_id)
  have hcont : ContinuousOn (fun q : E => (fderiv ℝ inversion q).det) {0}ᶜ :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (ContDiffOn.continuousOn_fderiv_of_isOpen (n := 1)
        (fun q hq => (contDiffAt_inversion hq).contDiffWithinAt) isOpen_compl_singleton le_rfl)
  set e₀ : E := EuclideanSpace.single 0 1 with he
  have he0 : e₀ ≠ 0 := norm_ne_zero_iff.1 (by simp [he])
  have hid : (fderiv ℝ inversion e₀).det = 1 := by
    have hval : fderiv ℝ inversion e₀ = ContinuousLinearMap.id ℝ E := by
      rw [(hasFDerivAt_inversion he0).fderiv]
      refine ContinuousLinearMap.ext fun v => ?_
      ext j
      fin_cases j <;> simp [he, reflectX_apply, EuclideanSpace.inner_single_left] <;> ring
    rw [hval]
    exact LinearMap.det_id
  have hconn : IsPreconnected ({0}ᶜ : Set E) :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).isPreconnected
  by_contra h
  obtain ⟨q, hq, hq0⟩ := hconn.intermediate_value hp he0 hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 h, by rw [hid]; exact zero_le_one⟩)
  exact hne q hq hq0

variable {r : ℝ}

/-- The inversion followed by scaling by `r`. -/
def scaledInversion (r : ℝ) (hr : 0 < r) : SpaceDiffeo where
  toPartialHomeo :=
    { toFun := fun y => r • inversion y
      invFun := fun y => inversion (r⁻¹ • y)
      source := {0}ᶜ
      target := {0}ᶜ
      map_source' := fun y hy => smul_ne_zero hr.ne' (inversion_ne_zero hy)
      map_target' := fun y hy => inversion_ne_zero (smul_ne_zero (inv_ne_zero hr.ne') hy)
      left_inv' := fun y _ => by simp [hr.ne', inversion_inversion]
      right_inv' := fun y _ => by simp [hr.ne', inversion_inversion]
      open_source := isOpen_compl_singleton
      open_target := isOpen_compl_singleton
      continuousOn_toFun := fun y hy =>
        ((contDiffAt_inversion (n := 0) hy).continuousAt.const_smul r).continuousWithinAt
      continuousOn_invFun := fun y hy =>
        ((contDiffAt_inversion (n := 0) (smul_ne_zero (inv_ne_zero hr.ne') hy)).continuousAt.comp
          (continuousAt_id.const_smul r⁻¹)).continuousWithinAt }
  smooth y hy := ((contDiffAt_inversion hy).const_smul r).contDiffWithinAt
  smooth_symm y hy := ((contDiffAt_inversion (smul_ne_zero (inv_ne_zero hr.ne') hy)).comp y
    (contDiffAt_id.const_smul r⁻¹)).contDiffWithinAt
  det_pos y hy := by
    have h : fderiv ℝ (fun q => r • inversion q) y = r • fderiv ℝ inversion y :=
      (((contDiffAt_inversion (n := 1) hy).differentiableAt one_ne_zero).hasFDerivAt.const_smul r).fderiv
    show 0 < (fderiv ℝ (fun q => r • inversion q) y).det
    rw [h, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    exact mul_pos (pow_pos hr _) (det_fderiv_inversion_pos hy)

/-- At a point of the plane `z = 0` the inverse of the scaled inversion scales the last coordinate
of a vector by a positive number. -/
lemma fderiv_scaledInversion_symm_two (hr : 0 < r) {y : E} (hy : y ≠ 0) (h2 : y 2 = 0) (v : E) :
    fderiv ℝ (scaledInversion r hr).toPartialHomeo.symm y v 2 = r / ‖y‖ ^ 2 * v 2 := by
  have hy' : r⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hy
  have h : HasFDerivAt (fun q => inversion (r⁻¹ • q)) _ y :=
    (hasFDerivAt_inversion hy').comp y ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r⁻¹)
  show fderiv ℝ (fun q => inversion (r⁻¹ • q)) y v 2 = _
  rw [h.fderiv]
  simp [reflectX_apply, h2, norm_smul, abs_of_pos hr]
  field_simp

end Canon.GenusSum
