/-
The one-form of a moving orthonormal frame seen from a direction.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.TwistedForm
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The one-form of a moving frame

A positive orthonormal frame `h` moves with the axial vector `a` of its matrix of connection.
The form `θ = k s ⟨a, q / ‖q‖⟩` in a parameter `s`, a direction `q` and the frame has as
differential the transgression of the connection `s a`.  At `s = 1` this connection is flat, and
`θ` is a primitive of the difference of the solid angle forms of `∑ qᵢ hᵢ` and of `q`.

## Main definitions

* `Manifold3.KKT.FrameSpace`, `Manifold3.KKT.frameAxis`: the space and the axial vector.
* `Manifold3.KKT.rotationForm`: the one-form.

## Main results

* `Manifold3.KKT.extDeriv_rotationForm_apply`: its differential.
* `Manifold3.KKT.solidAngle_combination`: the value at `s = 1`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped RealInnerProductSpace ContDiff Manifold
open Jacobi.Convergence (tripleDet solidAngleForm_eq)

noncomputable section

namespace Manifold3.KKT

/-- A parameter, a direction and three vectors of a frame. -/
abbrev FrameSpace : Type := ℝ × R3 × (Fin 3 → R3)

/-- The axial vector of the moving frame: the products of the vectors with the velocities. -/
def frameAxis (h : Fin 3 → R3) : (Fin 3 → R3) →L[ℝ] R3 :=
  ∑ i, ((innerSL ℝ (h (i + 2))).comp (ContinuousLinearMap.proj (i + 1))).smulRight
    (EuclideanSpace.single i 1)

theorem frameAxis_coord (h v : Fin 3 → R3) (i : Fin 3) :
    frameAxis h v i = ⟪h (i + 2), v (i + 1)⟫ := by
  fin_cases i <;> simp [frameAxis, Fin.sum_univ_three]

/-- The velocities of the frame. -/
def frameVelocity : FrameSpace →L[ℝ] Fin 3 → R3 :=
  (ContinuousLinearMap.snd ℝ R3 (Fin 3 → R3)).comp (ContinuousLinearMap.snd ℝ ℝ _)

/-- The values of the one-form `k s ⟨a, q / ‖q‖⟩`. -/
def rotationValue (z : FrameSpace) : FrameSpace →L[ℝ] ℝ :=
  ∑ i, (anomalyConstant * z.1 * (z.2.1 i / ‖z.2.1‖)) •
    ((innerSL ℝ (z.2.2 (i + 2))).comp ((ContinuousLinearMap.proj (i + 1)).comp frameVelocity))

/-- The one-form `k s ⟨a, q / ‖q‖⟩`. -/
def rotationForm (z : FrameSpace) : FrameSpace [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ FrameSpace ℝ 0 (rotationValue z)

theorem rotationForm_apply (z : FrameSpace) (X : Fin 1 → FrameSpace) :
    rotationForm z X = ∑ i, anomalyConstant * z.1 * (z.2.1 i / ‖z.2.1‖) *
      ⟪z.2.2 (i + 2), (X 0).2.2 (i + 1)⟫ := by
  simp [rotationForm, rotationValue, frameVelocity]

/-- The one-form is smooth where the direction does not vanish. -/
theorem contDiffOn_rotationForm :
    ContDiffOn ℝ ∞ rotationForm {z : FrameSpace | z.2.1 ≠ 0} := by
  have hq : ContDiff ℝ ∞ fun z : FrameSpace => z.2.1 := contDiff_fst.comp contDiff_snd
  refine (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := FrameSpace) (F := ℝ) (0 : Fin 1)).contDiff
    |>.comp_contDiffOn ?_
  refine ContDiffOn.sum fun i _ => ContDiffOn.fun_smul ?_ ?_
  · exact (contDiff_const.mul contDiff_fst).contDiffOn.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hq).contDiffOn.div
        (hq.contDiffOn.norm ℝ fun _ hz => hz) fun _ hz => norm_ne_zero_iff.2 hz)
  · exact (((innerSL ℝ).contDiff.comp ((contDiff_apply ℝ R3 (i + 2)).comp
      (contDiff_snd.comp contDiff_snd))).clm_comp contDiff_const).contDiffOn

theorem differentiableAt_rotationForm {z : FrameSpace} (hz : z.2.1 ≠ 0) :
    DifferentiableAt ℝ rotationForm z :=
  (contDiffOn_rotationForm.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage (continuous_fst.comp continuous_snd)).mem_nhds hz)

/-- The differential of the one-form. -/
theorem extDeriv_rotationForm_apply {z : FrameSpace} (hz : z.2.1 ≠ 0) (X Z : FrameSpace) :
    Manifold.extDeriv 𝓘(ℝ, FrameSpace) rotationForm z ![X, Z] =
      anomalyConstant * ∑ i, ((X.1 * (z.2.1 i / ‖z.2.1‖) + z.1 * directionDeriv z.2.1 X.2.1 i) *
          ⟪z.2.2 (i + 2), Z.2.2 (i + 1)⟫ -
        (Z.1 * (z.2.1 i / ‖z.2.1‖) + z.1 * directionDeriv z.2.1 Z.2.1 i) *
          ⟪z.2.2 (i + 2), X.2.2 (i + 1)⟫ +
        z.1 * (z.2.1 i / ‖z.2.1‖) *
          (⟪X.2.2 (i + 2), Z.2.2 (i + 1)⟫ - ⟪Z.2.2 (i + 2), X.2.2 (i + 1)⟫)) := by
  have key : ∀ X Z : FrameSpace, fderiv ℝ (fun w => rotationForm w ![Z]) z X =
      ∑ i, anomalyConstant * ((X.1 * (z.2.1 i / ‖z.2.1‖) + z.1 * directionDeriv z.2.1 X.2.1 i) *
        ⟪z.2.2 (i + 2), Z.2.2 (i + 1)⟫ +
          z.1 * (z.2.1 i / ‖z.2.1‖) * ⟪X.2.2 (i + 2), Z.2.2 (i + 1)⟫) := by
    intro X Z
    have hline : HasDerivAt (fun t : ℝ => z + t • X) X 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add z
    have hd : HasDerivAt (fun t : ℝ => rotationForm (z + t • X) ![Z])
        (fderiv ℝ (fun w => rotationForm w ![Z]) z X) 0 := by
      exact (((differentiableAt_rotationForm hz).continuousAlternatingMap_apply_const
        ![Z]).hasFDerivAt).comp_hasDerivAt_of_eq 0 hline (by simp)
    refine hd.unique ?_
    simp only [rotationForm_apply, Matrix.cons_val_zero]
    refine (HasDerivAt.fun_sum fun i _ => ?_)
    have hq : HasDerivAt (fun t : ℝ => z.2.1 + t • X.2.1) X.2.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X.2.1).const_add z.2.1
    have hn : ‖z.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hnorm : HasDerivAt (fun t : ℝ => ‖z.2.1 + t • X.2.1‖)
        (⟪z.2.1, X.2.1⟫ / ‖z.2.1‖) 0 := by
      have h := hq.norm_sq.sqrt (by simpa using hn)
      simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at h
      refine h.congr_deriv ?_
      field_simp
    have hu := (Jacobi.Convergence.hasDerivAt_coord hq i).div hnorm (by simpa using hn)
    have hs : HasDerivAt (fun t : ℝ => z.1 + t * X.1) X.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const X.1).const_add z.1
    have hh : HasDerivAt (fun t : ℝ => ⟪z.2.2 (i + 2) + t • X.2.2 (i + 2), Z.2.2 (i + 1)⟫)
        ⟪X.2.2 (i + 2), Z.2.2 (i + 1)⟫ 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).smul_const (X.2.2 (i + 2))).const_add
        (z.2.2 (i + 2))).inner ℝ (hasDerivAt_const (0 : ℝ) (Z.2.2 (i + 1)))
      simpa using h
    refine ((((hs.mul hu).mul hh).const_mul anomalyConstant).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp only [Pi.mul_apply, Pi.div_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Pi.mul_apply, Pi.div_apply, zero_smul, add_zero, zero_mul, directionDeriv_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
  rw [Manifold.extDeriv_oneForm_apply (differentiableAt_rotationForm hz), key, key,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A positive orthonormal frame. -/
def IsFrame (h : Fin 3 → R3) : Prop :=
  Orthonormal ℝ h ∧ tripleDet (h 0) (h 1) (h 2) = 1

/-- The velocities keep the frame orthonormal. -/
def IsFrameVelocity (h v : Fin 3 → R3) : Prop :=
  ∀ a b, ⟪h a, v b⟫ + ⟪h b, v a⟫ = 0

/-- The combination of the vectors of a frame. -/
def frameCombination (h : Fin 3 → R3) : R3 →ₗ[ℝ] R3 where
  toFun x := ∑ i, x i • h i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul, Finset.smul_sum]

theorem frameCombination_apply (h : Fin 3 → R3) (x : R3) :
    frameCombination h x = ∑ i, x i • h i := rfl

theorem inner_frameCombination {h : Fin 3 → R3} (hh : IsFrame h) (x y : R3) :
    ⟪frameCombination h x, frameCombination h y⟫ = ⟪x, y⟫ := by
  have := fun a b => orthonormal_iff_ite.1 hh.1 a b
  simp only [frameCombination_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, this]
  simp [inner_eq_sum, Fin.sum_univ_three, mul_comm]

/-- A positive orthonormal frame keeps the solid angle form. -/
theorem solidAngleForm_frameCombination {h : Fin 3 → R3} (hh : IsFrame h) (y u v : R3) :
    Manifold.solidAngleForm (frameCombination h y)
        ![frameCombination h u, frameCombination h v] = Manifold.solidAngleForm y ![u, v] := by
  have hn : ‖frameCombination h y‖ = ‖y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_frameCombination hh]
  have hdet : tripleDet (frameCombination h y) (frameCombination h u) (frameCombination h v) =
      tripleDet (h 0) (h 1) (h 2) * tripleDet y u v := by
    simp only [tripleDet, frameCombination_apply, Fin.sum_univ_three, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  rw [solidAngleForm_eq, solidAngleForm_eq, hn, hdet, hh.2, one_mul]

/-- A vector in a frame. -/
theorem sum_inner_frame {h : Fin 3 → R3} (hh : IsFrame h) (w : R3) :
    ∑ l, ⟪h l, w⟫ • h l = w := by
  set b := (basisOfOrthonormalOfCardEqFinrank hh.1
    (by simp)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hh.1) with hb
  have e : ∀ l, b l = h l := fun l => by simp [hb]
  simpa [e] using b.sum_repr' w

/-- The velocity of a vector of the frame. -/
theorem frameVelocity_eq {h v : Fin 3 → R3} (hh : IsFrame h) (hv : IsFrameVelocity h v)
    (k : Fin 3) :
    v k = frameCombination h (cross (frameAxis h v) (EuclideanSpace.single k 1)) := by
  conv_lhs => rw [← sum_inner_frame hh (v k)]
  rw [frameCombination_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have h00 := hv 0 0
  have h11 := hv 1 1
  have h22 := hv 2 2
  have h01 := hv 0 1
  have h12 := hv 1 2
  have h02 := hv 0 2
  fin_cases k <;> fin_cases l <;> simp [cross_apply, frameAxis_coord] <;> linarith

/-- The differential of the axial vector along velocities of the frame. -/
theorem inner_velocities {h v w : Fin 3 → R3} (hh : IsFrame h) (hv : IsFrameVelocity h v)
    (hw : IsFrameVelocity h w) (i : Fin 3) :
    ⟪v (i + 2), w (i + 1)⟫ - ⟪w (i + 2), v (i + 1)⟫ =
      -(cross (frameAxis h v) (frameAxis h w) i) := by
  rw [frameVelocity_eq hh hv, frameVelocity_eq hh hw, frameVelocity_eq hh hw (i + 2),
    frameVelocity_eq hh hv (i + 1), inner_frameCombination hh, inner_frameCombination hh]
  fin_cases i <;> simp [inner_eq_sum, cross_apply] <;> ring

/-- The exterior derivative of the connection `s a` on a pair of tangent vectors. -/
def axisDifferential (z : FrameSpace) (i : Fin 3) (X Z : FrameSpace) : ℝ :=
  X.1 * frameAxis z.2.2 Z.2.2 i - Z.1 * frameAxis z.2.2 X.2.2 i -
    z.1 * cross (frameAxis z.2.2 X.2.2) (frameAxis z.2.2 Z.2.2) i

/-- The differential of the one-form is the transgression of the connection `s a`. -/
theorem extDeriv_rotationForm {z : FrameSpace} (hz : z.2.1 ≠ 0) (hh : IsFrame z.2.2)
    {X Z : FrameSpace} (hX : IsFrameVelocity z.2.2 X.2.2) (hZ : IsFrameVelocity z.2.2 Z.2.2) :
    Manifold.extDeriv 𝓘(ℝ, FrameSpace) rotationForm z ![X, Z] =
      anomalyConstant * ((∑ i, z.2.1 i / ‖z.2.1‖ * axisDifferential z i X Z) +
        (⟪directionDeriv z.2.1 X.2.1, z.1 • frameAxis z.2.2 Z.2.2⟫ -
          ⟪z.1 • frameAxis z.2.2 X.2.2, directionDeriv z.2.1 Z.2.1⟫)) := by
  rw [extDeriv_rotationForm_apply hz]
  simp only [inner_velocities hh hX hZ]
  simp only [← frameAxis_coord, axisDifferential, inner_eq_sum,
    Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul]
  ring

/-- At the parameter one the differential is the difference of the solid angles of the
combination of the frame and of the direction. -/
theorem solidAngle_combination {z : FrameSpace} (hz : z.2.1 ≠ 0) (hs : z.1 = 1)
    (hh : IsFrame z.2.2) {X Z : FrameSpace} (hX : IsFrameVelocity z.2.2 X.2.2)
    (hZ : IsFrameVelocity z.2.2 Z.2.2) (hXs : X.1 = 0) (hZs : Z.1 = 0) :
    Manifold.solidAngleForm z.2.1 ![X.2.1, Z.2.1] +
        Manifold.extDeriv 𝓘(ℝ, FrameSpace) rotationForm z ![X, Z] =
      Manifold.solidAngleForm (frameCombination z.2.2 z.2.1)
        ![(∑ i, z.2.1 i • X.2.2 i) + frameCombination z.2.2 X.2.1,
          (∑ i, z.2.1 i • Z.2.2 i) + frameCombination z.2.2 Z.2.1] := by
  have hsum : ∀ v, IsFrameVelocity z.2.2 v → (∑ i, z.2.1 i • v i) =
      frameCombination z.2.2 (cross (frameAxis z.2.2 v) z.2.1) := fun v hv => by
    rw [Finset.sum_congr rfl fun i _ => congrArg (z.2.1 i • ·) (frameVelocity_eq hh hv i)]
    simp only [← map_smul, ← map_sum]
    congr 2
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  rw [hsum _ hX, hsum _ hZ, ← map_add, ← map_add, solidAngleForm_frameCombination hh,
    extDeriv_rotationForm hz hh hX hZ, add_comm (cross _ _) X.2.1, add_comm (cross _ _) Z.2.1]
  have key := solidAngleForm_twist hz (frameAxis z.2.2 X.2.2) (frameAxis z.2.2 Z.2.2) X.2.1 Z.2.1
  simp only [axisDifferential, hs, hXs, hZs, one_smul, inner_eq_sum, Fin.sum_univ_three] at key ⊢
  linear_combination -key

end Manifold3.KKT

end
