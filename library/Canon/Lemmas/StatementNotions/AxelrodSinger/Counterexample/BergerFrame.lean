/-
The orthonormal frame of a Berger metric.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.Manifold.TranslationFilling
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.IsotopyValue
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.Turn

/-!
# The orthonormal frame of a Berger metric

The Berger metric whose fibres `e^{iθ} x` have length `t` has an orthonormal frame of
right-invariant fields.  The component of its Levi-Civita connection along the fibres has constant
curvature.

* `StatementNotions.Berger.bergerFrame`: the frame.
* `StatementNotions.Berger.extDeriv_directionForm`: the curvature along the fibres.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set Gauge.AxelrodSinger StatementNotions.AxelrodSinger
open scoped Quaternion Manifold ContDiff Matrix

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- The first coordinate divided by `t`. -/
def shrink (t : ℝ) (a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a 0 / t, a 1, a 2]

variable {t : ℝ} (ht : 0 < t)

/-- The first coordinate divided by `t`, as an equivalence. -/
def shrinkEquiv : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := shrink t
  map_add' a b := by ext i; fin_cases i <;> simp [shrink, add_div]
  map_smul' c a := by ext i; fin_cases i <;> simp [shrink, mul_div_assoc]
  invFun a := !₂[t * a 0, a 1, a 2]
  left_inv a := by ext i; fin_cases i <;> simp [shrink, mul_div_cancel₀ _ ht.ne']
  right_inv a := by ext i; fin_cases i <;> simp [shrink, ht.ne']

/-- **The orthonormal frame** of the Berger metric. -/
def bergerFrame (x : S3) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x :=
  (shrinkEquiv ht).trans (rightFrame x)

/-- The frame is smooth. -/
theorem isLocalFrameOn_bergerFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i (x : S3) => bergerFrame ht x (EuclideanSpace.single i 1)) univ :=
  Manifold.TranslationFilling.isLocalFrameOn_of_contMDiffOn fun _ =>
    (contMDiff_rightFrame _).contMDiffOn

/-- The structure functions of the frame. -/
theorem structureFunction_bergerFrame (i j k : Fin 3) (x : S3) :
    Manifold.structureFunction (isLocalFrameOn_bergerFrame ht) i j k x =
      (shrinkEquiv ht).symm ((-2 : ℝ) • WithLp.toLp 2
        ((shrink t (EuclideanSpace.single i 1)).ofLp ⨯₃
          (shrink t (EuclideanSpace.single j 1)).ofLp)) k := by
  refine (coeff_framing (isLocalFrameOn_bergerFrame ht) x k _).trans ?_
  refine congrArg (fun v => (bergerFrame ht x).symm v k) (mlieBracket_rightFrame _ _ x) |>.trans ?_
  exact congrArg (fun v => (shrinkEquiv ht).symm v k) ((rightFrame x).symm_apply_apply _)

/-- The connection coefficients of the frame along the fibres. -/
theorem frameLeviCivitaCoeff_bergerFrame (i : Fin 3) (x : S3) :
    Manifold.frameLeviCivitaCoeff (isLocalFrameOn_bergerFrame ht) i 1 2 x =
      ![t - 2 / t, 0, 0] i := by
  unfold Manifold.frameLeviCivitaCoeff
  simp only [structureFunction_bergerFrame]
  fin_cases i <;> simp [shrinkEquiv, shrink, cross_apply]
  ring

/-- The connection of the frame along the fibres. -/
theorem directionForm_bergerFrame :
    directionForm (isLocalFrameOn_bergerFrame ht) (EuclideanSpace.single 0 t) =
      Manifold.ofFrame (isLocalFrameOn_bergerFrame ht) fun i _ => ![t - 2 / t, 0, 0] i := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := funext fun k => by fin_cases k; rfl
  have hu : ∀ a : EuclideanSpace ℝ (Fin 3), innerSL ℝ (‖EuclideanSpace.single (0 : Fin 3) t‖⁻¹ •
      EuclideanSpace.single (0 : Fin 3) t) a = a 0 := fun a => by
    simp [EuclideanSpace.inner_single_left, abs_of_pos ht, ht.ne']
  rw [hv, Manifold.ofFrame_apply]
  refine (hu _).trans ((frameConnectionVector_apply _ x (v 0) 0).trans ?_)
  show (∑ i, Manifold.frameLeviCivitaCoeff (isLocalFrameOn_bergerFrame ht) i 1 2 x •
    (isLocalFrameOn_bergerFrame ht).coeff i x) (v 0) = _
  refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [frameLeviCivitaCoeff_bergerFrame]
  exact mul_comm _ _

/-- **The curvature of the frame along the fibres.** -/
theorem extDeriv_directionForm (x : S3) :
    Manifold.extDeriv (𝓡 3)
        (directionForm (isLocalFrameOn_bergerFrame ht) (EuclideanSpace.single 0 t)) x
        ![rightFrame x (EuclideanSpace.single 1 1), rightFrame x (EuclideanSpace.single 2 1)] =
      2 * (t ^ 2 - 2) := by
  have h := Manifold.extDeriv_ofFrame_apply (isLocalFrameOn_bergerFrame ht)
    (a := fun i _ => ![t - 2 / t, 0, 0] i) (fun _ => contMDiff_const) 1 2 x
  have h1 : shrink t (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [shrink]
  have h2 : shrink t (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [shrink]
  have hv : (![rightFrame x (EuclideanSpace.single 1 1), rightFrame x (EuclideanSpace.single 2 1)] :
      Fin 2 → TangentSpace (𝓡 3) x) = ![bergerFrame ht x (EuclideanSpace.single 1 1),
        bergerFrame ht x (EuclideanSpace.single 2 1)] :=
    congrArg₂ (fun a b => ![rightFrame x a, rightFrame x b]) h1.symm h2.symm
  have hd : ∀ (i : Fin 3) (c : ℝ), Manifold.frameDeriv (fun i (x : S3) => bergerFrame ht x
      (EuclideanSpace.single i 1)) i (fun _ : S3 => c) x = 0 := fun i c => by
    unfold Manifold.frameDeriv
    rw [mfderiv_const]
    rfl
  rw [directionForm_bergerFrame, hv, h, hd, hd, Fin.sum_univ_three, structureFunction_bergerFrame]
  simp [shrinkEquiv, shrink, cross_apply]
  field_simp

end StatementNotions.Berger

end
