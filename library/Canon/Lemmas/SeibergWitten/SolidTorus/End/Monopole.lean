/-
The vortices of the solid torus as monopoles of the end frame.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Field
import Canon.Lemmas.SeibergWitten.SolidTorus.End.RotationForm
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Vortex

/-!
# Vortices in the end frame

Read in the end frame a vortex is a periodic monopole on the whole solid torus.  The frame turns
from the coordinate fields about the normal, to which the core field is orthogonal, so the base
gauge fields agree on the end: there the monopole is the gauge image by the phase `-k θ` of the
exponentially small deviation from `(2 √r, 0)`, turned about the normal.

## Main definitions

* `SeibergWitten.SolidTorus.endMonopole`: the configuration.

## Main results

* `SeibergWitten.SolidTorus.seibergWittenAt_endMonopole`: it is a monopole.
* `SeibergWitten.SolidTorus.endMonopole_add`: it is periodic.
* `SeibergWitten.SolidTorus.endMonopole_endMap`: its form on the end.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Real Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ r : ℝ} {k : ℕ} {v u : ℝ → ℝ}

/-- A vortex in the end frame. -/
def endMonopole (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (s r : ℝ) (k : ℕ)
    (v u : ℝ → ℝ) (y : Fin 3 → ℝ) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  rotatedConfiguration (isLocalFrameOn_torusFrame (s := s) hqs hq) (endFrame q s) (torusFrame q s 0)
    (vortexSpinor r k v) (vortexGauge q s k u) y

theorem torusFrame_zero_ne_zero (y : Fin 3 → ℝ) : (torusFrame q s 0 y : Fin 3 → ℝ) ≠ 0 := fun h0 => by
  have h1 : frameField q s 0 y 0 = (0 : Fin 3 → ℝ) 0 := congrFun h0 0
  simp [frameField] at h1

theorem contMDiff_torusFrame_zero (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) ∞
      (fun y => (⟨y, torusFrame q s 0 y⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) :=
  contMDiffOn_univ.1 ((isLocalFrameOn_torusFrame hqs hq).contMDiffOn 0)

theorem endFrameMatrix_isRotation (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) :
    (∀ y, frameMatrix (isLocalFrameOn_torusFrame (s := s) hqs hq) (endFrame q s) y *
        (frameMatrix (isLocalFrameOn_torusFrame (s := s) hqs hq) (endFrame q s) y)ᵀ = 1) ∧
      ∀ y, (frameMatrix (isLocalFrameOn_torusFrame (s := s) hqs hq) (endFrame q s) y).det = 1 := by
  refine ⟨fun y => ?_, fun y => ?_⟩ <;> rw [frameMatrix_endFrame hqs hq]
  exacts [endFrameMatrix_mul_transpose y, det_endFrameMatrix y]

/-- **A vortex is a monopole of the end frame.** -/
theorem seibergWittenAt_endMonopole (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsTorusMonopole hqs hq s ℓ r η (vortexSpinor r k v) (vortexGauge q s k u))
    (y : Fin 3 → ℝ) :
    seibergWittenAt (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) η y
      (endMonopole hqs hq s r k v u y, fun i =>
        (frameDeriv (endFrame q s) i (fun z => (endMonopole hqs hq s r k v u z).1) y,
          frameDeriv (endFrame q s) i (fun z => (endMonopole hqs hq s r k v u z).2) y)) = 0 := by
  refine seibergWittenAt_rotatedConfiguration (isLocalFrameOn_torusFrame hqs hq)
    (isLocalFrameOn_endFrame hqs hq) (endFrameMatrix_isRotation hqs hq).1
    (endFrameMatrix_isRotation hqs hq).2 (contMDiff_torusFrame_zero hqs hq)
    torusFrame_zero_ne_zero η
    ((h.contDiff_spinor.differentiable (by norm_num) y).mdifferentiableAt)
    ((h.contDiff_gauge.differentiable (by norm_num) y).mdifferentiableAt) ?_
  simp only [frameDeriv_torusFrame]
  exact h.equation y

/-- The rotation to the end frame does not change along the core. -/
theorem frameRotationForm_endFrame_add (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    (k : Fin 3) (y : Fin 3 → ℝ) :
    frameRotationForm (isLocalFrameOn_torusFrame (s := s) hqs hq) (endFrame q s) (torusFrame q s 0)
        k (y + Pi.single 0 ℓ) =
      frameRotationForm (isLocalFrameOn_torusFrame (s := s) hqs hq) (endFrame q s)
        (torusFrame q s 0) k y := by
  have hd : ∀ j, frameDeriv (torusFrame q s) k (fun z => endFrameMatrix z j) (y + Pi.single 0 ℓ) =
      frameDeriv (torusFrame q s) k (fun z => endFrameMatrix z j) y := fun j => by
    rw [frameDeriv_torusFrame, frameDeriv_torusFrame, frameField_add,
      ← fderiv_comp_add_right (Pi.single 0 ℓ : Fin 3 → ℝ)]
    simp only [endFrameMatrix_add]
  simp only [frameRotationForm, angularVelocity, direction_torusFrame hqs hq, hd,
    frameMatrix_endFrame hqs hq, endFrameMatrix_add]

/-- **It is periodic.** -/
theorem endMonopole_add (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsTorusMonopole hqs hq s ℓ r η (vortexSpinor r k v) (vortexGauge q s k u))
    (y : Fin 3 → ℝ) :
    endMonopole hqs hq s r k v u (y + Pi.single 0 ℓ) = endMonopole hqs hq s r k v u y := by
  simp only [endMonopole, rotatedConfiguration, frameMatrix_endFrame hqs hq, endFrameMatrix_add,
    h.periodic_spinor, h.periodic_gauge, frameRotationForm_endFrame_add hqs hq]

/-- **The form on the end**: the gauge image of `(2 √r exp (f / 2), -f' du 1)` by the phase
`-k θ`, turned about the normal. -/
theorem endMonopole_endMap (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) {A : ℝ}
    (hA : ∀ σ, A ≤ σ → q σ = σ⁻¹) (r : ℝ) (k : ℕ) (v u : ℝ → ℝ) {y : Fin 3 → ℝ}
    (hy : A < exp (2 * y 2)) (hy2 : 2 < exp (2 * y 2)) :
    endMonopole hqs hq s r k v u (endMap s y) =
      (spinorSMul ![sin (endAngle s y), -cos (endAngle s y), 0]
          (Complex.exp (((-(k * endAngle s y) : ℝ) : ℂ) * Complex.I))⁻¹ (endSpinor r k v y),
        normalTurn s y *ᵥ fun i =>
          endGauge k u y i + 2 * fderiv ℝ (fun z => -(k * endAngle s z)) y (Pi.single i 1)) := by
  have hM := endFrameMatrix_endMap (s := s) hy2.le
  refine Prod.ext ?_ ?_
  · show rotQ (frameMatrix _ _ _) (vortexSpinor r k v (endMap s y)) = _
    rw [frameMatrix_endFrame hqs hq, vortexSpinor_endMap,
      rotQ_spinorSMul (endFrameMatrix_mul_transpose _) (det_endFrameMatrix _)]
    congr 1
    · rw [hM]
      funext i
      fin_cases i <;> simp [normalTurn, endRotation, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    · apply ext_re_imVec
      · rfl
      · rw [imVec_rotQ]
        simp [endSpinor, imVec]
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp only [endMonopole, rotatedConfiguration]
    have hT : (endRotation s y)ᵀ * endRotation s y = 1 :=
      mul_eq_one_comm.1 (endRotation_mul_transpose s y)
    set a : Fin 3 → ℝ := vortexGauge q s k u (endMap s y) with ha
    set β : Fin 3 → ℝ := fun n => frameRotationForm (isLocalFrameOn_torusFrame (s := s) hqs hq)
      (endFrame q s) (torusFrame q s 0) n (endMap s y) with hβdef
    have hβ : endRotation s y *ᵥ β = ![s, 1, 0] := by
      have hb : β = (endRotation s y)ᵀ *ᵥ ![s, 1, 0] := funext fun n => by
        rw [hβdef]
        simp only [frameRotationForm_endFrame_endMap hqs hq hy2 (hA _ hy.le)]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hb, Matrix.mulVec_mulVec, endRotation_mul_transpose, Matrix.one_mulVec]
    rw [show (fun m => ∑ n, frameMatrix (isLocalFrameOn_torusFrame (s := s) hqs hq) (endFrame q s)
        (endMap s y) m n * (a n - β n)) =
        normalTurn s y *ᵥ (endRotation s y *ᵥ (a - β)) by
      rw [Matrix.mulVec_mulVec, ← hM, frameMatrix_endFrame hqs hq]
      rfl]
    congr 1
    rw [Matrix.mulVec_sub, hβ]
    funext i
    have hi := vortexGauge_endMap (s := s) (k := k) (u := u) hA hy i
    show ∑ l, endRotation s y i l * a l - ![s, 1, 0] i = _
    rw [ha, hi]
    ring

end SeibergWitten.SolidTorus

end
