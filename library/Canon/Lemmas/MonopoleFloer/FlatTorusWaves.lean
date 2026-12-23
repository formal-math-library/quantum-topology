/-
Reducible critical points with waves as spinors on the flat three-torus.
-/
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.MonopoleEquations
import Canon.Lemmas.SeibergWitten.TorusLinearization
import Canon.MonopoleFloer.Configuration

/-!
# Waves on the flat three-torus

The spinors `exp (2π n x₂ k)` are eigenvectors of the Dirac operator of the trivial connection, with
the eigenvalues `2π n`.  A multiple of the spinor, added to the gradient, moves the spectrum.

## Main definitions

* `MonopoleFloer.massPerturbation r`: the perturbation that adds `r` to the Dirac operator.
* `MonopoleFloer.wavePoint n`: the reducible point with such a spinor.

## Main results

* `MonopoleFloer.blownGradient_wavePoint`, `MonopoleFloer.rate_wavePoint`: it is a zero of the
  vector field, with `Λ = 2π n + r`.
* `MonopoleFloer.gauge_wavePoint`: a gauge transformation makes the spinor constant.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- The gradient of the multiple `r / 2` of the square of the norm of the spinor. -/
def massPerturbation (r : ℝ) (v : Field (FlatTorus 3)) : Field (FlatTorus 3) :=
  (0, r • v.2)

/-- The reducible point of the flat torus with the zero form and the spinor
`exp (2π n x₂ k)`. -/
def wavePoint (n : ℤ) : BlownUp (FlatTorus 3) :=
  ⟨0, 0, fun y => ((torusPhase (Pi.single 2 n) y).re : ℍ[ℝ]) +
    (torusPhase (Pi.single 2 n) y).im • imQ (Pi.single 2 1)⟩

/-- The characters are smooth. -/
private theorem contMDiff_torusPhase (n : Fin 3 → ℤ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (torusPhase n) :=
  (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase n)

/-- The complex numbers as quaternions. -/
private def waveMap : ℂ →L[ℝ] ℍ[ℝ] :=
  Complex.reCLM.smulRight 1 + Complex.imCLM.smulRight (imQ (Pi.single 2 1))

private theorem wavePoint_spinor (n : ℤ) :
    (wavePoint n).spinor = fun y => waveMap (torusPhase (Pi.single 2 n) y) := by
  funext y
  simp [wavePoint, waveMap, ← Quaternion.coe_mul_eq_smul (torusPhase (Pi.single 2 n) y).re]

/-- The square of the real part and that of the imaginary part have the sum one. -/
private theorem re_mul_add_im_mul (n : Fin 3 → ℤ) (y : FlatTorus 3) :
    (torusPhase n y).re * (torusPhase n y).re + (torusPhase n y).im * (torusPhase n y).im = 1 := by
  have h := norm_torusPhase n y
  rwa [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at h

/-- The waves have norm one everywhere. -/
private theorem norm_wavePoint (n : ℤ) (y : FlatTorus 3) : ‖(wavePoint n).spinor y‖ ^ 2 = 1 := by
  have h := re_mul_add_im_mul (Pi.single (2 : Fin 3) n) y
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [wavePoint, imQ_re, imQ_imI, imQ_imJ, imQ_imK, sq, h]

/-- The waves are points of the blow-up. -/
theorem isConfiguration_wavePoint (n : ℤ) :
    IsConfiguration (torusFrame (d := 3)) (wavePoint n) := by
  refine ⟨⟨contMDiff_const, ?_⟩, le_rfl, by simp [norm_wavePoint, frameVolume_torusFrame_eq_haar]⟩
  show ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (wavePoint n).spinor
  rw [wavePoint_spinor]
  exact waveMap.contMDiff.comp (contMDiff_torusPhase _)

/-- **The waves are eigenspinors** of the Dirac operator. -/
theorem diracOperator_wavePoint (n : ℤ) (y : FlatTorus 3) :
    diracOperator (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (wavePoint n).form
      (wavePoint n).spinor y = (2 * Real.pi * n) • (wavePoint n).spinor y := by
  have h (i : Fin 3) : frameDeriv (torusFrame (d := 3)) i (wavePoint n).spinor y =
      waveMap (frameDeriv torusFrame i (torusPhase (Pi.single 2 n)) y) := by
    rw [wavePoint_spinor]
    exact frameDeriv_clm_apply torusFrame i waveMap
      ((contMDiff_torusPhase _).mdifferentiableAt (by simp))
  simp only [diracOperator, dirac_torusFrame, h, frameDeriv_torusPhase]
  rw [wavePoint_spinor]
  ext <;> simp [Fin.sum_univ_three, waveMap, wavePoint, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- With the perturbation the eigenvalue is `2π n + r`. -/
private theorem spinorGradient_wavePoint (r : ℝ) (n : ℤ) (y : FlatTorus 3) :
    spinorGradient (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (massPerturbation r)
      (wavePoint n) y = (2 * Real.pi * n + r) • (wavePoint n).spinor y := by
  have hd : HasDerivAt (fun s : ℝ => r • s • (wavePoint n).spinor y)
      (r • (1 : ℝ) • (wavePoint n).spinor y) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const _).const_smul r
  rw [spinorGradient, diracOperator_wavePoint, add_smul]
  congr 1
  simpa [blownPerturbation, massPerturbation, show (wavePoint n).radius = 0 from rfl] using hd.deriv

/-- **The number `Λ`** of the waves. -/
theorem rate_wavePoint (r : ℝ) (n : ℤ) :
    rate (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (massPerturbation r) (wavePoint n) =
      2 * Real.pi * n + r := by
  simp only [rate, spinorGradient_wavePoint, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_wavePoint, mul_one, frameVolume_torusFrame_eq_haar, integral_const, probReal_univ,
    one_smul]

/-- **The vector field vanishes at the waves.** -/
theorem blownGradient_wavePoint (r : ℝ) (n : ℤ) :
    blownGradient (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (massPerturbation r)
      (wavePoint n) = 0 := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext (mul_zero _) (funext fun y => ?_))
  · simp [blownGradient, gradient, BlownUp.blowDown, starCurvature, curvature_torusFrame,
      frameDeriv_torusFrame_const, massPerturbation, wavePoint, quadratic, spinorInner, clifford]
  · show spinorGradient _ _ _ _ y - rate _ _ _ _ • _ = _
    rw [spinorGradient_wavePoint, rate_wavePoint]
    exact sub_self _

/-- **A gauge transformation makes the spinor constant** and the form `-4π n dx₂`. -/
theorem gauge_wavePoint (n : ℤ) : torusPhase (Pi.single 2 n) ∈ gaugeGroup (FlatTorus 3) ∧
    (wavePoint n).gauge (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (torusPhase (Pi.single 2 n)) =
        ⟨fun _ => Pi.single 2 (-4 * Real.pi * n), 0, fun _ => 1⟩ := by
  refine ⟨⟨contMDiff_torusPhase _, norm_torusPhase _⟩,
    BlownUp.ext (funext fun y => funext fun k => ?_) rfl (funext fun y => ?_)⟩
  · have h0 : torusPhase (Pi.single (2 : Fin 3) n) y ≠ 0 := fun h => by
      simpa [h] using norm_torusPhase (Pi.single (2 : Fin 3) n) y
    simp only [BlownUp.gauge, gaugeField, frameDeriv_torusPhase, BlownUp.form_mk]
    rw [mul_comm _ (torusPhase _ y), ← mul_assoc, inv_mul_cancel₀ h0]
    fin_cases k <;> simp [wavePoint]
    ring
  · have h := re_mul_add_im_mul (Pi.single (2 : Fin 3) n) y
    simp only [BlownUp.gauge, gaugeField, BlownUp.spinor_mk, spinorSMul, direction_torusFrame_two]
    ext <;> simp [wavePoint, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · linarith
    · ring

end MonopoleFloer
