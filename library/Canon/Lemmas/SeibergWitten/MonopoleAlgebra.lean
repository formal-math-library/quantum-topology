/-
Algebraic identities on quaternionic spinors and a fact of calculus, used by the tests of the
Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.Spinor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Identities behind the tests of the Seiberg-Witten equations

Pointwise identities on quaternionic spinors which the tests of `SeibergWitten.IsMonopole` use
and which name no notion of that file: the cancellation behind the gauge invariance of the Dirac
equation, the quadratic map of the conjugate spin-c structure, and the fact that a nonzero
complex number acts on spinors without kernel.  The symmetry of the second partial derivatives
of a smooth function of three variables is recorded in the form in which the tests need it.

## Main results

* `SeibergWitten.sum_clifford_spinorSMul_add`: the derivative of a phase cancels the change of
  the gauge field in the Dirac operator.
* `SeibergWitten.quadratic_im_neg`: the opposite vector has minus the quadratic map.
* `SeibergWitten.spinorSMul_single_eq_zero_iff`: multiplication by a nonzero complex number is
  injective on spinors.
* `SeibergWitten.fderiv_fderiv_single_comm`: second partial derivatives commute.
-/

namespace SeibergWitten

open scoped ContDiff
open Quaternion

/-- The algebra behind gauge invariance of the Dirac equation: for a unit vector `n`, a complex
number `z` and a real covector `θ`, the term `c(-i θ z ψ)` from the derivative of the phase
cancels the term `(1/2) c(2 i θ) (z ψ)` from the change of the gauge field. -/
theorem sum_clifford_spinorSMul_add (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (z : ℂ) (θ : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    ∑ j, clifford (Pi.single j 1) (spinorSMul n (-Complex.I * θ j * z) ψ)
      + (1 / 2 : ℝ) • spinorSMul n Complex.I (clifford ((2 : ℝ) • θ) (spinorSMul n z ψ)) = 0 := by
  rw [Fin.sum_univ_three]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · simp [clifford, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination (z.im * (θ 0 * ψ.imI + θ 1 * ψ.imJ + θ 2 * ψ.imK)) * hn
  · simp [clifford, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination (-z.im * (θ 0 * ψ.re + θ 1 * ψ.imK - θ 2 * ψ.imJ)) * hn
  · simp [clifford, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination (-z.im * (θ 1 * ψ.re + θ 2 * ψ.imI - θ 0 * ψ.imK)) * hn
  · simp [clifford, spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination (-z.im * (θ 2 * ψ.re + θ 0 * ψ.imJ - θ 1 * ψ.imI)) * hn

/-- The conjugate spin-c structure, that of the opposite vector, has minus the quadratic map. -/
theorem quadratic_im_neg (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    (quadratic (-n) ψ v).im = -(quadratic n ψ v).im := by
  simp [quadratic, spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- Multiplication by the complex number `i`, for the third basis vector, has no kernel on
spinors. -/
theorem spinorSMul_single_I_eq_zero_iff (φ : ℍ[ℝ]) :
    spinorSMul (Pi.single 2 1) Complex.I φ = 0 ↔ φ = 0 := by
  unfold spinorSMul
  rw [mul_eq_zero]
  refine or_iff_left fun h => ?_
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp [imQ_imK] at h2

/-- Multiplication by a nonzero complex number, for the third basis vector, has no kernel on
spinors. -/
theorem spinorSMul_single_eq_zero_iff {z : ℂ} (hz : z ≠ 0) (φ : ℍ[ℝ]) :
    spinorSMul (Pi.single 2 1) z φ = 0 ↔ φ = 0 := by
  unfold spinorSMul
  rw [mul_eq_zero]
  refine or_iff_left fun h => ?_
  have h1 := congrArg (fun q : ℍ[ℝ] => q.re) h
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp [imQ_re, imQ_imK] at h1 h2
  exact hz (Complex.ext h1 h2)

/-- Second partial derivatives of a smooth function commute. -/
theorem fderiv_fderiv_single_comm {w : (Fin 3 → ℝ) → ℝ} (hw : ContDiff ℝ ∞ w) (i k : Fin 3)
    (x : Fin 3 → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ w y (Pi.single k 1)) x (Pi.single i 1) =
      fderiv ℝ (fun y => fderiv ℝ w y (Pi.single i 1)) x (Pi.single k 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have h1 : ∀ v u : Fin 3 → ℝ, fderiv ℝ (fun y => fderiv ℝ w y v) x u =
      fderiv ℝ (fderiv ℝ w) x u v := by
    intro v u
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [h1, h1]
  refine (hw.contDiffAt.isSymmSndFDerivAt ?_) _ _
  rw [minSmoothness_of_isRCLikeNormedField]
  norm_cast

end SeibergWitten
