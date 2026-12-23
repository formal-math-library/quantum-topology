import Canon.Quantum.Entropy
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# The von Neumann entropy as a trace

The von Neumann entropy is defined by the eigenvalues. It is `-Tr (ρ log ρ)`, with the logarithm of
the continuous functional calculus.

## Main results

* `Quantum.coe_vonNeumannEntropy`.
-/

namespace Quantum

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}

/-- The von Neumann entropy of a Hermitian matrix `ρ`, such as a density matrix, is
`-Tr (ρ log ρ)`. -/
theorem coe_vonNeumannEntropy (h : ρ.IsHermitian) :
    (vonNeumannEntropy ρ : ℂ) = -(ρ * cfc Real.log ρ).trace := by
  have hc : ContinuousOn Real.log (spectrum ℝ ρ) := (Matrix.finite_real_spectrum).continuousOn _
  have e : ρ * cfc Real.log ρ = h.cfc fun x => x * Real.log x := by
    rw [← h.cfc_eq, cfc_mul (fun x => x) _ ρ continuousOn_id hc,
      cfc_id' ℝ ρ (show IsSelfAdjoint ρ from h)]
  rw [e, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal, vonNeumannEntropy, dif_pos h]
  simp [Real.negMulLog]

end Quantum
