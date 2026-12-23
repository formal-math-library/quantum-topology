import Canon.Lemmas.JonesApproximation.EncodedCircuit
import Canon.Published3.Quantum.PhaseGate

/-!
# The gate `diag (1, z)`

The approximation of the Jones polynomial uses the matrix `diag (1, z)` for every complex number
`z`. It is the phase gate when `z` has modulus one, and otherwise it is no gate.

## Main results

* `Published3.Links.PhaseGate.phaseGate_eq`: the matrix is the phase gate for `z` of modulus one.
* `Published3.Links.PhaseGate.phaseGate_mem_unitaryGroup_iff`: for other `z` it is not unitary.
-/

namespace Published3.Links.PhaseGate

/-- For a complex number of modulus one the matrix `diag (1, z)` is the phase gate. -/
theorem phaseGate_eq (z : Circle) : JonesApproximation.phaseGate z = Quantum.phaseGate z :=
  rfl

/-- The matrix `diag (1, z)` is a gate if and only if it is a phase gate. -/
theorem phaseGate_mem_unitaryGroup_iff (z : ℂ) :
    JonesApproximation.phaseGate z ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ ↔
      ∃ w : Circle, z = w ∧ JonesApproximation.phaseGate z = Quantum.phaseGate w := by
  constructor
  · intro h
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 h) fun _ => true) fun _ => true
    rw [JonesApproximation.phaseGate, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h1
    have h2 : z * star z = 1 := h1
    refine ⟨⟨z, mem_sphere_zero_iff_norm.2 ?_⟩, rfl, rfl⟩
    have h3 : ‖z‖ * ‖z‖ = 1 := by simpa using congrArg norm h2
    exact (mul_self_eq_one_iff.1 h3).resolve_right fun h => by linarith [norm_nonneg z]
  · rintro ⟨w, -, h⟩
    rw [h]
    exact (Quantum.phaseGate w).2

end Published3.Links.PhaseGate
