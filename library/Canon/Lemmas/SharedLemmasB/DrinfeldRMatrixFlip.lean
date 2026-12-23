/-
Drinfeld's R-matrix and the R-matrix of Habiro and Lê.
-/
import Canon.QuantumGroup.UhMultiplicativeRMatrix
import Canon.QuantumGroup.UhUniversalRMatrix
import Canon.Lemmas.QuantumGroup.QuantumWeyl.DrinfeldForm
import Canon.Lemmas.QuantumGroup.QuantumWeyl.RMatrixUniqueness
import Canon.Lemmas.QuantumGroup.QuantumWeyl.MultiplicativeFormula

/-!
# The two universal R-matrices of `U_h(𝔤)`

Drinfeld's universal R-matrix, `QuantumGroup.UhB.IsDrinfeldRMatrix`, belongs to the coproduct with
`Δ E_i = E_i ⊗̂ K_i + 1 ⊗̂ E_i`, and has the `E_i` in its left factor.  The element
`R = D Θ⁻¹` of Habiro and Lê, `QuantumGroup.UhB.universalRMatrix`, belongs to the opposite
coproduct, at the parameter `v = e^{h/2}`.  At this parameter the flip of the two tensor factors
carries the second to the first.
-/

namespace SharedLemmasB.DrinfeldRMatrixFlip

open QuantumGroup QuantumGroup.UhB PowerSeries

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [CharZero k]
  (C : CartanDatum I)

/-- At `v = e^{h/2}` an element is Drinfeld's universal R-matrix exactly when it is the flip of
the universal R-matrix `D Θ⁻¹` of Habiro and Lê. -/
theorem isDrinfeldRMatrix_iff_eq_comm_universalRMatrix (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w})
    (R : Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))) :
    IsDrinfeldRMatrix k C (halfParameter k) hC R ↔
      R = Hadic.completedTensorComm k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))
        (universalRMatrix k C hC w) := by
  have ht : constantCoeff (halfParameter k) ≠ 0 := by
    simp [halfParameter]
  have hu : Hadic.IsUniversalRMatrix k (drinfeldJimboComul k C (halfParameter k))
      (Hadic.completedTensorComm k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))
        (universalRMatrix k C hC w)) := by
    rw [drinfeldJimboComul_eq]
    exact isUniversalRMatrix_completedTensorComm_rMatrixOp k C hC
      (c := algebraMap ℚ k (1 / 2)) (by simp) w.2
  have hf : HasDrinfeldForm k C (halfParameter k) hC
      (Hadic.completedTensorComm k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))
        (universalRMatrix k C hC w)) := by
    have h := hasDrinfeldForm_multiplicativeRMatrix k C (halfParameter k) hC ht w.2.1
    rw [multiplicativeRMatrix, ← completedTensorComm_rMatrixOp] at h
    exact h
  refine ⟨fun h => eq_of_isUniversalRMatrix_of_hasDrinfeldForm k C (halfParameter k) hC ht hu hf
    h.1 h.2, ?_⟩
  rintro rfl
  exact ⟨hu, hf⟩

end SharedLemmasB.DrinfeldRMatrixFlip
