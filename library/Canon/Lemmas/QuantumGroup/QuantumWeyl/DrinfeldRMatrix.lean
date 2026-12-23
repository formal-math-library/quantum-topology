/-
Drinfeld's universal R-matrix as an ordered product of q-exponentials.
-/
import Canon.Lemmas.QuantumGroup.QuantumWeyl.DrinfeldForm
import Canon.Lemmas.QuantumGroup.QuantumWeyl.MultiplicativeFormula
import Canon.Lemmas.QuantumGroup.QuantumWeyl.RMatrixUniqueness
import Canon.QuantumGroup.UhMultiplicativeRMatrix

/-!
# Drinfeld's universal R-matrix

The ordered product of the `q`-exponentials of the root vectors along a reduced word of the longest
element, with the Cartan part in front, is the only universal R-matrix of Drinfeld's form.

## Main results

* `QuantumGroup.UhB.eq_multiplicativeRMatrix_iff_isDrinfeldRMatrix`
-/

namespace QuantumGroup.UhB

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [CharZero k]
  (C : CartanDatum I)

/-- **Drinfeld's universal R-matrix** is the multiplicative R-matrix of every reduced word of the
longest element. -/
theorem eq_multiplicativeRMatrix_iff_isDrinfeldRMatrix (hC : C.IsFiniteType) {c : k} (hc : c ≠ 0)
    {w : List I} (hw : C.IsLongestWord w)
    {R : Hadic.completedTensor k (UhB k C (PowerSeries.C c)) (UhB k C (PowerSeries.C c))} :
    R = multiplicativeRMatrix k C (PowerSeries.C c) hC w ↔
      IsDrinfeldRMatrix k C (PowerSeries.C c) hC R := by
  have ht : PowerSeries.constantCoeff (PowerSeries.C c) ≠ 0 := by
    rwa [PowerSeries.constantCoeff_C]
  have hu := isUniversalRMatrix_completedTensorComm_rMatrixOp k C hC hc.isUnit hw
  rw [← drinfeldJimboComul_eq, completedTensorComm_rMatrixOp] at hu
  have hf := hasDrinfeldForm_multiplicativeRMatrix k C (PowerSeries.C c) hC ht hw.1
  refine ⟨?_, fun h => eq_of_isUniversalRMatrix_of_hasDrinfeldForm k C _ hC ht hu hf h.1 h.2⟩
  rintro rfl
  exact ⟨hu, hf⟩

end QuantumGroup.UhB
