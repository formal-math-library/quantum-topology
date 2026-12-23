import Canon.LinearAlgebra.CliffordAlgebra.TenfoldWay

open CliffordAlgebra

namespace TenfoldWaySide

/-- The handed-over `complexDivisionAlgebra_one`, its last ascription written out: in the complex
Clifford algebra on one generator of square `+1` there is an odd element of square `+1`. -/
theorem complexDivisionAlgebra_one_as_handed_over :
    ∃ x ∈ evenOdd (QuadraticMap.weightedSumSquares ℂ fun _ : Fin (1 : ZMod 2).val => (1 : ℂ)) 1,
      x * x = (1 : CliffordAlgebra
        (QuadraticMap.weightedSumSquares ℂ fun _ : Fin (1 : ZMod 2).val => (1 : ℂ))) := by
  refine ⟨ι _ (Pi.single ⟨0, by decide⟩ 1), ι_mem_evenOdd_one _ _, ?_⟩
  rw [ι_sq_scalar]
  simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

end TenfoldWaySide
