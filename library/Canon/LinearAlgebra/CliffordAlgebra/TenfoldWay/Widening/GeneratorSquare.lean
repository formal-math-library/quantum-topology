import Canon.LinearAlgebra.CliffordAlgebra.TenfoldWay

open CliffordAlgebra TenfoldWay

namespace TenfoldWaySide

theorem complexDivisionAlgebra_one_generator_sq :
    (ι _ (Pi.single ⟨0, by decide⟩ 1) : (ComplexDivisionAlgebra 1).carrier) *
      ι _ (Pi.single ⟨0, by decide⟩ 1) = -1 := by
  rw [ι_sq_scalar]
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_neg, map_one]

end TenfoldWaySide
