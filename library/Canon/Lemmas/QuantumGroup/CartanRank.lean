/-
Ranks of the Cartan matrices of the example Cartan data.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Ranks of some Cartan matrices

The ranks, over the complex numbers, of the Cartan matrices of the example Cartan data
`CartanDatum.typeA 1`, `CartanDatum.typeB2` and `CartanDatum.affineA1`.  They are used to
compute the dimension of realizations of these matrices.
-/

namespace QuantumGroup

namespace CartanDatum

/-- The Cartan matrix of type `A₁`, read over the complex numbers, has rank `1`. -/
theorem rank_typeA_one : ((typeA 1).cartan.map (Int.cast : ℤ → ℂ)).rank = 1 := by
  have h : ((typeA 1).cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    simp [typeA, ofSymm, CartanMatrix.A, Matrix.det_unique]
  simpa using Matrix.rank_of_det_ne_zero h

/-- The Cartan matrix of type `B₂`, read over the complex numbers, has rank `2`. -/
theorem rank_typeB2 : (typeB2.cartan.map (Int.cast : ℤ → ℂ)).rank = 2 := by
  have h : (typeB2.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    simp [typeB2, CartanMatrix.B, Matrix.det_fin_two]
    norm_num
  simpa using Matrix.rank_of_det_ne_zero h

/-- The affine Cartan matrix `A₁⁽¹⁾`, read over the complex numbers, has rank `1`. -/
theorem rank_affineA1 : (affineA1.cartan.map (Int.cast : ℤ → ℂ)).rank = 1 := by
  apply le_antisymm
  · have h : affineA1.cartan.map (Int.cast : ℤ → ℂ) =
        Matrix.vecMulVec ![(1 : ℂ), -1] ![2, -2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [affineA1, ofSymm, Matrix.vecMulVec]
    rw [h]
    exact Matrix.rank_vecMulVec_le _ _
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hbot : LinearMap.range (affineA1.cartan.map (Int.cast : ℤ → ℂ)).mulVecLin = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      exact h0
    have hmem : (affineA1.cartan.map (Int.cast : ℤ → ℂ)).mulVecLin ![1, 0] ∈
        LinearMap.range (affineA1.cartan.map (Int.cast : ℤ → ℂ)).mulVecLin :=
      LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    have := congrFun hmem 0
    simp [affineA1, ofSymm, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this

end CartanDatum

end QuantumGroup
