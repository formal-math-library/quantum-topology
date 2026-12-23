import Canon.Lemmas.SharedLemmas.Bridges.GoodSpan
import Canon.QuantumGroup.Woronowicz.Witnesses.UnitaryEntries

/-!
# Brown's algebra separates the good span from the matrix coefficients

The matrix of generators of Brown's algebra is an irreducible unitary corepresentation whose
conjugate is not invertible, so the good span is smaller than the span of the matrix coefficients.
-/

open Matrix QuantumHaar CompactMatrixQuantumGroup UnitaryEntries

namespace SharedLemmas

/-- The matrix of generators of Brown's algebra is irreducible. -/
theorem isIrreducibleMatrix_u : IsIrreducibleMatrix UnitaryEntries.u := by
  refine ⟨two_pos, fun T hT => ⟨T 0 0, ?_⟩⟩
  have key : ∀ w ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ), T * w = w * T := fun w hw => by
    obtain ⟨φ, hφ⟩ := exists_hom w hw
    have h := map_mem_intertwiners φ.toAlgHom (v := UnitaryEntries.u) (w := UnitaryEntries.u) hT
    rwa [show UnitaryEntries.u.map φ.toAlgHom = w from Matrix.ext hφ] at h
  have h₁ := key !![0, 1; 1, 0] (by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply])
  have h₂ := key !![1, 0; 0, -1] (by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply])
  have h00 : T 0 0 = T 1 1 := by simpa [Matrix.mul_apply] using congrFun (congrFun h₁ 0) 1
  have h01 : T 0 1 = 0 := neg_eq_self.1 (by
    simpa [Matrix.mul_apply] using congrFun (congrFun h₂ 0) 1)
  have h10 : T 1 0 = 0 := self_eq_neg.1 (by
    simpa [Matrix.mul_apply] using congrFun (congrFun h₂ 1) 0)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10]

/-- In Brown's algebra the good span is not the span of the matrix coefficients. -/
theorem goodSpan_ne_matrixCoefficients : goodSpan comul ≠ matrixCoefficients comul := fun h => by
  have hu := (goodSpan_eq_matrixCoefficients_iff.1 h 2 UnitaryEntries.u ⟨u_mem_unitary, comul_u⟩
    isIrreducibleMatrix_u).star
  rw [show star (UnitaryEntries.u.map star) = UnitaryEntries.uᵀ from
    Matrix.ext fun i j => star_star _] at hu
  exact not_isUnit_transpose hu

end SharedLemmas
