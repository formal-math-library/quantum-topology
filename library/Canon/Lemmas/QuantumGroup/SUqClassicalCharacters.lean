import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Canon.QuantumGroup.SUq

/-!
# Two characters of `SU_q(2)` at `q = 1`

The matrices `!![0, -1; 1, 0]` and `!![i, 0; 0, -i]` of `SU(2)` give characters of `C(SU(2))`,
which show that its comultiplication is not cocommutative.
-/

noncomputable section

namespace CompactMatrixQuantumGroup.SUqClassical

open scoped TensorProduct CStarAlgebra

/-- The quantum group at `q = 1`. -/
abbrev G : CompactMatrixQuantumGroup.{0} 2 := SUq 1 one_ne_zero

/-- A unitary matrix of the shape of the fundamental one satisfies the relations at `q = 1`. -/
theorem spec_of_twoByTwo (a c : ℂ)
    (h : SUq.twoByTwo 1 a c ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    ∀ r ∈ SUq.relations 1, FreeStarAlgebra.eval ![a, c] r = 0 :=
  (SUq.eval_relations_iff 1 ![a, c]).2 h

/-- The values `0, 1` satisfy the relations at `q = 1`. -/
theorem flip_spec : ∀ r ∈ SUq.relations 1, FreeStarAlgebra.eval ![(0 : ℂ), 1] r = 0 := by
  refine spec_of_twoByTwo 0 1 (Unitary.mem_iff.2 ⟨?_, ?_⟩) <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SUq.twoByTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

/-- The values `i, 0` satisfy the relations at `q = 1`. -/
theorem torus_spec : ∀ r ∈ SUq.relations 1, FreeStarAlgebra.eval ![Complex.I, 0] r = 0 := by
  refine spec_of_twoByTwo Complex.I 0 (Unitary.mem_iff.2 ⟨?_, ?_⟩) <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SUq.twoByTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

/-- The character of the matrix `!![0, -1; 1, 0]`. -/
def flipChar : G.carrier →⋆ₐ[ℂ] ℂ := UniversalCStarAlgebra.lift _ _ flip_spec

/-- The character of the matrix `!![i, 0; 0, -i]`. -/
def torusChar : G.carrier →⋆ₐ[ℂ] ℂ := UniversalCStarAlgebra.lift _ _ torus_spec

/-- The first character sends `α` to `0`. -/
theorem flipChar_alpha : flipChar (G.fund 0 0) = 0 :=
  UniversalCStarAlgebra.lift_gen _ _ flip_spec 0

/-- The first character sends `γ` to `1`. -/
theorem flipChar_gamma : flipChar (G.fund 1 0) = 1 :=
  UniversalCStarAlgebra.lift_gen _ _ flip_spec 1

/-- The second character sends `α` to `i`. -/
theorem torusChar_alpha : torusChar (G.fund 0 0) = Complex.I :=
  UniversalCStarAlgebra.lift_gen _ _ torus_spec 0

/-- The second character sends `γ` to `0`. -/
theorem torusChar_gamma : torusChar (G.fund 1 0) = 0 :=
  UniversalCStarAlgebra.lift_gen _ _ torus_spec 1

/-- The lower right generator is `α*`. -/
theorem fund_one_one : G.fund 1 1 = star (G.fund 0 0) := rfl

/-- The upper right generator is `-γ*` at `q = 1`. -/
theorem fund_zero_one : G.fund 0 1 = -(((1 : ℝ) : ℂ) • star (G.fund 1 0)) := rfl

/-- The values of a tensor at two characters. -/
def pairEval (χ ψ : G.carrier →⋆ₐ[ℂ] ℂ) : G.carrier ⊗[ℂ] G.carrier →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
    TensorProduct.map χ.toAlgHom.toLinearMap ψ.toAlgHom.toLinearMap

/-- The value of `a ⊗ b` at two characters is the product of their values. -/
theorem pairEval_tmul (χ ψ : G.carrier →⋆ₐ[ℂ] ℂ) (a b : G.carrier) :
    pairEval χ ψ (a ⊗ₜ b) = χ a * ψ b := by
  simp [pairEval]

/-- The two orders of the legs differ on `γ`. -/
theorem comul_ne_opposite :
    G.comul (G.fund 1 0) ≠ ∑ k, CStarMinTensor.tmul (G.fund k 0) (G.fund 1 k) := by
  intro h
  rw [G.comul_fund] at h
  simp only [CStarMinTensor.tmul, ← map_sum] at h
  have h' := congrArg (pairEval flipChar torusChar) (CStarMinTensor.ofAlgTensor_injective h)
  simp [pairEval_tmul, Fin.sum_univ_two, flipChar_alpha, flipChar_gamma, torusChar_alpha,
    torusChar_gamma, fund_one_one, map_star] at h'
  simp [Complex.ext_iff] at h'
  norm_num at h'

end CompactMatrixQuantumGroup.SUqClassical

end
