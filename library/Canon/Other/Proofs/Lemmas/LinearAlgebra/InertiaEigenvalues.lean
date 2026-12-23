import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Indices of inertia and eigenvalues

The form of a symmetric real matrix is a sum of squares weighted by its eigenvalues, so its
indices of inertia are the numbers of positive and of negative eigenvalues.
-/

open Matrix

namespace Canon

/-- The form of a symmetric real matrix is the sum of squares weighted by its eigenvalues. -/
theorem equivalent_weightedSumSquares_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    QuadraticMap.Equivalent A.toQuadraticForm'
      (QuadraticMap.weightedSumSquares ℝ hA.eigenvalues) := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  have h1 : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have h2 : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  refine ⟨⟨Matrix.toLin'OfInv h2 h1, fun x => ?_⟩⟩
  have hst : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U] using hA.spectral_theorem
  have hU : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQ : A.toQuadraticForm' x = x ⬝ᵥ A *ᵥ x := by
    simp [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply']
  rw [hQ]
  conv_rhs => rw [hst]
  change QuadraticMap.weightedSumSquares ℝ hA.eigenvalues (star U *ᵥ x) = _
  rw [hU, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp [QuadraticMap.weightedSumSquares_apply, dotProduct, Matrix.mulVec_diagonal, mul_left_comm]

/-- The positive index of inertia of a symmetric real matrix counts its positive eigenvalues, the
negative index the negative ones. -/
theorem sigPos_sigNeg_eq_ncard_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    sigPos A.toQuadraticForm' = {i | 0 < hA.eigenvalues i}.ncard ∧
      sigNeg A.toQuadraticForm' = {i | hA.eigenvalues i < 0}.ncard :=
  ⟨(equivalent_weightedSumSquares_eigenvalues hA).sigPos_eq.trans
      QuadraticForm.sigPos_weightedSumSquares,
    (equivalent_weightedSumSquares_eigenvalues hA).sigNeg_eq.trans
      QuadraticForm.sigNeg_weightedSumSquares⟩

end Canon
