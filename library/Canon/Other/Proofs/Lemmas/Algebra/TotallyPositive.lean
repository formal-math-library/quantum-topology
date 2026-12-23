import Canon.Other.Proofs.Category.Fusion.TotallyPositive
import Mathlib.Analysis.Complex.Order
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Eigenvalues of positive definite integer matrices

In a field of characteristic zero an eigenvalue of a matrix `Nᵀ * N`, for an injective integer
matrix `N`, is an algebraic integer all whose conjugates are positive real numbers.
-/

namespace Canon

open Matrix Polynomial
open scoped ComplexOrder

variable {k : Type*} [Field k] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  (N : Matrix m n ℤ) {μ : k} {d : n → k}

/-- An eigenvalue of an integer matrix is a root of its characteristic polynomial. -/
theorem aeval_charpoly_eq_zero_of_mulVec_eq_smul (M : Matrix n n ℤ) (hd : d ≠ 0)
    (hμ : M.map (Int.castRingHom k) *ᵥ d = μ • d) : aeval μ M.charpoly = 0 := by
  rw [aeval_def, ← eval_map, algebraMap_int_eq, ← charpoly_map, eval_charpoly]
  refine exists_mulVec_eq_zero_iff.1 ⟨d, hd, ?_⟩
  rw [sub_mulVec, hμ, scalar_apply]
  ext i
  simp

/-- An eigenvalue of `Nᵀ * N` is totally positive if the integer matrix `N` is injective on
complex vectors. -/
theorem isTotallyPositive_of_mulVec_eq_smul [CharZero k]
    (hN : Function.Injective (N.map (Int.castRingHom ℂ)).mulVec) (hd : d ≠ 0)
    (hμ : (Nᵀ * N).map (Int.castRingHom k) *ᵥ d = μ • d) : IsTotallyPositive μ := by
  have hroot := aeval_charpoly_eq_zero_of_mulVec_eq_smul _ hd hμ
  set P := (Nᵀ * N).charpoly.map (algebraMap ℤ ℚ) with hP
  have hPμ : aeval μ P = 0 := by rw [hP, aeval_map_algebraMap, hroot]
  refine ⟨⟨P, ((charpoly_monic _).map _).ne_zero, hPμ⟩, fun w hw => ?_⟩
  have hPw : aeval w P = 0 := by
    obtain ⟨q, hq⟩ := minpoly.dvd ℚ μ hPμ
    rw [hq, map_mul, hw, zero_mul]
  rw [hP, aeval_map_algebraMap, aeval_def, ← eval_map, algebraMap_int_eq,
    ← charpoly_map, eval_charpoly] at hPw
  obtain ⟨v, hv, hvw⟩ := exists_mulVec_eq_zero_iff.2 hPw
  set A := N.map (Int.castRingHom ℂ) with hA
  have hM : (Nᵀ * N).map (Int.castRingHom ℂ) = Aᴴ * A := by
    rw [Matrix.map_mul, hA]
    congr 1
    ext i j
    simp
  have hAv : (Aᴴ * A) *ᵥ v = w • v := by
    rw [sub_mulVec, hM, sub_eq_zero] at hvw
    rw [← hvw, scalar_apply]
    ext i
    simp [mulVec_diagonal]
  have key : w * (star v ⬝ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← hAv, ← mulVec_mulVec, dotProduct_mulVec,
      ← star_mulVec]
  have hAv0 : A *ᵥ v ≠ 0 := fun h => hv (hN (by rw [h, mulVec_zero]))
  have hb := dotProduct_star_self_pos_iff.2 hAv0
  have ha := dotProduct_star_self_pos_iff.2 hv
  have hw0 : 0 < w := by
    rw [(eq_div_iff ha.ne').2 key]
    exact div_pos hb ha
  exact ⟨(Complex.pos_iff.1 hw0).2.symm, (Complex.pos_iff.1 hw0).1⟩

end Canon
