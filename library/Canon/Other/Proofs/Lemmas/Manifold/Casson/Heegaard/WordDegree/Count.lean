import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Choices of one occurrence in each row

A matrix whose entries are sums over occurrences of signs has, as determinant, the sum over the
choices of one occurrence in each row of the determinants of the one-hot matrices of the choices;
those of the choices with repeated columns vanish and the others are signs.

## Main results

* `Canon.CassonHeegaard.sum_det_choiceMatrix`
* `Canon.CassonHeegaard.det_choiceMatrix_of_not_injective`,
  `Canon.CassonHeegaard.det_choiceMatrix_sq`
* `Canon.CassonHeegaard.sign_det_kronecker_one`
-/

namespace Canon.CassonHeegaard

open Matrix

variable {ι : Type*} [DecidableEq ι] {n : ι → ℕ} (v : ∀ i, Fin (n i) → ι)
  (e : ∀ i, Fin (n i) → ℤ)

/-- The signed one-hot matrix of a choice of an occurrence in each row. -/
def choiceMatrix (c : ∀ i, Fin (n i)) : Matrix ι ι ℤ :=
  Matrix.of fun i => e i (c i) • Pi.single (v i (c i)) 1

variable [Fintype ι]

theorem sum_det_choiceMatrix :
    ∑ c : ∀ i, Fin (n i), (choiceMatrix v e c).det =
      (Matrix.of fun i j => ∑ k, if v i k = j then e i k else 0).det := by
  have h := (Matrix.detRowAlternating : (ι → ℤ) [⋀^ι]→ₗ[ℤ] ℤ).toMultilinearMap.map_sum
    fun (i : ι) (k : Fin (n i)) => e i k • Pi.single (v i k) (1 : ℤ)
  refine h.symm.trans (congrArg (detRowAlternating : (ι → ℤ) [⋀^ι]→ₗ[ℤ] ℤ) ?_)
  funext i j
  simp [Finset.sum_apply, Pi.single_apply, eq_comm]

theorem det_choiceMatrix (c : ∀ i, Fin (n i)) :
    (choiceMatrix v e c).det =
      (∏ i, e i (c i)) * (Matrix.of fun i => Pi.single (v i (c i)) (1 : ℤ)).det := by
  rw [choiceMatrix, ← det_mul_column]
  rfl

/-- A choice with a repeated column counts zero. -/
theorem det_choiceMatrix_of_not_injective {c : ∀ i, Fin (n i)}
    (h : ¬Function.Injective fun i => v i (c i)) : (choiceMatrix v e c).det = 0 := by
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 h
  rw [det_choiceMatrix, det_zero_of_row_eq hne (congrArg (fun s => Pi.single s (1 : ℤ)) hab),
    mul_zero]

/-- A choice without repeated columns counts a sign. -/
theorem det_choiceMatrix_sq (he : ∀ i k, e i k * e i k = 1) {c : ∀ i, Fin (n i)}
    (h : Function.Injective fun i => v i (c i)) :
    (choiceMatrix v e c).det * (choiceMatrix v e c).det = 1 := by
  set P := Matrix.of fun i => Pi.single (v i (c i)) (1 : ℤ) with hP
  have hPP : P * Pᵀ = 1 := by
    ext i j
    simp [hP, Matrix.mul_apply, Pi.single_apply, Matrix.one_apply, h.eq_iff, eq_comm]
  have hd : P.det * P.det = 1 := by
    have := congrArg Matrix.det hPP
    rwa [det_mul, det_transpose, det_one] at this
  rw [det_choiceMatrix, ← hP, mul_mul_mul_comm, hd, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun i _ => he i (c i), one_mul]

/-- Blowing a matrix up by identity blocks of odd size keeps the sign of its determinant. -/
theorem sign_det_kronecker_one (A : Matrix ι ι ℤ) :
    (SignType.sign ((Matrix.of fun (p q : ι × Fin 3) =>
      if p.2 = q.2 then (A p.1 q.1 : ℝ) else 0).det) : ℤ) = (SignType.sign A.det : ℤ) := by
  have e : (Matrix.of fun (p q : ι × Fin 3) => if p.2 = q.2 then (A p.1 q.1 : ℝ) else 0) =
      kroneckerMap (· * ·) (A.map (Int.castRingHom ℝ)) (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext p q
    simp [Matrix.one_apply]
  rw [e, det_kronecker, det_one, one_pow, mul_one, Fintype.card_fin, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, eq_intCast, sign_pow]
  rcases lt_trichotomy A.det 0 with hA | hA | hA <;> simp [hA]

end Canon.CassonHeegaard
