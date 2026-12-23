/-
The torsion of the Koszul complex of three elements of a field.
-/
import Canon.Lemmas.Torsion.ThreeTerm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The Koszul complex of three elements

For `a = (a₀, a₁, a₂)` the complex `F → F³ → F³ → F` whose differentials send `e_j` to `a_j`, the
basis `e₁₂, e₀₂, e₀₁` of the chains of degree `2` to `a₁ e₂ - a₂ e₁`, `a₀ e₂ - a₂ e₀`,
`a₀ e₁ - a₁ e₀`, and the generator of degree `3` to `a₀ e₁₂ - a₁ e₀₂ + a₂ e₀₁`, is acyclic exactly
when `a ≠ 0`, and its torsion in these bases is then `-1`, whatever `a` is.

## Main results

* `Torsion.acyclicTorsion_koszulMatrix`: the torsion is `-1` for `a ≠ 0`.
* `Torsion.acyclicTorsion_koszulMatrix_zero`: it is `0` for `a = 0`.
-/

open CategoryTheory

namespace Torsion

universe u

variable {F : Type u} [Field F] (a : Fin 3 → F)

/-- The ranks `1, 3, 3, 1` of the Koszul complex of three elements. -/
def koszulRank : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => 1
  | _ => 0

/-- The matrices of the Koszul complex of `a`, for the basis `e₁₂, e₀₂, e₀₁` in degree `2`. -/
def koszulMatrix : ∀ i, Matrix (Fin (koszulRank i)) (Fin (koszulRank (i + 1))) F
  | 0 => Matrix.of fun _ j => a j
  | 1 => !![0, -a 2, -a 1; -a 2, 0, a 0; a 1, a 0, 0]
  | 2 => Matrix.of fun j _ => (![a 0, -a 1, a 2] : Fin 3 → F) j
  | (_ + 3) => 0

/-- The Koszul matrices form a complex. -/
theorem koszulMatrix_mul : ∀ i, koszulMatrix a i * koszulMatrix a (i + 1) = 0
  | 0 => by
    show (Matrix.of fun (_ : Fin 1) (j : Fin 3) => a j) *
      !![0, -a 2, -a 1; -a 2, 0, a 0; a 1, a 0, 0] = 0
    ext i j
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  | 1 => by
    show !![0, -a 2, -a 1; -a 2, 0, a 0; a 1, a 0, 0] *
      (Matrix.of fun (j : Fin 3) (_ : Fin 1) => (![a 0, -a 1, a 2] : Fin 3 → F) j) = 0
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  | (_ + 2) => Matrix.mul_zero _

/-- **The torsion of the Koszul complex** of `a ≠ 0` is `-1`. -/
theorem acyclicTorsion_koszulMatrix (ha : a ≠ 0) :
    acyclicTorsion (matrixComplex (koszulMatrix a) (koszulMatrix_mul a))
      (matrixBasis _ (koszulMatrix_mul a) fun _ => Equiv.refl _) = -1 := by
  have hN : ∀ i, 3 < i → koszulRank i = 0 := fun i hi => by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 4 := ⟨i - 4, by omega⟩
    rfl
  have hsurj : Function.Surjective (koszulMatrix a 0).mulVec := by
    intro x
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
    refine ⟨Pi.single (M := fun _ : Fin 3 => F) j (x (0 : Fin 1) / a j), funext fun i => ?_⟩
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    show ∑ k : Fin 3, a k * Pi.single (M := fun _ : Fin 3 => F) j (x (0 : Fin 1) / a j) k =
      x (0 : Fin 1)
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp), Pi.single_eq_same,
      mul_div_cancel₀ _ hj]
  have hinj : Function.Injective (koszulMatrix a 2).mulVec := by
    intro x y h
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
    funext i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hk : ∀ k : Fin 3,
        (![a 0, -a 1, a 2] : Fin 3 → F) k * x (0 : Fin 1) =
          (![a 0, -a 1, a 2] : Fin 3 → F) k * y (0 : Fin 1) :=
      fun k => by
        have e : ∀ z : Fin 1 → F, (koszulMatrix a 2).mulVec z k =
            (![a 0, -a 1, a 2] : Fin 3 → F) k * z (0 : Fin 1) := fun z => by
          show ∑ i : Fin 1, (![a 0, -a 1, a 2] : Fin 3 → F) k * z i = _
          exact Fin.sum_univ_one _
        exact ((e x).symm.trans (congrFun h k)).trans (e y)
    refine mul_left_cancel₀ (a := (![a 0, -a 1, a 2] : Fin 3 → F) j) ?_ (hk j)
    fin_cases j <;> simpa using hj
  have key := fun (s₁ : Fin (koszulRank 0) → Fin (koszulRank 1))
      (s₂ : Fin 2 → Fin (koszulRank 2)) =>
    acyclicTorsion_matrixComplex_mul_det_mul_det (koszulMatrix a) (koszulMatrix_mul a) hN
      (r := 2) rfl rfl hsurj hinj s₁ s₂
  generalize acyclicTorsion (matrixComplex (koszulMatrix a) (koszulMatrix_mul a))
    (matrixBasis _ (koszulMatrix_mul a) fun _ => Equiv.refl _) = τ at key ⊢
  have key' : ∀ (s₁ : Fin 1 → Fin 3) (s₂ : Fin 2 → Fin 3),
      τ * ((Matrix.of fun (_ : Fin 1) (j : Fin 3) => a j).submatrix id s₁).det *
          (appendSingleMatrix (p := 1) (q := 2) (n := 3) rfl
            (fun _ i => (![a 0, -a 1, a 2] : Fin 3 → F) i) s₂).det =
        (appendSingleMatrix (p := 2) (q := 1) (n := 3) rfl
          (fun b i => !![0, -a 2, -a 1; -a 2, 0, a 0; a 1, a 0, 0] i (s₂ b)) s₁).det := key
  -- the complementary minors on the pivot `j`
  have h0 : a 0 ≠ 0 → τ = -1 := fun h => by
    have e : τ * a 0 * a 0 = -(a 0 * a 0) := by
      simpa [appendSingleMatrix, Matrix.det_fin_three, Fin.addCases]
        using key' (![(0 : Fin 3)] : Fin 1 → Fin 3) (![(1 : Fin 3), 2] : Fin 2 → Fin 3)
    refine mul_right_cancel₀ (mul_ne_zero h h) ?_
    linear_combination e
  have h1 : a 1 ≠ 0 → τ = -1 := fun h => by
    have e : τ * a 1 * a 1 = -(a 1 * a 1) := by
      simpa [appendSingleMatrix, Matrix.det_fin_three, Fin.addCases]
        using key' (![(1 : Fin 3)] : Fin 1 → Fin 3) (![(0 : Fin 3), 2] : Fin 2 → Fin 3)
    refine mul_right_cancel₀ (mul_ne_zero h h) ?_
    linear_combination e
  have h2 : a 2 ≠ 0 → τ = -1 := fun h => by
    have e : τ * a 2 * a 2 = -(a 2 * a 2) := by
      simpa [appendSingleMatrix, Matrix.det_fin_three, Fin.addCases]
        using key' (![(2 : Fin 3)] : Fin 1 → Fin 3) (![(0 : Fin 3), 1] : Fin 2 → Fin 3)
    refine mul_right_cancel₀ (mul_ne_zero h h) ?_
    linear_combination e
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
  fin_cases j
  exacts [h0 hj, h1 hj, h2 hj]

/-- The Koszul matrices of `0` vanish. -/
theorem koszulMatrix_zero : ∀ i, koszulMatrix (0 : Fin 3 → F) i = 0
  | 0 => rfl
  | 1 => by
    show !![(0 : F), -0, -0; -0, 0, 0; 0, 0, 0] = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | 2 => by
    show (Matrix.of fun (i : Fin 3) (_ : Fin 1) => (![0, -0, 0] : Fin 3 → F) i) = 0
    ext i j
    fin_cases i <;> simp
  | _ + 3 => rfl

/-- The Koszul complex of `0` is not acyclic: its torsion is `0`. -/
theorem acyclicTorsion_koszulMatrix_zero :
    acyclicTorsion (matrixComplex (koszulMatrix (0 : Fin 3 → F)) (koszulMatrix_mul 0))
      (matrixBasis _ (koszulMatrix_mul 0) fun _ => Equiv.refl _) = 0 := by
  refine acyclicTorsion_of_not_acyclic _
    (not_acyclic_matrixComplex_of_vecMul_eq_zero _ _ (fun _ => 1) (fun h => ?_) ?_)
  · exact one_ne_zero (congrFun h (0 : Fin 1))
  · funext j
    show ∑ _k : Fin 1, (1 : F) * 0 = 0
    simp

end Torsion
