/-
Schur functions and lengths of the diagrams with at most two cells.
-/
import Canon.SymmetricFunction.Schur
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The smallest diagrams

Row and column lengths and Schur functions of the diagrams with at most two cells.
-/

namespace SymmetricFunction.SmallDiagrams

open YoungDiagram MvPolynomial

/-- A row length is determined by the cells of its row. -/
theorem rowLen_eq {μ : YoungDiagram} {i k : ℕ} (H : ∀ j, (i, j) ∈ μ ↔ j < k) : μ.rowLen i = k :=
  eq_of_forall_lt_iff fun j => by rw [← mem_iff_lt_rowLen, H]

/-- A column length is determined by the cells of its column. -/
theorem colLen_eq {μ : YoungDiagram} {j k : ℕ} (H : ∀ i, (i, j) ∈ μ ↔ i < k) : μ.colLen j = k :=
  eq_of_forall_lt_iff fun i => by rw [← mem_iff_lt_colLen, H]

variable (R : Type*) [CommRing R]

/-- The Schur function of the empty diagram is `1`. -/
theorem schur_bot : schur R (⊥ : YoungDiagram) = 1 := by
  have : IsEmpty (Fin ((⊥ : YoungDiagram).colLen 0)) := by
    rw [colLen_eq (k := 0) fun i => by simp]
    infer_instance
  exact Matrix.det_isEmpty

/-- A diagram of one row of `n + 1` cells has the Schur function `h_(n+1)`. -/
theorem schur_row_eq_X {μ : YoungDiagram} {n : ℕ} (hc : μ.colLen 0 = 1) (hr : μ.rowLen 0 = n + 1) :
    schur R μ = X n := by
  rw [schur, ← Matrix.det_submatrix_equiv_self (finCongr hc.symm), Matrix.det_fin_one]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, complete, finCongr_apply, Fin.val_cast,
    Fin.val_zero, hr]
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1

end SymmetricFunction.SmallDiagrams
