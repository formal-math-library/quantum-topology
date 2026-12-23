import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Determinants `det (I + T (I - D))` over one or two indices

The entries of a matrix `I + T (I - D)` with `D` diagonal, and its determinant when the index
type has one or two elements. These serve to compute the determinant of formula (21) of
Bar-Natan and Dancso for diagrams with one or two crossings, whatever the index type is.
-/

namespace WKnot

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The entries of `I + T (I - D)` for a diagonal matrix `D`. -/
theorem one_add_mul_one_sub_diagonal_apply (T : Matrix n n R) (d : n → R) (a b : n) :
    (1 + T * (1 - Matrix.diagonal d)) a b = (1 : Matrix n n R) a b + T a b * (1 - d b) := by
  rw [Matrix.add_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_diagonal]
  ring

/-- The determinant of `I + T (I - D)` over a single index. -/
theorem det_one_add_mul_of_forall_eq (T : Matrix n n R) (d : n → R) (a : n) (h : ∀ c, c = a) :
    (1 + T * (1 - Matrix.diagonal d)).det = 1 + T a a * (1 - d a) := by
  have : Subsingleton n := ⟨fun x y => (h x).trans (h y).symm⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ a, one_add_mul_one_sub_diagonal_apply,
    Matrix.one_apply_eq]

/-- The determinant of `I + T (I - D)` over two indices. -/
theorem det_one_add_mul_of_forall_eq_or (T : Matrix n n R) (d : n → R) {a b : n} (hab : a ≠ b)
    (h : ∀ c, c = a ∨ c = b) :
    (1 + T * (1 - Matrix.diagonal d)).det =
      (1 + T a a * (1 - d a)) * (1 + T b b * (1 - d b)) -
        T a b * (1 - d b) * (T b a * (1 - d a)) := by
  let e : Fin 2 ≃ n :=
    { toFun := ![a, b]
      invFun := fun c => if c = a then 0 else 1
      left_inv := fun i => by
        fin_cases i
        · simp
        · simp [hab.symm]
      right_inv := fun c => by
        rcases h c with rfl | rfl
        · simp
        · simp [hab.symm] }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  have h0 : e 0 = a := rfl
  have h1 : e 1 = b := rfl
  simp only [Matrix.submatrix_apply, h0, h1, one_add_mul_one_sub_diagonal_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne hab, Matrix.one_apply_ne hab.symm, zero_add]

end WKnot
