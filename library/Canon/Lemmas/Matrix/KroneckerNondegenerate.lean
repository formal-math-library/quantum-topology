/-
Non-degeneracy of reindexed matrices and of Kronecker products.
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Non-degeneracy of reindexed matrices and of Kronecker products

For square matrices over a field with finite index sets:

* `Matrix.nondegenerate_submatrix_equiv_iff`: reindexing the rows and the columns along a
  bijection does not affect non-degeneracy;
* `Matrix.nondegenerate_iff_of_apply_eq_mul`: a matrix whose index set is a product `α × β`,
  through a bijection, and whose entries are the products `A a a' * B b b'` (the Kronecker
  product of `A` and `B`) is non-degenerate if and only if `A` and `B` are, provided the index
  sets are not empty.
-/

namespace Matrix

variable {α β γ k : Type*} [Field k] [Finite α] [Finite β] [Finite γ]

/-- Reindexing the rows and the columns of a square matrix along a bijection does not affect
non-degeneracy. -/
theorem nondegenerate_submatrix_equiv_iff (e : α ≃ β) (M : Matrix β β k) :
    (M.submatrix e e).Nondegenerate ↔ M.Nondegenerate := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [nondegenerate_iff_det_ne_zero, nondegenerate_iff_det_ne_zero, det_submatrix_equiv_self]

/-- A square matrix whose index set is a product `α × β`, through a bijection `e`, and whose
entries are the products `A a a' * B b b'` is the Kronecker product of `A` and `B`. Over a
field, and for non-empty index sets, it is non-degenerate exactly when `A` and `B` are. -/
theorem nondegenerate_iff_of_apply_eq_mul [Nonempty α] [Nonempty β] (e : α × β ≃ γ)
    (M : Matrix γ γ k) (A : Matrix α α k) (B : Matrix β β k)
    (hM : ∀ a b a' b', M (e (a, b)) (e (a', b')) = A a a' * B b b') :
    M.Nondegenerate ↔ A.Nondegenerate ∧ B.Nondegenerate := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite γ
  have hMe : M = Matrix.reindex e e (Matrix.kroneckerMap (· * ·) A B) := by
    ext c c'
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective c
    obtain ⟨⟨a', b'⟩, rfl⟩ := e.surjective c'
    simp [hM]
  rw [nondegenerate_iff_det_ne_zero, nondegenerate_iff_det_ne_zero, nondegenerate_iff_det_ne_zero,
    hMe, Matrix.det_reindex_self, Matrix.det_kronecker]
  have hα : Fintype.card α ≠ 0 := Fintype.card_ne_zero
  have hβ : Fintype.card β ≠ 0 := Fintype.card_ne_zero
  simp [mul_eq_zero, pow_eq_zero_iff, hα, hβ, not_or]

end Matrix
