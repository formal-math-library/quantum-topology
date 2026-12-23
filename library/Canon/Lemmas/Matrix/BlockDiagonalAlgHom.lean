/-
The block diagonal homomorphism of a family of algebra homomorphisms into matrices.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Basic

/-!
# Block diagonal sums of matrix representations

* `Matrix.blockDiagonalAlgHom`: the block diagonal sum of a finite family of algebra
  homomorphisms into square matrices.
-/

namespace Matrix

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] {o : Type*} [Fintype o]
  [DecidableEq o] {β : o → Type*} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]

/-- The block diagonal sum of a finite family of algebra homomorphisms into square matrices. -/
def blockDiagonalAlgHom (f : ∀ j, A →ₐ[R] Matrix (β j) (β j) R) :
    A →ₐ[R] Matrix (Σ j, β j) (Σ j, β j) R :=
  { (Matrix.blockDiagonal'RingHom β R).comp (RingHom.pi fun j => (f j : A →+* Matrix (β j) (β j) R))
    with
    commutes' := fun r => by
      show Matrix.blockDiagonal' (fun j => f j (algebraMap R A r)) = _
      simp only [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      rw [Matrix.blockDiagonal'_diagonal]
      rfl }

/-- The value of the block diagonal sum. -/
theorem blockDiagonalAlgHom_apply (f : ∀ j, A →ₐ[R] Matrix (β j) (β j) R) (a : A) :
    blockDiagonalAlgHom f a = Matrix.blockDiagonal' fun j => f j a :=
  rfl

end Matrix
