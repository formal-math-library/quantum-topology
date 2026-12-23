import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrices over a super vector space

Let `ι` index a basis of a free module and let `ε : ι → ZMod 2` give the degree of each basis
vector.  The matrix algebra `Matrix ι ι R` is then a superalgebra: the matrix unit at `(a, b)` has
degree `ε a + ε b`.  For `ι = m ⊕ n` with `ε = 0` on `m` and `ε = 1` on `n` the even matrices are
the block diagonal ones and the odd matrices are the block antidiagonal ones.

## Main definitions

* `Matrix.parityPart ε i`: the matrices of degree `i`.
* `Matrix.supertrace ε`: the supertrace, the trace over the even indices minus the trace over
  the odd indices.
-/

open scoped BigOperators

namespace Matrix

variable {R : Type*} {ι : Type*} [CommRing R]

/-- The matrices of degree `i` for the degrees `ε` of the basis vectors: those whose entry at
`(a, b)` vanishes unless `ε a + ε b = i`. -/
def parityPart (ε : ι → ZMod 2) (i : ZMod 2) : Submodule R (Matrix ι ι R) where
  carrier := {M | ∀ a b : ι, ε a + ε b ≠ i → M a b = 0}
  add_mem' := fun hM hN a b hab => by simp [hM a b hab, hN a b hab]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c M hM a b hab => by simp [hM a b hab]

/-- The **supertrace** of a square matrix over a super vector space whose basis vectors have
degrees `ε`: the sum of the diagonal entries at even indices minus the sum of the diagonal entries
at odd indices.

See more: cdm-vassiliev-book p.470
Convention: sTr is the trace of the even-even block minus the trace of the odd-odd block (the standard supertrace). -/
def supertrace [Fintype ι] (ε : ι → ZMod 2) : Matrix ι ι R →ₗ[R] R :=
  ∑ a : ι, (-1 : R) ^ (ε a).val • Matrix.entryLinearMap R R a a

end Matrix
