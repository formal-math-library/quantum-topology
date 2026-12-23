import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.Order.Ring.Int

/-!
# Cartan matrices

A Cartan matrix in the sense used for Kac–Moody algebras and their categorifications: an integer
square matrix over an arbitrary index type with diagonal entries `2`, nonpositive off-diagonal
entries, and a symmetric pattern of zeros.  No finiteness of the index type, no symmetrizability
and no positivity of the matrix is part of the notion.
-/

namespace Matrix

/-- An integer square matrix `C = (a i j)` indexed by a type `I` is a *Cartan matrix* when
`a i i = 2` for every `i`, `a i j ≤ 0` whenever `i ≠ j`, and `a i j = 0` exactly when
`a j i = 0`.  The index type may be infinite, and the matrix need not be symmetrizable nor
positive definite.

See more: rouquier-2-kac-moody p.27
See more: rouquier-2-kac-moody p.27 -/
structure IsCartanMatrix {I : Type*} (C : Matrix I I ℤ) : Prop where
  /-- Every diagonal entry equals `2`. -/
  diag : ∀ i, C i i = 2
  /-- Every entry off the diagonal is nonpositive. -/
  nonpos : ∀ i j, i ≠ j → C i j ≤ 0
  /-- An entry is zero exactly when its mirror image across the diagonal is zero. -/
  eq_zero_iff : ∀ i j, C i j = 0 ↔ C j i = 0

end Matrix
