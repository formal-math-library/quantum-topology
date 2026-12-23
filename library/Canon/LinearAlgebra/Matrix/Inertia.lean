/-
Inertia of a real square matrix: the numbers of positive and of negative eigenvalues, and the
signature.
-/
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

/-!
# Inertia and signature of a real square matrix

For a real square matrix `B` we count the positive and the negative roots of its characteristic
polynomial, with multiplicity.  For a symmetric matrix these are the numbers `σ₊`, `σ₋` of positive
and negative eigenvalues (its inertia), and their difference is its signature.

Integer matrices, such as linking matrices of framed links or intersection matrices, are used
through `B.map (Int.cast : ℤ → ℝ)`.
-/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The number `σ₊(B)` of positive eigenvalues of a real square matrix `B`, counted with
multiplicity: the number of positive real roots of its characteristic polynomial.

See more: habiro-unified-wrt p.37
Convention: defined for every real square matrix as the number of positive real roots of the characteristic polynomial, with multiplicity; for a symmetric matrix, the sources' case, these are its positive eigenvalues. -/
noncomputable def posInertia (B : Matrix n n ℝ) : ℕ :=
  (B.charpoly.roots.filter fun x => 0 < x).card

/-- The number `σ₋(B)` of negative eigenvalues of a real square matrix `B`, counted with
multiplicity: the number of negative real roots of its characteristic polynomial.

See more: habiro-unified-wrt p.37
Convention: defined for every real square matrix as the number of negative real roots of the characteristic polynomial, with multiplicity; for a symmetric matrix, the sources' case, these are its negative eigenvalues. -/
noncomputable def negInertia (B : Matrix n n ℝ) : ℕ :=
  (B.charpoly.roots.filter fun x => x < 0).card

/-- The signature `σ(B) = σ₊(B) - σ₋(B)` of a real square matrix: the number of its positive
eigenvalues minus the number of its negative eigenvalues, counted with multiplicity.

See more: detcherry-kalfagianni-yang-tv-volume p.6
Convention: positive eigenvalues count `+1` and negative ones `-1`; defined for every real square matrix through the real roots of the characteristic polynomial, the sources' case being symmetric matrices. -/
noncomputable def signature (B : Matrix n n ℝ) : ℤ :=
  (B.posInertia : ℤ) - (B.negInertia : ℤ)

end Matrix
