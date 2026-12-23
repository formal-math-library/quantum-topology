/-
Bases of a graded Lie algebra that consist of eigenvectors of a general element of degree zero.
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Graded eigenbases of a Lie algebra

A semisimple Lie algebra is graded by the heights of its roots.  A general element `y` of its Cartan
subalgebra takes distinct values, not zero, at the roots.  The root vectors, together with a basis of
the Cartan subalgebra, are eigenvectors of `y`.

## Main definitions

* `StatementNotions.IsGradedEigenbasis b d w y`: the properties of such a basis `b`, with degrees `d`
  and eigenvalues `w`.
-/

open Module

namespace StatementNotions

variable {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]

/-- A basis of eigenvectors of an element `y` of a Lie algebra, with degrees that are compatible
with the bracket.  The elements of degree zero commute, `y` is one of them, and the eigenvalues in
other degrees are distinct. -/
structure IsGradedEigenbasis (b : Basis ι k L) (d : ι → ℤ) (w : ι → k) (y : L) : Prop where
  /-- The bracket is compatible with the degrees. -/
  degree_eq : ∀ i j l, b.repr ⁅b i, b j⁆ l ≠ 0 → d l = d i + d j
  /-- The elements of degree zero commute. -/
  lie_eq_zero : ∀ i j, d i = 0 → d j = 0 → ⁅b i, b j⁆ = 0
  /-- The element has degree zero. -/
  degree_of_repr : ∀ i, b.repr y i ≠ 0 → d i = 0
  /-- The eigenvalues. -/
  lie_eq : ∀ i, ⁅y, b i⁆ = w i • b i
  /-- The eigenvalues in degrees other than zero are distinct. -/
  eq_or : ∀ i j, w i = w j → i = j ∨ d i = 0 ∧ d j = 0

end StatementNotions
