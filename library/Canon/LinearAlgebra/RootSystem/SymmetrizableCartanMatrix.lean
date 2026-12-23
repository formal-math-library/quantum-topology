/-
Generalized Cartan matrices with a chosen family of symmetrizing integers.
-/
import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuantumGroup

/-!
# Symmetrizable Cartan matrices

A generalized Cartan matrix `A = (a_ij)` is symmetrizable when there are positive integers `d_i`
with `d_i a_ij = d_j a_ji`: the matrix `(d_i a_ij)` is then symmetric.  Such a family is not
unique, and the quantum groups of `A` depend on it through the parameters `q^{d_i}`, so a
symmetrizable Cartan matrix is taken together with one family.

## Main definitions

* `SymmetrizableCartanMatrix I`: a generalized Cartan matrix with rows and columns indexed by
  `I`, together with a symmetriser of it.
-/

/-- A **symmetrizable Cartan matrix** with rows and columns indexed by `I`: a generalized Cartan
matrix `A = (a_ij)`, that is, a matrix of integers whose diagonal entries are `2`, whose other
entries are `≤ 0` and in which `a_ij` vanishes exactly when `a_ji` does, considered together
with one fixed choice of symmetrizing integers for `A`: positive integers `d_i` with
`d_i a_ij = d_j a_ji` for all `i` and `j`.

See more: berenstein-zelevinsky-quantum-cluster p.24
See more: rouquier-2-kac-moody p.28
Convention: the rows and columns are indexed by any type `I`; the source's matrix of size `r` is the case `I = Fin r`, and the empty matrix (`r = 0`) is allowed. -/
structure SymmetrizableCartanMatrix (I : Type*) where
  /-- The matrix `A`. -/
  toMatrix : Matrix I I ℤ
  /-- The matrix `A` is a generalized Cartan matrix. -/
  isGeneralizedCartan : toMatrix.IsGeneralizedCartan
  /-- The chosen symmetrizing integers `d_i` for `A`. -/
  symmetriser : toMatrix.Symmetriser
