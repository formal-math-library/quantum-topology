/-
S-equivalence of square integer matrices.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# S-equivalence of integer matrices

Two moves act on square integer matrices of all sizes: congruence by a matrix invertible over the
integers, and enlargement by two rows and two columns of a prescribed shape.  The equivalence
relation that they generate is S-equivalence; for Seifert matrices of knots it is the relation
between the matrices of different Seifert surfaces and bases of one knot.

## Main definitions

* `Matrix.IsSEquivalent V W`: the square integer matrices `V` and `W` are S-equivalent.

It is built from `Matrix.IsSEquivalent.Move`, one move from a matrix to another.
-/

namespace Matrix

/-- One move on square integer matrices of all sizes:

* `congr`: from `V` to `Pᵀ V P`, for an integer matrix `P` with determinant `1` or `-1`;
* `column`: from `V` to the enlargement with block rows `(V, ξ, 0)`, `(0, 0, 1)`, `(0, 0, 0)`;
* `row`: from `V` to the enlargement with block rows `(V, 0, 0)`, `(ξᵀ, 0, 0)`, `(0, 1, 0)`.

In both enlargements `ξ` is any vector of `n` integers and the blocks have the sizes `n`, `1`,
`1`. -/
inductive IsSEquivalent.Move :
    (Σ n, Matrix (Fin n) (Fin n) ℤ) → (Σ n, Matrix (Fin n) (Fin n) ℤ) → Prop
  /-- A unimodular congruence. -/
  | congr {n : ℕ} (V P : Matrix (Fin n) (Fin n) ℤ) (hP : IsUnit P.det) :
      Move ⟨n, V⟩ ⟨n, P.transpose * V * P⟩
  /-- An enlargement by a column. -/
  | column {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
      Move ⟨n, V⟩
        ⟨n + 2, (fromBlocks V (of fun i j => ![ξ i, 0] j) 0 !![0, 1; 0, 0]).reindex
          finSumFinEquiv finSumFinEquiv⟩
  /-- An enlargement by a row. -/
  | row {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
      Move ⟨n, V⟩
        ⟨n + 2, (fromBlocks V 0 (of fun i j => ![ξ j, 0] i) !![0, 0; 1, 0]).reindex
          finSumFinEquiv finSumFinEquiv⟩

/-- The square integer matrices `V` and `W`, of sizes that may differ, are **S-equivalent**:
they are related by the equivalence relation that unimodular congruence and the two elementary
enlargements generate.  Thus one matrix becomes the other by a finite chain of congruences
`V ↦ Pᵀ V P`, enlargements and reductions, a reduction being the inverse of an enlargement.

See more: borodzik-zarzycki-real-seifert-forms p.10
See more: standard notion (Murasugi: S-equivalence of Seifert matrices; Friedl, Realizations of Seifert
matrices by hyperbolic knots, arXiv:0704.3390, Section 1 (after Trotter, 1973))
Convention: the page leaves the moves unnamed; they are the usual two enlargements, by a column and by a row, the new pair of coordinates standing last; matrices are indexed by `Fin n`, the size `0` included. -/
def IsSEquivalent {n m : ℕ} (V : Matrix (Fin n) (Fin n) ℤ) (W : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  Relation.EqvGen IsSEquivalent.Move ⟨n, V⟩ ⟨m, W⟩

end Matrix
