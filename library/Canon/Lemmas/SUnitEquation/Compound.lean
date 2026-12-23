import Canon.Lemmas.SUnitEquation.Gauge
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Compounds

The `q`-th compound of a square matrix is the matrix of its minors of order `q`, indexed by the
`q`-element subsets of the index set; the wedge of `q` vectors is the vector of the minors of
order `q` of the matrix with these rows. The compound of a system of forms acts on wedges of
points, and the compound of a box is the box of the products of the bounds.

* `SUnitEquation.Sub ι q`: the `q`-element subsets of `ι`.
* `SUnitEquation.compound q L`: the `q`-th compound of the matrix `L`.
* `SUnitEquation.wedge q y`: the wedge of the vectors `y 0, …, y (q - 1)`.
* `SUnitEquation.compoundBox q A`: the box with the bound `∏ i ∈ s, A v i` at the subset `s`.
-/

open NumberField

namespace SUnitEquation

/-- The `q`-element subsets of `ι`, the index set of the `q`-th compound. -/
abbrev Sub (ι : Type*) (q : ℕ) : Type _ := {s : Finset ι // s.card = q}

variable {ι : Type*} [LinearOrder ι] {R : Type*} [CommRing R]

/-- The `q`-th compound of a square matrix: the matrix of its minors of order `q`, rows and
columns taken in increasing order. -/
def compound (q : ℕ) (L : Matrix ι ι R) : Matrix (Sub ι q) (Sub ι q) R :=
  fun s t => (L.submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det

/-- The wedge of `q` vectors: the vector of the minors of order `q` of the matrix whose rows
are the given vectors, the columns of a subset taken in increasing order. -/
def wedge (q : ℕ) (y : Fin q → ι → R) : Sub ι q → R :=
  fun s => (Matrix.of fun a b => y a (s.1.orderEmbOfFin s.2 b)).det

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}

/-- The compound of a box: the bound at a subset is the product of the bounds at its
elements. -/
noncomputable def compoundBox (q : ℕ) (A : Place K S → ι → ℝ) : Place K S → Sub ι q → ℝ :=
  fun v s => ∏ i ∈ s.1, A v i

end SUnitEquation
