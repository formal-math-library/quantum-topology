import Canon.LieSuper.Metrized
import Canon.LieSuper.HomogeneousBasis
import Canon.Jacobi.Diagram
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin

/-!
# The tensor of a numbered Jacobi diagram for a metrized Lie superalgebra

For a metrized Lie superalgebra `g` with a homogeneous basis, a Jacobi diagram with `m` numbered
legs gives a tensor in the `m`-th tensor power of `g`: the Casimir tensor is put on every edge,
minus the structure tensor of the bracket at every trivalent vertex, and all indices at the
trivalent vertices are contracted. The factors of the Casimir tensors are brought into their
places by the action of the symmetric group on the tensor powers of a super vector space, so that
factors of odd degree that change places give a sign.

## Main definitions

* `LieSuperalgebraB.tensorCoeff`: the coefficients of the tensor of a diagram whose trivalent
  vertices and legs are numbered, in a homogeneous basis.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

/-- The place of a half-edge when all half-edges of a diagram on numbered vertices and legs are
written in a row: first the three half-edges of the vertex `0` in their cyclic order, then those
of the vertex `1`, and so on, and at the end the legs in the order of their numbers. -/
def rank {n m : ℕ} : HalfEdge (Fin n) (Fin m) → ℕ
  | Sum.inl (v, i) => 3 * (v : ℕ) + (i : ℕ)
  | Sum.inr l => 3 * n + (l : ℕ)

/-- The order in which matched points are written edge by edge: the edges in the order of their
first ends in the row `r`, each edge with its first end before its second end. -/
def edgeRank {H : Type*} (r : H → ℕ) (π : H → H) (x : H) : ℕ :=
  if r x < r (π x) then 2 * r x else 2 * r (π x) + 1

/-- The Koszul sign of bringing points of degrees `q` from the order `s` into the order `t`: a
factor `-1` for every two points of odd degree whose order is reversed. -/
def koszul (R : Type*) [CommRing R] {H : Type*} [Fintype H] (s t : H → ℕ) (q : H → ZMod 2) : R :=
  ∏ u : H, ∏ v : H, if s u < s v ∧ t v < t u ∧ q u = 1 ∧ q v = 1 then -1 else 1

/-- The weight of a labelling `l` of matched points by indices of degrees `p`: the product of the
coefficients `Ω (l x) (l (π x))` over the edges, each edge taken from its first end `x` in the
row, times the Koszul sign of bringing the points, with the degrees of their labels, from the
order edge by edge into their order in the row. -/
def edgeWeight {H : Type*} [Fintype H] (p : ι → ZMod 2) (Ω : ι → ι → R) (r : H → ℕ) (π : H → H)
    (l : H → ι) : R :=
  koszul R (edgeRank r π) r (fun x => p (l x)) *
    ∏ x : H, if r x < r (π x) then Ω (l x) (l (π x)) else 1

/-- The state sum of a diagram with legs labelled by `a`: the sum, over all labellings `s` of the
half-edges at the trivalent vertices, of the weight of the labelling of the edges times the
product over the vertices `v` of `F` at the labels of the three half-edges of `v`. -/
def superStateSum (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) (a : Fin m → ι) : R :=
  ∑ s : Fin n × Fin 3 → ι,
    edgeWeight p Ω rank D.pair (Sum.elim s a) * ∏ v : Fin n, F (s (v, 0)) (s (v, 1)) (s (v, 2))

end Diagram

end Jacobi

namespace LieSuperalgebraB

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficients `Ω i j` of the Casimir tensor `∑ Ω i j • b i ⊗ b j` of a non-degenerate
bilinear form `B` in a basis `b`: the inverse of the matrix of the values `B (b i) (b j)`. If this
matrix is not invertible, its inverse in Mathlib is zero, and so are the coefficients. -/
def casimirMatrix (B : LinearMap.BilinForm R L) (b : Module.Basis ι R L) : Matrix ι ι R :=
  (LinearMap.BilinForm.toMatrix b B)⁻¹

/-- The tensor `T_g(D)` of a Jacobi diagram `D` with `n` numbered trivalent vertices and `m`
numbered legs, for a metrized Lie superalgebra `g` with form `B`, in the coordinates of a
homogeneous basis `b`: the value at `a` is the coefficient of `T_g(D)`, an element of the `m`-th
tensor power of `g`, at the basis tensor `b (a 0) ⊗ ⋯ ⊗ b (a (m - 1))`. To each edge goes the
Casimir tensor of `B`, to each trivalent vertex minus the tensor of the bracket,
`-B([b i, b j], b k)`, with the factors in the cyclic order of the vertex, and the indices at the
trivalent vertices are summed over. The factors of the Casimir tensors, written edge by edge, are
brought into their places by the action of the symmetric group on the tensor powers of a super
vector space, with a sign `-1` whenever two factors of odd degree change their order; the places
are those of the half-edges in a row, vertex by vertex and then the legs. The degrees are those
of the vectors of the homogeneous basis.

See more: cdm-vassiliev-book p.182 ; cdm-vassiliev-book p.198
Convention: given by coordinates in a homogeneous basis b, for a numbering of the trivalent vertices; B may be any bilinear form, and the Casimir coefficients are zero when the matrix of B in b is not invertible, which does not happen for a metrized Lie superalgebra over a field. -/
def tensorCoeff (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : g.HomogeneousBasis ι) {n m : ℕ} (D : Jacobi.Diagram (Fin n) (Fin m)) (a : Fin m → ι) :
    R :=
  Jacobi.Diagram.superStateSum b.degree (casimirMatrix B b.basis)
    (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) D a

end LieSuperalgebraB
