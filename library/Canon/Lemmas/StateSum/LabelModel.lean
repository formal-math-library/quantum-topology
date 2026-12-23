/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.SimplicialComplex.Ordered
import Canon.Lemmas.TensorNetwork.DualBases
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.Defs

/-!
# Scalar weights and label models for state sums

The proof that the state sum of a spherical category is an invariant runs through two layers
that do not mention categories.

* **Scalar weights.** A system of weights is a function `d` on labels together with two
  functions `gp`, `gn` of six labels and four states (the `6j`-symbols of the positive and of the
  negative tetrahedron in chosen bases).  `StateSum.combSum` is the state sum they define on a
  complex with ordered simplices: the sum over all labellings of the edges and all states of the
  triangles of the product of the weights of the tetrahedra, weighted by the product of `d` over
  the edges.  `StateSum.IsTwoThree` and `StateSum.IsOneFour` are the two identities that make it
  invariant under the elementary moves.

* **Label models.** A `StateSum.LabelModel` keeps, for every triple of labels, a space of
  vectors and a space of covectors with a pairing and a dual pair of families, and the weights of
  the two tetrahedra as multilinear functions of two vectors and two covectors.  Its scalar
  weights are the values of these functions on the dual pair.  `LabelModel.SwapData` is the
  symmetry that makes the state sum independent of the order of the vertices, and
  `LabelModel.Equivalence` the relation between two label models that makes their state sums
  equal.

Conventions (those of `StateSum.Model`): a triangle `(x₀ x₁ x₂)` with labels `p`, `q`, `r` on the
edges `(x₁ x₂)`, `(x₀ x₂)`, `(x₀ x₁)` has spaces `X p q r` and `Y p q r`; a tetrahedron
`(x₀ x₁ x₂ x₃)` has labels `a, b, c, d, e, f` on the edges `(01), (02), (12), (23), (13), (03)`,
so that its faces `∂₀, ∂₁, ∂₂, ∂₃` have the label triples `(d, e, c)`, `(d, f, b)`, `(e, f, a)`,
`(c, b, a)`; the positive tetrahedron takes vectors on `∂₁`, `∂₃` and covectors on `∂₀`, `∂₂`,
the negative one vectors on `∂₀`, `∂₂` and covectors on `∂₁`, `∂₃`.  States are listed in the
order `∂₀, ∂₁, ∂₂, ∂₃`.
-/

open PreAbstractSimplicialComplex TensorNetwork

universe u v w x

namespace StateSum

section Scalar

variable {k : Type*} [Field k] {J I₀ : Type*}

/-- The type of the scalar weights of a tetrahedron: a function of the six labels of its edges
`(01), (02), (12), (23), (13), (03)` and of the four states of its faces `∂₀, ∂₁, ∂₂, ∂₃`. -/
abbrev TetWeights (k J I₀ : Type*) : Type _ :=
  J → J → J → J → J → J → I₀ → I₀ → I₀ → I₀ → k

variable {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]

open Classical in
/-- The scalar weight of an ordered tetrahedron of a complex, for a labelling `ℓ` of the ordered
edges and a state `s` of the ordered triangles: the value of `gp` if its ordering belongs to `P`,
and of `gn` otherwise. -/
noncomputable def tetScalar (gp gn : TetWeights k J I₀) (P : Set (Fin 4 → V))
    (ℓ : K.OrdEdge → J) (s : K.OrdTriangle → I₀) (σ : K.OrdTetrahedron) : k :=
  (if σ.toFun ∈ P then gp else gn) (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
    (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
    (s σ.face0) (s σ.face1) (s σ.face2) (s σ.face3)

/-- The state sum of a system of scalar weights on a complex with ordered simplices: the sum over
the labellings of the ordered edges of the sum over the states of the ordered triangles of the
product of the weights of the ordered tetrahedra, times the product of `d` over the edges. -/
noncomputable def combSum (d : J → k) (gp gn : TetWeights k J I₀)
    (K : PreAbstractSimplicialComplex V) [K.IsOrdered] (P : Set (Fin 4 → V)) : k :=
  ∑ᶠ ℓ : K.OrdEdge → J,
    (∑ᶠ s : K.OrdTriangle → I₀, ∏ᶠ σ : K.OrdTetrahedron, tetScalar gp gn P ℓ s σ) *
      ∏ᶠ e : K.OrdEdge, d (ℓ e)

variable [Fintype J] [Fintype I₀]

/-- The identity of scalar weights behind the move that replaces two tetrahedra `(0234)`,
`(0124)` glued along the triangle `(024)` by three tetrahedra `(0123)`, `(0134)`, `(1234)` around
the new edge `(13)`, all five positively oriented (the Biedenharn–Elliott identity).  The label
of the edge `(ij)` is `eij` and the state of the triangle `(ijk)` is `sijk`; the sums run over
the state of the triangle `(024)`, resp. the label of the edge `(13)` and the states of the
triangles `(123)`, `(013)`, `(134)`. -/
def IsTwoThree (d : J → k) (gp : TetWeights k J I₀) : Prop :=
  ∀ (e01 e02 e03 e04 e12 e14 e23 e24 e34 : J) (s012 s014 s023 s034 s124 s234 : I₀),
    ∑ m, gp e02 e03 e23 e34 e24 e04 s234 s034 m s023 *
        gp e01 e02 e12 e24 e14 e04 s124 m s014 s012 =
      ∑ e13, d e13 * ∑ p, ∑ q, ∑ r, gp e01 e02 e12 e23 e13 e03 p s023 q s012 *
        gp e01 e03 e13 e34 e14 e04 r s034 s014 q * gp e12 e13 e23 e34 e24 e14 s234 r s124 p

/-- The identity of scalar weights behind the move that replaces the positive tetrahedron
`(0234)` by the four tetrahedra `(0123)`, `(0134)`, `(1234)` (positive) and `(0124)` (negative)
around a new vertex `1`.  The sums run over the labels of the four new edges `(01)`, `(12)`,
`(13)`, `(14)` and the states of the six new triangles; the factor on the right is the sum of
the squares of `d`. -/
def IsOneFour (d : J → k) (gp gn : TetWeights k J I₀) : Prop :=
  ∀ (e02 e03 e04 e23 e24 e34 : J) (s023 s024 s034 s234 : I₀),
    ∑ e01, ∑ e12, ∑ e13, ∑ e14, d e01 * d e12 * d e13 * d e14 *
        ∑ s012, ∑ s013, ∑ s014, ∑ s123, ∑ s124, ∑ s134,
          gp e01 e02 e12 e23 e13 e03 s123 s023 s013 s012 *
          gp e01 e03 e13 e34 e14 e04 s134 s034 s014 s013 *
          gp e12 e13 e23 e34 e24 e14 s234 s134 s124 s123 *
          gn e01 e02 e12 e24 e14 e04 s124 s024 s014 s012 =
      (∑ j, d j ^ 2) * gp e02 e03 e23 e34 e24 e04 s234 s034 s024 s023

end Scalar

/-- A label model: for every triple of labels a space `X` of vectors and a space `Y` of
covectors with a pairing and a dual pair of families `B`, `B'` indexed by `I₀`, the weights `Wp`,
`Wn` of the positive and of the negative tetrahedron as multilinear functions of two vectors and
two covectors (for `Wp`: the vectors of the faces `∂₁`, `∂₃`, then the covectors of `∂₀`, `∂₂`;
for `Wn`: the vectors of `∂₀`, `∂₂`, then the covectors of `∂₁`, `∂₃`), and a weight `d` of the
labels. -/
structure LabelModel (k : Type u) [Field k] (J : Type v) (I₀ : Type w) [Fintype I₀] where
  /-- The vectors of a labelled triangle. -/
  X : J → J → J → Type x
  /-- The covectors of a labelled triangle. -/
  Y : J → J → J → Type x
  /-- Vectors form an abelian group. -/
  addCommGroupX : ∀ a b c, AddCommGroup (X a b c)
  /-- Vectors form a vector space. -/
  moduleX : ∀ a b c, Module k (X a b c)
  /-- Covectors form an abelian group. -/
  addCommGroupY : ∀ a b c, AddCommGroup (Y a b c)
  /-- Covectors form a vector space. -/
  moduleY : ∀ a b c, Module k (Y a b c)
  /-- The pairing of vectors with covectors. -/
  pairing : ∀ a b c, X a b c →ₗ[k] Y a b c →ₗ[k] k
  /-- The chosen family of vectors. -/
  B : ∀ a b c, I₀ → X a b c
  /-- The chosen family of covectors. -/
  B' : ∀ a b c, I₀ → Y a b c
  /-- The chosen families form a dual pair. -/
  isDualPair : ∀ a b c, IsDualPair (pairing a b c) (B a b c) (B' a b c)
  /-- The weight of the positive tetrahedron. -/
  Wp : ∀ a b c d e f, X d f b →ₗ[k] X c b a →ₗ[k] Y d e c →ₗ[k] Y e f a →ₗ[k] k
  /-- The weight of the negative tetrahedron. -/
  Wn : ∀ a b c d e f, X d e c →ₗ[k] X e f a →ₗ[k] Y d f b →ₗ[k] Y c b a →ₗ[k] k
  /-- The weight of a label. -/
  d : J → k

namespace LabelModel

variable {k : Type u} [Field k] {J : Type v} {I₀ : Type w} [Fintype I₀]

instance (M : LabelModel.{u, v, w, x} k J I₀) (a b c : J) : AddCommGroup (M.X a b c) :=
  M.addCommGroupX a b c

instance (M : LabelModel.{u, v, w, x} k J I₀) (a b c : J) : Module k (M.X a b c) :=
  M.moduleX a b c

instance (M : LabelModel.{u, v, w, x} k J I₀) (a b c : J) : AddCommGroup (M.Y a b c) :=
  M.addCommGroupY a b c

instance (M : LabelModel.{u, v, w, x} k J I₀) (a b c : J) : Module k (M.Y a b c) :=
  M.moduleY a b c

variable (M : LabelModel.{u, v, w, x} k J I₀)

/-- The scalar weights of the positive tetrahedron of a label model: the values of `Wp` on the
chosen dual pair. -/
def gp : TetWeights k J I₀ := fun a b c d e f i0 i1 i2 i3 =>
  M.Wp a b c d e f (M.B d f b i1) (M.B c b a i3) (M.B' d e c i0) (M.B' e f a i2)

/-- The scalar weights of the negative tetrahedron of a label model: the values of `Wn` on the
chosen dual pair. -/
def gn : TetWeights k J I₀ := fun a b c d e f i0 i1 i2 i3 =>
  M.Wn a b c d e f (M.B d e c i0) (M.B e f a i2) (M.B' d f b i1) (M.B' c b a i3)

/-- The state sum of a label model on a complex with ordered simplices. -/
noncomputable def combSum {V : Type*} [LT V] [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) [K.IsOrdered] (P : Set (Fin 4 → V)) : k :=
  StateSum.combSum M.d M.gp M.gn K P

/-- The symmetry of a label model under the exchange of two neighbouring vertices.  Such an
exchange reverses one edge, whose label `j` becomes `star j`; a triangle `(x₀ x₁ x₂)` with label
triple `(p, q, r)` whose first two vertices are exchanged gets the triple `(q, p, star r)`, and
one whose last two vertices are exchanged gets `(star p, r, q)`; vectors and covectors of such a
triangle change roles, through the maps `Φ₁, Ψ₁` (first two vertices) and `Φ₂, Ψ₂` (last two),
which go from the new spaces to the old ones and carry dual pairs to dual pairs.  The six
identities say that the weight of a tetrahedron whose vertices in positions `(0,1)`, `(1,2)` or
`(2,3)` are exchanged, with the opposite sign, is the old weight of the transported vectors and
covectors. -/
structure SwapData where
  /-- The label of a reversed edge. -/
  star : J ≃ J
  /-- Reversing an edge does not change its weight. -/
  d_star : ∀ j, M.d (star j) = M.d j
  /-- New vectors to old covectors, for a triangle whose first two vertices are exchanged. -/
  Φ₁ : ∀ p q r, M.X q p (star r) → M.Y p q r
  /-- New covectors to old vectors, for a triangle whose first two vertices are exchanged. -/
  Ψ₁ : ∀ p q r, M.Y q p (star r) → M.X p q r
  /-- New vectors to old covectors, for a triangle whose last two vertices are exchanged. -/
  Φ₂ : ∀ p q r, M.X (star p) r q → M.Y p q r
  /-- New covectors to old vectors, for a triangle whose last two vertices are exchanged. -/
  Ψ₂ : ∀ p q r, M.Y (star p) r q → M.X p q r
  /-- Dual pairs of the new spaces go to dual pairs of the old ones (first two vertices). -/
  dual₁ : ∀ (p q r : J) (b : I₀ → M.X q p (star r)) (b' : I₀ → M.Y q p (star r)),
    IsDualPair (M.pairing q p (star r)) b b' →
      IsDualPair (M.pairing p q r) (fun i => Ψ₁ p q r (b' i)) (fun i => Φ₁ p q r (b i))
  /-- Dual pairs of the new spaces go to dual pairs of the old ones (last two vertices). -/
  dual₂ : ∀ (p q r : J) (b : I₀ → M.X (star p) r q) (b' : I₀ → M.Y (star p) r q),
    IsDualPair (M.pairing (star p) r q) b b' →
      IsDualPair (M.pairing p q r) (fun i => Ψ₂ p q r (b' i)) (fun i => Φ₂ p q r (b i))
  /-- Exchange of the vertices `0, 1` of a positive tetrahedron. -/
  s01p : ∀ (a b c d e f : J) (x0 : M.X d f b) (x2 : M.X f e (star a)) (y1 : M.Y d e c)
    (y3 : M.Y b c (star a)),
    M.Wn (star a) c b d f e x0 x2 y1 y3 =
      M.Wp a b c d e f x0 (Ψ₁ c b a y3) y1 (Φ₁ e f a x2)
  /-- Exchange of the vertices `0, 1` of a negative tetrahedron. -/
  s01n : ∀ (a b c d e f : J) (x1 : M.X d e c) (x3 : M.X b c (star a)) (y0 : M.Y d f b)
    (y2 : M.Y f e (star a)),
    M.Wp (star a) c b d f e x1 x3 y0 y2 =
      M.Wn a b c d e f x1 (Ψ₁ e f a y2) y0 (Φ₁ c b a x3)
  /-- Exchange of the vertices `1, 2` of a positive tetrahedron. -/
  s12p : ∀ (a b c d e f : J) (x0 : M.X e d (star c)) (x2 : M.X d f b) (y1 : M.Y e f a)
    (y3 : M.Y (star c) a b),
    M.Wn b a (star c) e d f x0 x2 y1 y3 =
      M.Wp a b c d e f x2 (Ψ₂ c b a y3) (Φ₁ d e c x0) y1
  /-- Exchange of the vertices `1, 2` of a negative tetrahedron. -/
  s12n : ∀ (a b c d e f : J) (x1 : M.X e f a) (x3 : M.X (star c) a b) (y0 : M.Y e d (star c))
    (y2 : M.Y d f b),
    M.Wp b a (star c) e d f x1 x3 y0 y2 =
      M.Wn a b c d e f (Ψ₁ d e c y0) x1 y2 (Φ₂ c b a x3)
  /-- Exchange of the vertices `2, 3` of a positive tetrahedron. -/
  s23p : ∀ (a b c d e f : J) (x0 : M.X (star d) c e) (x2 : M.X c b a) (y1 : M.Y (star d) b f)
    (y3 : M.Y e f a),
    M.Wn a f e (star d) c b x0 x2 y1 y3 =
      M.Wp a b c d e f (Ψ₂ d f b y1) x2 (Φ₂ d e c x0) y3
  /-- Exchange of the vertices `2, 3` of a negative tetrahedron. -/
  s23n : ∀ (a b c d e f : J) (x1 : M.X (star d) b f) (x3 : M.X e f a) (y0 : M.Y (star d) c e)
    (y2 : M.Y c b a),
    M.Wp a f e (star d) c b x1 x3 y0 y2 =
      M.Wn a b c d e f (Ψ₂ d e c y0) x3 (Φ₂ d f b x1) y2

/-- An equivalence of two label models: a bijection of the labels that preserves their weights,
and maps from the spaces of the second model to those of the first that carry dual pairs to
dual pairs and the weights of the tetrahedra to each other.  It covers a change of the chosen
dual pairs and a change of the labelling objects up to isomorphism. -/
structure Equivalence {J' : Type*} {I₀' : Type*} [Fintype I₀']
    (M' : LabelModel.{u, _, _, x} k J' I₀') where
  /-- The bijection of the labels. -/
  e : J ≃ J'
  /-- The weights of the labels agree. -/
  d_eq : ∀ j, M'.d (e j) = M.d j
  /-- Vectors of the second model to vectors of the first. -/
  Φ : ∀ p q r, M'.X (e p) (e q) (e r) → M.X p q r
  /-- Covectors of the second model to covectors of the first. -/
  Ψ : ∀ p q r, M'.Y (e p) (e q) (e r) → M.Y p q r
  /-- Dual pairs go to dual pairs. -/
  dual : ∀ (p q r : J) (b : I₀' → M'.X (e p) (e q) (e r)) (b' : I₀' → M'.Y (e p) (e q) (e r)),
    IsDualPair (M'.pairing (e p) (e q) (e r)) b b' →
      IsDualPair (M.pairing p q r) (fun i => Φ p q r (b i)) (fun i => Ψ p q r (b' i))
  /-- The weights of the positive tetrahedron agree. -/
  wp : ∀ (a b c d f g : J) (x1 : M'.X (e d) (e g) (e b)) (x3 : M'.X (e c) (e b) (e a))
    (y0 : M'.Y (e d) (e f) (e c)) (y2 : M'.Y (e f) (e g) (e a)),
    M'.Wp (e a) (e b) (e c) (e d) (e f) (e g) x1 x3 y0 y2 =
      M.Wp a b c d f g (Φ d g b x1) (Φ c b a x3) (Ψ d f c y0) (Ψ f g a y2)
  /-- The weights of the negative tetrahedron agree. -/
  wn : ∀ (a b c d f g : J) (x0 : M'.X (e d) (e f) (e c)) (x2 : M'.X (e f) (e g) (e a))
    (y1 : M'.Y (e d) (e g) (e b)) (y3 : M'.Y (e c) (e b) (e a)),
    M'.Wn (e a) (e b) (e c) (e d) (e f) (e g) x0 x2 y1 y3 =
      M.Wn a b c d f g (Φ d f c x0) (Φ f g a x2) (Ψ d g b y1) (Ψ c b a y3)

end LabelModel

end StateSum
