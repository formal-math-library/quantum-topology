/-
Mutation of a 3-manifold along a separating closed surface of genus two.
-/
import Canon.Surface.Hyperelliptic

/-!
# Mutation of a 3-manifold

A closed surface of genus two has a hyperelliptic involution, and its mapping class commutes with
every mapping class.  If such a surface `F` separates a 3-manifold `M` into two pieces, the
pieces can be glued again along `F` after one side has been turned by a representative of that
class.  The space obtained is a *mutation* of `M`.

## Main definitions

* `Manifold3.IsMutation.glueRel e h P Q`: the relation on the disjoint union of two pieces `P` and
  `Q` which glues them along a surface `e : S → M` after the twist `h`.
* `Manifold3.IsMutation Sg τ e P Q M'`: the space `M'` is the mutation of `M` along the surface
  `e : S → M` of genus two, which cuts `M` into the pieces `P` and `Q`, for the representative
  `τ` of the hyperelliptic involution.

The notion is a relation and not a construction: the surface, its identification with a closed
oriented surface of genus two, the two pieces and the representative are arguments, and the
mutation is given up to homeomorphism.  Another identification of the surface conjugates the
twist, and two representatives of one mapping class give the same mutations when the surface has
a collar in a piece; both are proved with the tests.
-/

open scoped Manifold ContDiff

open Set Topology

namespace Manifold3

/-- The identifications which glue two pieces `P` and `Q` of a space `M` along a surface
`e : S → M` after a twist `h` of the surface: the point `e x` of the first piece is identified
with the point `e (h x)` of the second piece, for every point `x` of the surface.  The glued
space is the quotient of the disjoint union of `P` and `Q` by these identifications. -/
def IsMutation.glueRel {S M : Type*} (e : S → M) (h : S → S) (P Q : Set M) (a b : P ⊕ Q) : Prop :=
  ∃ (p : P) (q : Q) (x : S), a = Sum.inl p ∧ b = Sum.inr q ∧ (p : M) = e x ∧ (q : M) = e (h x)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {M : Type*} [TopologicalSpace M]

/-- `IsMutation Sg τ e P Q M'` says that the space `M'` is a **mutation** of the space `M` along
the surface `F = e(S)`.  Here `S` is a closed oriented surface of genus two, and

* `e : S → M` is an embedding; it identifies the surface `F` in `M` with `S`;
* `F` separates `M`: the closed subsets `P` and `Q` cover `M`, they meet exactly in `F`, and
  every point of `F` is a limit of points of `P` outside `F` and of points of `Q` outside `F`; so
  `M` minus `F` is the union of the two disjoint open subsets `P` minus `F` and `Q` minus `F`, and
  `F` lies on the boundary of both.  The pieces got by cutting `M` along `F` are `P` and `Q`;
* `τ` is an orientation preserving diffeomorphism of `S` whose mapping class is a hyperelliptic
  involution: a representative of the central element of the mapping class group of `S`;
* `M'` is homeomorphic to the space got by gluing the pieces again after the twist: the quotient
  of the disjoint union of `P` and `Q` in which the point `e x` of `P` is identified with the
  point `e (τ x)` of `Q`, for every `x` in `S`.

See more: ohtsuki-problems-invariants p.100
See more: ohtsuki-problems-invariants p.100
Convention: a relation: the surface with its identification `e`, the two pieces and the representative `τ` are arguments, and `M'` is given up to homeomorphism; `M` is any topological space (a 3-manifold in the source) and the pieces are the closed sides of the surface. -/
def IsMutation (Sg : Surface.ClosedOriented S 2)
    (τ : Surface.diffeoGroup Sg.orientation (∅ : Set S)) (e : S → M) (P Q : Set M)
    (M' : Type*) [TopologicalSpace M'] : Prop :=
  Surface.IsHyperellipticInvolution Sg
      (QuotientGroup.mk τ : Surface.Mod Sg.orientation (∅ : Set S)) ∧
    IsEmbedding e ∧ IsClosed P ∧ IsClosed Q ∧ P ∪ Q = univ ∧ P ∩ Q = range e ∧
    range e ⊆ closure (P \ range e) ∧ range e ⊆ closure (Q \ range e) ∧
    Nonempty (M' ≃ₜ Quot (IsMutation.glueRel e (τ : S ≃ₜ S) P Q))

end Manifold3
