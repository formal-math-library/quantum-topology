/-
The alternating sum of a family of disjoint Y-graphs in a closed oriented 3-manifold, an element
of the free module on the set of all closed oriented 3-manifolds, after Ohtsuki (ed.), Problems
on invariants of knots and 3-manifolds, §10.2.
-/
import Canon.Manifold3.FiniteType

/-!
# The alternating sum of a family of Y-graphs in a closed oriented 3-manifold

Let `R` be a commutative ring.  The closed oriented 3-manifolds, taken up to
orientation-preserving diffeomorphism, form the basis of a free `R`-module.  A family of `d`
pairwise disjoint Y-graphs in a closed oriented 3-manifold `M` gives an element of this module,
written `[M, G]`: the sum over the `2 ^ d` subfamilies of the manifold obtained from `M` by
surgery on the members of the subfamily, taken with the sign `(-1)` to the number of these
members.

## Main definitions

* `Manifold3.ClosedManifoldClass`: the set of closed oriented 3-manifolds up to
  orientation-preserving diffeomorphism; `Manifold3.ClosedManifoldClass.mk M` is the class of
  `M`.  The free module is `Manifold3.ClosedManifoldClass →₀ R`.
* `Manifold3.IsYGraphSum R S κ x`: `x` is the alternating sum of the family `S` of disjoint
  Y-graphs in `M`, whose framed links are given by the solid tori `κ`.

In an integral homology sphere every manifold of the sum is an integral homology sphere, and the
sum is the one that `Manifold3.IsYBracket` describes in the free module on the set of homology
spheres; the tests compare the two.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The set of closed oriented 3-manifolds, two of them being identified when some
orientation-preserving diffeomorphism carries one to the other. -/
def ClosedManifoldClass : Type 1 :=
  Quot fun M N : BordismB.ClosedOrientedManifold 3 => M.orientation.Diffeomorphic N.orientation

/-- The class of the closed oriented 3-manifold `M` in the set of closed oriented 3-manifolds up
to orientation-preserving diffeomorphism. -/
def ClosedManifoldClass.mk (M : BordismB.ClosedOrientedManifold 3) : ClosedManifoldClass :=
  Quot.mk _ M

/-- `IsYGraphSum R S κ x` says that the element `x` of the free `R`-module on the set of closed
oriented 3-manifolds is the **alternating sum** `[M, G]` of the family
`G = (S 0, …, S (d - 1))` of pairwise disjoint Y-graphs in the closed oriented 3-manifold `M`.

A Y-graph is a surface in `M` made of a disc, the node, of three annuli, the leaves, and of
three bands, the edges, each of which joins the node to one of the leaves
(`Clasper.GraphClasper.IsYGraph`).  Surgery on a Y-graph is surgery along a framed link of six
components in a regular neighbourhood of it: three components form Borromean rings near the
node, each of them is clasped with a knot that runs along one of the leaves, and the framings
are those of the surface.  This link is given here by the solid tori `κ i` around its components
(`Clasper.GraphClasper.IsSurgeryTube`), each framed by its parallel, inside a neighbourhood
`U i` of the member `S i`; the neighbourhoods of distinct members are disjoint.  For each set
`s` of indices, `W s` is a closed oriented 3-manifold obtained from `M` by surgery along the
solid tori of all the members `S i` with `i` in `s` at once, and `x` is the sum over all `s` of
`(-1) ^ |s|` times the basis element of the class of `W s`.  For the empty set the manifold
`W ∅` is `M` up to orientation-preserving diffeomorphism.

See more: ohtsuki-problems-invariants p.145
Convention: surgery is a relation, so the alternating sum is a relation too, and it determines `x`, which depends neither on the solid tori nor on the neighbourhoods (see the tests); a Y-graph comes with solid tori around its framed link, in neighbourhoods disjoint for distinct members; manifolds are smooth, identified by orientation-preserving diffeomorphisms. -/
def IsYGraphSum (R : Type*) [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
    (S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier)
    (x : ClosedManifoldClass →₀ R) : Prop :=
  ∃ (U : Fin d → Set M.carrier) (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3),
    (∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i)) ∧
    Pairwise (fun i j => Disjoint (U i) (U j)) ∧
    (∀ s : Finset (Fin d), Clasper.IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation) ∧
    x = ∑ s : Finset (Fin d), (-1 : R) ^ s.card • Finsupp.single (ClosedManifoldClass.mk (W s)) 1

end Manifold3
