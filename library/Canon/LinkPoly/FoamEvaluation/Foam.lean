/-
Triangulated decorated gl_N foams.
-/
import Canon.LinkPoly.FoamEvaluation.LinkModel
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Foams

A `gl_N` foam is glued from oriented facets with thicknesses along bindings, at each of which
three facets meet, and around each binding the three facets carry a cyclic order.  It is described
here by a triangulation: finitely many triangles with ordered vertices.  The ordering of the
vertices of a triangle orients it, and a side of a triangle is directed as part of the boundary of
this oriented triangle.

The sides along one edge are one (the edge lies in the boundary), two (the edge is regular) or
three (the edge is part of a binding).  The facets are the classes of triangles joined across
regular edges.

A foam need not lie in space.  In its place there are the cyclic orders, and at each vertex they
have to be those of a graph drawn on a small sphere around it.

## Main definitions

* `GlFoam.Foam`: a foam with vertices in a type `α`.
* `GlFoam.DecoratedFoam`: a foam with a symmetric polynomial on each facet.
* `GlFoam.Foam.IsClosed`: the foam has no boundary.
-/

namespace GlFoam

namespace Triangulation

variable {α : Type} [DecidableEq α] {T : ℕ} (vertex : Fin T → Fin 3 → α)

/-- The first end of a side of a triangle. -/
def tail (s : Fin T × Fin 3) : α := vertex s.1 s.2

/-- The second end of a side of a triangle. -/
def head (s : Fin T × Fin 3) : α := vertex s.1 (s.2 + 1)

/-- The edge along which a side lies. -/
def edge (s : Fin T × Fin 3) : Sym2 α := s(tail vertex s, head vertex s)

/-- The sides along the edge of a given side. -/
def sidesAlong (s : Fin T × Fin 3) : Finset (Fin T × Fin 3) :=
  Finset.univ.filter fun s' => edge vertex s' = edge vertex s

/-- The side lies along a binding: three sides share its edge. -/
def IsBinding (s : Fin T × Fin 3) : Prop := (sidesAlong vertex s).card = 3

/-- The side lies along a regular edge: two sides share it. -/
def IsRegular (s : Fin T × Fin 3) : Prop := (sidesAlong vertex s).card = 2

/-- The side lies on the boundary: no other side shares its edge. -/
def IsBoundary (s : Fin T × Fin 3) : Prop := (sidesAlong vertex s).card = 1

/-- The side is the thick one of the three along a binding, `prev` giving their cyclic order: the
other two are directed against it. -/
def IsThick (prev : Fin T × Fin 3 → Fin T × Fin 3) (s : Fin T × Fin 3) : Prop :=
  IsBinding vertex s ∧ tail vertex (prev s) ≠ tail vertex s ∧
    tail vertex (prev (prev s)) ≠ tail vertex s

/-- Two triangles share a regular edge. -/
def RegularAdj (t t' : Fin T) : Prop :=
  t ≠ t' ∧ ∃ k k', edge vertex (t, k) = edge vertex (t', k') ∧ IsRegular vertex (t, k)

/-- The facets: the classes of triangles joined across regular edges. -/
abbrev Facet : Type := Quot (RegularAdj vertex)

/-- The facet of a triangle. -/
def facetOf (t : Fin T) : Facet vertex := Quot.mk _ t

/-- The vertices of the triangles. -/
def points : Finset α := Finset.univ.image fun p : Fin T × Fin 3 => vertex p.1 p.2

/-- The vertices joined to `v` by an edge. -/
def neighbours (v : α) : Set α :=
  {w | ∃ s, edge vertex s = s(v, w)}

/-- The link of the vertex `v`: its neighbours, two of them joined when they form a triangle with
`v`. -/
def linkGraph (v : α) : SimpleGraph (neighbours vertex v) where
  Adj w w' := w ≠ w' ∧ ∃ t, v ∈ Set.range (vertex t) ∧ (w : α) ∈ Set.range (vertex t) ∧
    (w' : α) ∈ Set.range (vertex t)
  symm := ⟨fun _ _ ⟨h, t, hv, hw, hw'⟩ => ⟨h.symm, t, hv, hw', hw⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The end of a side named by a boolean: the first end for `true`. -/
def dartPoint (d : (Fin T × Fin 3) × Bool) : α :=
  if d.2 then tail vertex d.1 else head vertex d.1

/-- The other side of the same triangle at the same corner. -/
def otherCorner (d : (Fin T × Fin 3) × Bool) : (Fin T × Fin 3) × Bool :=
  if d.2 then ((d.1.1, d.1.2 - 1), false) else ((d.1.1, d.1.2 + 1), true)

/-- The turn around the edge of `d`, seen on a small sphere about the end of `d`, counterclockwise
from outside: along a binding directed away from this end it runs backwards in the cyclic order,
along one directed towards it forwards, and at other edges it passes to the other side, if there is
one.  The direction of a binding is that of its thin sides. -/
def TurnsTo (prev : Fin T × Fin 3 → Fin T × Fin 3) (d d' : (Fin T × Fin 3) × Bool) : Prop :=
  dartPoint vertex d' = dartPoint vertex d ∧ edge vertex d'.1 = edge vertex d.1 ∧
    (IsBinding vertex d.1 →
      d'.1 = prev d.1 ∧ (d.2 = true ↔ ¬ IsThick vertex prev d.1) ∨
      d'.1 = prev (prev d.1) ∧ (d.2 = true ↔ IsThick vertex prev d.1)) ∧
    (¬ IsBinding vertex d.1 → d'.1 ≠ d.1 ∨ IsBoundary vertex d.1)

/-- The regions of a small sphere about `v` cut out by the link, traced by crossing a triangle
and turning at the next edge. -/
def LinkFace (prev : Fin T × Fin 3 → Fin T × Fin 3) (v : α) : Type :=
  Quot fun d d' : {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v} =>
    TurnsTo vertex prev (otherCorner d.1) d'.1

/-- The cyclic orders at the edges through `v` are compatible: they make the link of `v` a graph
drawn on a sphere, by Euler's formula for its points, arcs and regions. -/
def IsCompatibleAt (prev : Fin T × Fin 3 → Fin T × Fin 3) (v : α) : Prop :=
  Nat.card (LinkFace vertex prev v) + Nat.card (neighbours vertex v) =
    (Finset.univ.filter fun t => ∃ k, vertex t k = v).card + 2

end Triangulation

open Triangulation

/-- A foam with vertices in `α`, given by a triangulation.  Its data are oriented triangles, for
every side along a binding the side before it in the cyclic order of the three, and a positive
thickness for every facet.  It is required that

* the triangles form a simplicial complex: three different vertices each, no two with the same
  three vertices, and at most three along an edge;
* the two triangles along a regular edge are coherently oriented;
* along a binding one side, the thick one, is directed against the two others, the thin ones, and
  its thickness is the sum of theirs; the thin sides give the binding its direction, and the
  cyclic order is taken with respect to it;
* the link of every vertex is that of one of the local models: a regular point, a binding point,
  a singular point, or a point of the boundary;
* at every vertex the cyclic orders are compatible: they can be drawn on a sphere around it.

In a foam drawn in space the cyclic orders follow the left-hand rule (`GlFoam.Foam.IsEmbedded`),
so that `prev` turns by the right hand.  Reversing all cyclic orders at once keeps them compatible.

See more: robert-wagner-closed-formula-evaluation p.20
See more: robert-wagner-closed-formula-evaluation p.21
Convention: foams are triangulated, glued along sides with equal ends; the cyclic order at a binding is given by its predecessor map `prev`; thicknesses are positive, label 0 left out as the source remarks; no bound N, thicker facets have no colouring; boundary allowed, closed: `IsClosed`. -/
structure Foam (α : Type) [DecidableEq α] where
  /-- The number of triangles. -/
  numTriangles : ℕ
  /-- The vertices of a triangle, in the order of its orientation. -/
  vertex : Fin numTriangles → Fin 3 → α
  /-- The side before in the cyclic order along a binding, and the side itself elsewhere. -/
  prev : Fin numTriangles × Fin 3 → Fin numTriangles × Fin 3
  /-- The three vertices of a triangle differ. -/
  vertex_injective : ∀ t, Function.Injective (vertex t)
  /-- Two triangles do not have the same vertices. -/
  triangle_injective : Function.Injective fun t => Finset.univ.image (vertex t)
  /-- At most three triangles meet along an edge. -/
  sides_le : ∀ s, (sidesAlong vertex s).card ≤ 3
  /-- The two sides along a regular edge are directed oppositely. -/
  regular_opposite : ∀ s s', s ≠ s' → edge vertex s' = edge vertex s → IsRegular vertex s →
    tail vertex s' = head vertex s
  /-- Away from the bindings the cyclic order is trivial. -/
  prev_of_not_binding : ∀ s, ¬ IsBinding vertex s → prev s = s
  /-- Along a binding three steps back in the cyclic order run through the three sides. -/
  prev_of_binding : ∀ s, IsBinding vertex s →
    edge vertex (prev s) = edge vertex s ∧ prev s ≠ s ∧ prev (prev (prev s)) = s
  /-- Along a binding one side is directed against the other two. -/
  exists_thick : ∀ s, IsBinding vertex s →
    IsThick vertex prev s ∨ IsThick vertex prev (prev s) ∨ IsThick vertex prev (prev (prev s))
  /-- The thickness of a facet. -/
  thickness : Facet vertex → ℕ
  /-- Thicknesses are positive. -/
  thickness_pos : ∀ f, 0 < thickness f
  /-- The thick facet at a binding is as thick as the two thin ones together. -/
  flow : ∀ s, IsThick vertex prev s → thickness (facetOf vertex s.1) =
    thickness (facetOf vertex (prev s).1) + thickness (facetOf vertex (prev (prev s)).1)
  /-- Every vertex has the link of a point of a foam. -/
  link : ∀ v ∈ points vertex,
    IsInteriorLink (linkGraph vertex v) ∨ IsBoundaryLink (linkGraph vertex v)
  /-- The cyclic orders around every vertex are compatible. -/
  compatible : ∀ v ∈ points vertex, IsCompatibleAt vertex prev v

namespace Foam

variable {α : Type} [DecidableEq α] (F : Foam α)

/-- The facet of a triangle of a foam. -/
def facet (t : Fin F.numTriangles) : Facet F.vertex := facetOf F.vertex t

/-- The foam is closed: no edge lies on the boundary, every edge being shared by two or three
triangles.

See more: robert-wagner-closed-formula-evaluation p.20
See more: robert-wagner-closed-formula-evaluation p.39 -/
def IsClosed : Prop :=
  ∀ s, ¬ IsBoundary F.vertex s

end Foam

/-- A decorated foam: a foam with, on every facet of thickness `l`, a symmetric polynomial in `l`
variables with integer coefficients.

See more: robert-wagner-closed-formula-evaluation p.24
Convention: decorations need not be homogeneous; the source's homogeneous ones are a special case and span the others. -/
structure DecoratedFoam (α : Type) [DecidableEq α] extends Foam α where
  /-- The decoration of a facet. -/
  decoration : ∀ f : Facet toFoam.vertex,
    MvPolynomial.symmetricSubalgebra (Fin (toFoam.thickness f)) ℤ

end GlFoam
