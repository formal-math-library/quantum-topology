/-
Colourings of foams and the surfaces that they cut out.
-/
import Canon.LinkPoly.FoamEvaluation.Foam
import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Colourings of foams

A colouring gives every facet a set of as many pigments `1, …, N` as its thickness, so that at a
binding the two thin facets share out the pigments of the thick one.  The facets that carry a
pigment `i` make up the monochrome surface of `i`, those that carry exactly one of `i` and `j` the
bichrome surface of `i` and `j`.

## Main definitions

* `GlFoam.Colouring`: the colourings of a foam by `N` pigments.
* `GlFoam.Colouring.monochrome`, `GlFoam.Colouring.bichrome`: the triangles of the two kinds of
  surfaces.
* `GlFoam.Colouring.positiveCircleCount`: the number of positive circles of a pair of pigments.
-/

namespace GlFoam

open Triangulation

variable {α : Type} [DecidableEq α]

/-- A colouring of a foam by the pigments `0, …, N - 1`: every facet gets as many pigments as its
thickness, and at every binding the pigments of the thick facet are those of the two thin ones.
As the thicknesses add up, the two thin facets have no pigment in common.

See more: robert-wagner-closed-formula-evaluation p.21
Convention: the pigment `i + 1` of the source is written `i : Fin N`. -/
def Colouring (N : ℕ) (F : Foam α) : Type :=
  {c : Facet F.vertex → Finset (Fin N) //
    (∀ f, (c f).card = F.thickness f) ∧
      ∀ s, IsThick F.vertex F.prev s →
        c (F.facet (F.prev s).1) ∪ c (F.facet (F.prev (F.prev s)).1) = c (F.facet s.1)}

noncomputable instance (N : ℕ) (F : Foam α) : Fintype (Colouring N F) :=
  haveI : Finite (Colouring N F) := Subtype.finite
  Fintype.ofFinite _

namespace Colouring

variable {N : ℕ} {F : Foam α} (c : Colouring N F)

/-- The pigments of a triangle. -/
def pigments (t : Fin F.numTriangles) : Finset (Fin N) := c.1 (F.facet t)

/-- The monochrome surface of the pigment `i`: the triangles of the facets that carry `i`, with
their edges and vertices.

See more: robert-wagner-closed-formula-evaluation p.21 -/
def monochrome (i : Fin N) : Finset (Fin F.numTriangles) :=
  Finset.univ.filter fun t => i ∈ c.pigments t

/-- The bichrome surface of the pigments `i` and `j`: the triangles of the facets that carry one
of them and not both, with their edges and vertices.

See more: robert-wagner-closed-formula-evaluation p.21 -/
def bichrome (i j : Fin N) : Finset (Fin F.numTriangles) :=
  Finset.univ.filter fun t => ¬ (i ∈ c.pigments t ↔ j ∈ c.pigments t)

/-- The thick side `s` of a binding lies on one of the circles of `i` and `j`: one thin facet
carries `i` and not `j`, the other `j` and not `i`, so that the thick one carries both. -/
def IsCircleSide (i j : Fin N) (s : Fin F.numTriangles × Fin 3) : Prop :=
  IsThick F.vertex F.prev s ∧
    ((i ∈ c.pigments (F.prev s).1 ∧ j ∈ c.pigments (F.prev (F.prev s)).1) ∨
      (j ∈ c.pigments (F.prev s).1 ∧ i ∈ c.pigments (F.prev (F.prev s)).1))

/-- The thick side `s` is positive for `i` and `j`: the thin facet just before it in the cyclic
order carries `j` and the one before that `i`, so that the order is `i`, `j`, `{i, j}`. -/
def IsPositiveSide (i j : Fin N) (s : Fin F.numTriangles × Fin 3) : Prop :=
  j ∈ c.pigments (F.prev s).1 ∧ i ∈ c.pigments (F.prev (F.prev s)).1

/-- The graph of the edges along the circles of `i` and `j`. -/
def circleGraph (i j : Fin N) : SimpleGraph α :=
  SimpleGraph.fromEdgeSet {e | ∃ s, c.IsCircleSide i j s ∧ edge F.vertex s = e}

/-- The number of positive circles of `i` and `j`: of the circles along which the two monochrome
surfaces and the bichrome surface meet, those that consist of bindings at which the cyclic order
of the three facets is `i`, `j`, `{i, j}`, the thick facet carrying both pigments.

See more: robert-wagner-closed-formula-evaluation p.22
See more: robert-wagner-closed-formula-evaluation p.21
Convention: the source defines it for `i < j` in a closed foam; the same definition serves every ordered pair, the positive circles of `(j, i)` being the negative ones of `(i, j)`. -/
noncomputable def positiveCircleCount (i j : Fin N) : ℕ :=
  Set.ncard {C : (c.circleGraph i j).ConnectedComponent |
    (∃ s, c.IsCircleSide i j s ∧
      (c.circleGraph i j).connectedComponentMk (tail F.vertex s) = C) ∧
    ∀ s, c.IsCircleSide i j s →
      (c.circleGraph i j).connectedComponentMk (tail F.vertex s) = C → c.IsPositiveSide i j s}

end Colouring

end GlFoam
