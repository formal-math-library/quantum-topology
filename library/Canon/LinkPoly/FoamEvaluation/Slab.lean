/-
Foams between two plane webs.
-/
import Canon.LinkPoly.FoamEvaluation.Embedded
import Canon.LinkPoly.FoamEvaluation.Web
import Mathlib.Topology.Order.Real

/-!
# Foams between webs

A foam from a web `Γ₀` to a web `Γ₁` lies in the slab `ℝ² × [0, 1]`, meets the two bounding planes
exactly in `Γ₀` and `Γ₁`, and is a product near them.  Foams from the empty web to a web span the
state space of the web, and foams from the empty web to itself are closed.

## Main definitions

* `GlFoam.Foam.HasLowerCollar`, `GlFoam.Foam.HasUpperCollar`: the foam is a product near a plane.
* `GlFoam.FoamBetween`: a decorated foam between two webs.
-/

namespace GlFoam

open Triangulation

/-- The fan of four triangles at the centre of the upright rectangle over the segment from `a` to
`b`, between the heights `z` and `z'`: the side at height `z` is directed from `a` to `b`, and the
others follow it round the rectangle. -/
noncomputable def collarFan (a b : ℝ × ℝ) (z z' : ℝ) : Fin 4 → Fin 3 → (ℝ × ℝ) × ℝ :=
  ![![(a, z), (b, z), ((1 / 2 : ℝ) • (a + b), (z + z') / 2)],
    ![(b, z), (b, z'), ((1 / 2 : ℝ) • (a + b), (z + z') / 2)],
    ![(b, z'), (a, z'), ((1 / 2 : ℝ) • (a + b), (z + z') / 2)],
    ![(a, z'), (a, z), ((1 / 2 : ℝ) • (a + b), (z + z') / 2)]]

namespace Foam

/-- Near the height `0` the foam is the product `Γ × [0, ε]`: over every segment of `Γ` it has the
four triangles of the fan of the rectangle between the heights `0` and `ε`, of the thickness of
the segment and oriented so that the bottom side runs against it, and no other triangle has a
vertex at height `0`. -/
def HasLowerCollar (F : Foam ((ℝ × ℝ) × ℝ)) (Γ : PlaneWeb) (ε : ℝ) : Prop :=
  ∃ fan : Fin Γ.numEdges × Fin 4 → Fin F.numTriangles,
    (∀ e j, F.thickness (F.facet (fan (e, j))) = Γ.thickness e ∧
      ∃ r, ∀ k, F.vertex (fan (e, j)) (k + r) = collarFan (Γ.head e) (Γ.tail e) 0 ε j k) ∧
    ∀ t k, (F.vertex t k).2 = 0 → t ∈ Set.range fan

/-- Near the height `1` the foam is the product `Γ × [1 - ε, 1]`: over every segment of `Γ` it has
the four triangles of the fan of the rectangle between the heights `1` and `1 - ε`, of the
thickness of the segment and oriented so that the top side runs along it, and no other triangle
has a vertex at height `1`. -/
def HasUpperCollar (F : Foam ((ℝ × ℝ) × ℝ)) (Γ : PlaneWeb) (ε : ℝ) : Prop :=
  ∃ fan : Fin Γ.numEdges × Fin 4 → Fin F.numTriangles,
    (∀ e j, F.thickness (F.facet (fan (e, j))) = Γ.thickness e ∧
      ∃ r, ∀ k, F.vertex (fan (e, j)) (k + r) = collarFan (Γ.tail e) (Γ.head e) 1 (1 - ε) j k) ∧
    ∀ t k, (F.vertex t k).2 = 1 → t ∈ Set.range fan

end Foam

/-- A decorated foam from the web `bottom` to the web `top`: a decorated foam in the slab
`ℝ² × [0, 1]` that near the two bounding planes is the product of the bottom web, reversed, and of
the top web with an interval, and whose boundary lies in these planes.

See more: robert-wagner-closed-formula-evaluation p.39
Convention: piecewise linear form: foams come triangulated, the products in fans over the segments of the webs, and a term is a representative of the source's foam with boundary; its classes up to boundary-fixing isotopy are taken in the state spaces, where moving the vertices of a foam with the boundary fixed keeps its class (`StateSpace.foamClass_moved`). -/
structure FoamBetween (bottom top : PlaneWeb) extends DecoratedFoam ((ℝ × ℝ) × ℝ) where
  /-- The foam lies in space. -/
  embedded : toFoam.IsEmbedded id
  /-- The foam lies in the slab. -/
  mem_slab : ∀ v ∈ points toFoam.vertex, v.2 ∈ Set.Icc (0 : ℝ) 1
  /-- Near the lower plane the foam is the product of the bottom web with an interval. -/
  lower_collar : ∃ ε ∈ Set.Ioo (0 : ℝ) 1, toFoam.HasLowerCollar bottom ε
  /-- Near the upper plane the foam is the product of the top web with an interval. -/
  upper_collar : ∃ ε ∈ Set.Ioo (0 : ℝ) 1, toFoam.HasUpperCollar top ε
  /-- The boundary lies in the two planes. -/
  boundary_mem_planes : ∀ s, IsBoundary toFoam.vertex s →
    ((tail toFoam.vertex s).2 = 0 ∧ (head toFoam.vertex s).2 = 0) ∨
      ((tail toFoam.vertex s).2 = 1 ∧ (head toFoam.vertex s).2 = 1)

end GlFoam
