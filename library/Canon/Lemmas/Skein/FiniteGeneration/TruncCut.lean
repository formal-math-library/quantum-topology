/-
Truncated cuts of two-dimensional bordisms: the invariant behind the cut systems of surfaces.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Skein.FiniteGeneration.CutSystem
import Canon.Manifold.HalfLine

/-!
# Truncated cuts of two-dimensional bordisms

A cut system of the interior of a two-dimensional bordism `W` is built by induction over the
generation of the bordisms from mapping cylinders, discs and pairs of pants.  The invariant of the
induction is a *truncated cut*: a piece of a cut system, without rays, which covers `W` minus the
open collars of some depths of its two ends, and whose vertices on the two circles of truncation
include the *feet*, finitely many marked points of the end circles which cut them into arcs.
The collars themselves, and the two sides of the seam of a gluing, are then cut as products of an
interval with the arcs of the end circles.

## Main definitions

* `Skein.ArcSystem N Q`: the closed one-manifold `N` is cut at the points of `Q` into finitely
  many arcs, each given by a chart of the line.
* `Skein.IsBand I c J`: the map `c : ℝ × N → F` is, over the open set `J` of levels, an
  injective local diffeomorphism: a band around the level circles `c ({s} × N)`, `s ∈ J`.
* `BordismB.collarBand`: a collar of an end of a bordism, with a real first coordinate.
* `BordismB.TruncCut W`: a truncated cut of the two-dimensional bordism `W`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

/-- The one-manifold `N` is **cut into arcs** at the points of `Q`, its *feet*: there are
finitely many *arcs*, each given by a chart `θ : ℝ → N` of the line (an injective local
diffeomorphism), the arc being the image of the open interval `(-1, 1)`, such that the arcs are
pairwise disjoint and disjoint from `Q`, the two end points `θ (-1)` and `θ 1` of every arc are
feet, the arcs together with the feet cover `N`, and every foot is the end point `θ 1` of exactly
one arc. -/
structure ArcSystem (N : Type*) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
    (Q : Set N) where
  /-- The type of the arcs. -/
  Arc : Type
  /-- There are finitely many arcs. -/
  [finiteArc : Finite Arc]
  /-- The chart of the line around an arc. -/
  arc : Arc → ℝ → N
  /-- The charts are injective. -/
  injective_arc : ∀ a, Injective (arc a)
  /-- The charts are local diffeomorphisms. -/
  isLocalDiffeomorph_arc : ∀ a, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (arc a)
  /-- Different arcs are disjoint. -/
  disjoint_arc : ∀ a b, a ≠ b → Disjoint (arc a '' Ioo (-1) 1) (arc b '' Ioo (-1) 1)
  /-- The arcs contain no foot. -/
  disjoint_feet : ∀ a, Disjoint (arc a '' Ioo (-1) 1) Q
  /-- The first end point of an arc is a foot. -/
  arc_neg_one_mem : ∀ a, arc a (-1) ∈ Q
  /-- The second end point of an arc is a foot. -/
  arc_one_mem : ∀ a, arc a 1 ∈ Q
  /-- The feet and the arcs cover the manifold. -/
  union_iUnion_arc : Q ∪ ⋃ a, arc a '' Ioo (-1) 1 = univ
  /-- Every foot is the second end point of exactly one arc. -/
  existsUnique_arc_one : ∀ q ∈ Q, ∃! a, arc a 1 = q

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]

/-- The map `c : ℝ × N → F` is a **band** over the set `J` of levels: `J` is open, and on
`J × N` the map `c` is injective and a local diffeomorphism.  The circles `c ({s} × N)`, `s ∈ J`,
are the levels of the band. -/
structure IsBand (c : ℝ × N → F) (J : Set ℝ) : Prop where
  /-- The set of levels is open. -/
  isOpen : IsOpen J
  /-- The band is injective over the levels. -/
  injOn : InjOn c (J ×ˢ univ)
  /-- The band is a local diffeomorphism over the levels. -/
  isLocalDiffeomorphAt : ∀ p : ℝ × N, p.1 ∈ J →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) I ∞ c p

end Skein

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- A collar of an end `L` of a bordism, read with a real first coordinate: the point `(s, y)`
goes to the point of the collar at depth `max s 0` over `y`. -/
def collarBand {X L : Type*} (collar : EuclideanHalfSpace 1 × L → X) (p : ℝ × L) : X :=
  collar (Manifold.halfLineMk p.1, p.2)

/-- A **truncated cut** of the two-dimensional bordism `W`: depths `depthIn`, `depthOut > 0` of
the collars of the two ends; the end circles cut into arcs at the feet `feetIn`, `feetOut`; and a
piece of a cut system, without rays, which covers exactly the complement of the open collars of
these depths, such that for every foot `q` the point at the depth of truncation over `q` is a
vertex of the piece. -/
structure TruncCut (W : BordismB M N) where
  /-- The depth at which the collar of the incoming end is cut off. -/
  depthIn : ℝ
  /-- The depth at which the collar of the outgoing end is cut off. -/
  depthOut : ℝ
  /-- The depth of the incoming end is positive. -/
  depthIn_pos : 0 < depthIn
  /-- The depth of the outgoing end is positive. -/
  depthOut_pos : 0 < depthOut
  /-- The feet on the incoming end. -/
  feetIn : Set M.carrier
  /-- The feet on the outgoing end. -/
  feetOut : Set N.carrier
  /-- The arcs of the incoming end between the feet. -/
  arcsIn : Skein.ArcSystem M.carrier feetIn
  /-- The arcs of the outgoing end between the feet. -/
  arcsOut : Skein.ArcSystem N.carrier feetOut
  /-- The cells and the edges. -/
  piece : Skein.CutPiece (𝓡∂ 2) W.carrier
  /-- No edge is a ray. -/
  ray_eq_false : ∀ a, piece.ray a = false
  /-- The piece covers the complement of the open collars. -/
  carrier_eq : piece.carrier =
    (W.inCollar '' {p | p.1.1 0 < depthIn} ∪ W.outCollar '' {p | p.1.1 0 < depthOut})ᶜ
  /-- The points of the incoming circle of truncation over the feet are vertices. -/
  isVertex_inCollar : ∀ q ∈ feetIn, piece.IsVertex (W.inCollar (Manifold.halfLineMk depthIn, q))
  /-- The points of the outgoing circle of truncation over the feet are vertices. -/
  isVertex_outCollar : ∀ q ∈ feetOut,
    piece.IsVertex (W.outCollar (Manifold.halfLineMk depthOut, q))

end BordismB
