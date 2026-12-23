import Canon.Other.Proofs.CharacterVariety.FockGoncharov.Atlas

/-!
# Integral laminations on a surface with holes

For a surface with holes cut into ideal triangles, a system of disjoint curves without trivial
components has a normal position: apart from curves along edges, inside each triangle it consists
of segments cutting off a corner and of segments from a vertex to the opposite side. These numbers
of segments and curves determine it up to isotopy, and laminations are described through them.

## Main definitions

* `Canon.TriangleGluing.NormalCurveSystem`: systems of curves with integral weights;
* `Canon.TriangleGluing.IntegralALamination`, `Canon.TriangleGluing.IntegralALamination.coord`,
  `Canon.TriangleGluing.integralCoordALaminations`: integral A-laminations, their edge
  coordinates and those with integral coordinates, which stand for the integral tropical points
  of `A_{SL₂,S}` in the identification of Fock and Goncharov (Theorem 12.1);
* `Canon.TriangleGluing.IntegralXLamination`: integral X-laminations.
-/

noncomputable section

namespace Canon.TriangleGluing

open scoped Classical

variable {E F : Type*} (G : TriangleGluing E F)

/-- A system of finitely many disjoint simple curves on the surface of a gluing, closed or joining
holes, none retractable to a hole, each with a positive integral weight: part (a) of an integral
X-lamination (Definition 12.2), put in normal position. `corner (f, n)` segments cut off the
corner of the face `f` between its sides `n` and `n + 1`, `spoke (f, n)` segments run from the
vertex opposite the side `n` to that side, and `edgeArc e` curves run along the edge `e`. A weight
is a number of parallel copies; the segments are disjoint, the numbers of end points on the two
sides of an edge agree, and no closed curve surrounds a hole, that is, each hole has a corner
without a segment.


-/
structure NormalCurveSystem where
  /-- The number of segments that cut off a given corner of a face. -/
  corner : F × Fin 3 → ℕ
  /-- The number of segments that join a given side of a face to its opposite vertex. -/
  spoke : F × Fin 3 → ℕ
  /-- The two sides of an edge meet equally many segments. -/
  matched : ∀ p q : F × Fin 3, G.side p.1 p.2 = G.side q.1 q.2 →
    corner (p.1, p.2 + 2) + spoke p + corner p = corner (q.1, q.2 + 2) + spoke q + corner q
  /-- A segment from a vertex leaves no room for a segment round it or from another vertex. -/
  spoke_disjoint : ∀ f n, spoke (f, n) ≠ 0 →
    corner (f, n + 1) = 0 ∧ spoke (f, n + 1) = 0 ∧ spoke (f, n + 2) = 0
  /-- No closed curve of the system surrounds a hole. -/
  exists_corner_eq_zero : ∀ h : G.Hole, ∃ c, G.holeAt c = h ∧ corner c = 0
  /-- The number of curves running along a given edge. -/
  edgeArc : E → ℕ
  /-- A curve along an edge leaves no room for a curve across it. -/
  edgeArc_disjoint : ∀ p : F × Fin 3, edgeArc (G.side p.1 p.2) ≠ 0 →
    corner (p.1, p.2 + 2) + spoke p + corner p = 0

namespace NormalCurveSystem

variable {G} (l : G.NormalCurveSystem)

/-- The number of points in which the curves meet a given side of a face. -/
def crossings (p : F × Fin 3) : ℕ := l.corner (p.1, p.2 + 2) + l.spoke p + l.corner p

/-- The number of points in which the curves cross an edge: their number on either side. -/
def edgeCrossings [Fintype F] (e : E) : ℕ := (G.incidenceFinset e).sup l.crossings

end NormalCurveSystem

/-- An integral A-lamination: a system of disjoint closed curves without trivial curves, given by
the number of parallel copies of each curve that surrounds no hole, which is a positive weight,
together with an integer weight for the curve around each hole.


-/
structure IntegralALamination extends G.NormalCurveSystem where
  /-- No curve ends at a hole through a face. -/
  spoke_eq_zero : ∀ p, spoke p = 0
  /-- No curve runs along an edge, so all curves are closed. -/
  edgeArc_eq_zero : ∀ e, edgeArc e = 0
  /-- The weight of the curve that surrounds a given hole. -/
  weight : G.Hole → ℤ

namespace IntegralALamination

variable {G} [Fintype F] (l : G.IntegralALamination)

/-- The total weight of the curves crossing an edge, the curve around a hole crossing it once for
each end of the edge at this hole. -/
def edgeWeight (e : E) : ℤ :=
  l.toNormalCurveSystem.edgeCrossings e + ∑ p ∈ G.incidenceFinset e, l.weight (G.holeAt p)

/-- The coordinate of an A-lamination at an edge: half the total weight crossing it.


-/
def coord (e : E) : ℚ := (l.edgeWeight e : ℚ) / 2

end IntegralALamination

/-- The integral A-laminations with integral coordinates: those all of whose edge coordinates are
integers. They form in general a proper subset, as every integral A-lamination has half-integral
coordinates with integral sums round each face.


-/
def integralCoordALaminations [Fintype F] : Set G.IntegralALamination :=
  {l | ∀ e, ∃ a : ℤ, l.coord e = a}

/-- An integral X-lamination: a system of disjoint curves, closed or joining holes, none
retractable to a boundary component, with positive integer weights, and an orientation of each
hole at which some curve of the system ends. The holes in `reversed` are those oriented against
the surface.


-/
structure IntegralXLamination extends G.NormalCurveSystem where
  /-- The holes oriented against the orientation of the surface. -/
  reversed : Set G.Hole
  /-- Only holes at which curves end carry an orientation. -/
  exists_end_of_mem_reversed : ∀ h ∈ reversed,
    (∃ p, G.holeAt (p.1, p.2 + 1) = h ∧ spoke p ≠ 0) ∨
      ∃ p : F × Fin 3, G.holeAt p = h ∧ edgeArc (G.side p.1 p.2) ≠ 0

end Canon.TriangleGluing

end
