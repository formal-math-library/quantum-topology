/-
The signed complexes of the paths of two families of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.PathComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.TripleHoms

/-!
# The signed complexes of two families of circles

On every marked surface the absolute signs, twisted by a class of degree one of the surface, make
the discs of a path of two families of circles a class complex.  The edges on the lower circles
count for the twist.

## Main definitions

* `RefinedNotions.SignedNaturality.markedRule`: the signs on a marked surface.
* `RefinedNotions.SignedNaturality.circleComplex`: the complex of a path.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality (TupleSystem CircleFamily CirclePath markedDiagram
  markedGenerator)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The absolute signs on the marked surface `Z`, twisted by the map `W` of the surface to the
circle: the edges on the families in `A` count. -/
def markedRule {F : Type} [TopologicalSpace F] [ChartedSpace ℂ F] [Nonempty F] {d : ℕ}
    (W : C(F, Circle)) (Z : MarkedSurface F) (A : Set (Fin d → Circle → Z.Carrier)) :
    SignRule Z.Carrier d :=
  (absoluteRule Z.Carrier d).twist
    (classTwist (W.comp (Z.map.symm.toHomeomorph : C(Z.Carrier, F))) A)

variable {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {S : TupleSystem E} {a b : CircleFamily E}
  {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b}
  {Z : MarkedSurface E.Surface}

/-- **The signed complex** of a path of two families of circles, on the generators in `S`. -/
def circleComplex (W : C(E.Surface, Circle)) (m : Fin E.k) (r : CirclePath S ha hb hx Z) :
    ClassComplex :=
  (markedRule W Z {(markedDiagram (withCircles ha hb hx) Z).lower}).discComplex
    ((markedDiagram (withCircles ha hb hx) Z).w m) r.2.1
    fun x : {x : (withCircles ha hb hx).Generator | x.1 ∈ S a b} =>
      markedGenerator (withCircles ha hb hx) Z x.1

end RefinedNotions.SignedNaturality
