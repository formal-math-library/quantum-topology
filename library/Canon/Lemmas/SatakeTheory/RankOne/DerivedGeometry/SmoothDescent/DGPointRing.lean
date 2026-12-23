import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.PointRing

/-!
# The ring of the point under a dg point

`H₀` of the algebra of a dg point is the ring of its point, the class of a cycle going to its
component, naturally in the dg point.

## Main definitions and results

* `DerivedGeometry.Prestack.dgPoints.pointRingEquiv`;
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- `H₀` of the algebra of a dg point is the ring of the point under it. -/
def dgPoints.pointRingEquiv (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology ≃ₐ[k]
      pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ w) :=
  dgPoints.piZeroEquiv w

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
