import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.PointRing
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.LinearComplex
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.ZeroHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.NullHomotopy

/-!
# Quasi-smoothness does not depend on the charts

Every prime of `H₀` of a chart is seen by a point with values in a field. If two charts through
such a point agree near it up to a map bijective on homology, then on a quasi-smooth derived
scheme almost of finite type every chart satisfies the amplitude conditions.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat DirectSum

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

namespace Prestack.AffineChart

open _root_.DerivedGeometry.Prestack

variable {Z : Prestack k}

/-- The components of the point of a chart are `H₀` of its algebra. -/
def piZeroEquiv (y : AffineChart Z) :
    y.algebra.1.zeroHomology ≃ₐ[k]
      pointRing (animatedAlgebras.piZero k) Z.proj y.1.1.1 :=
  dgPoints.piZeroEquiv y.1

end Prestack.AffineChart

end SatakeTheory.RankOne.DerivedGeometry
