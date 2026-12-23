import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteReflection
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ClassesDetect
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.FullInclusionClasses
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.InfinityCat.StrictArrows
import Canon.Lemmas.InfinityCat.UnderObjects
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Canon.Lemmas.SSet.HomotopyEdge
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.PointsNerve
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.DiscreteValuedFunctors

/-!
# Models of maps and strict derivations

The animated map of a map `φ` of semifree algebras is joined to the map of a strict derivation by
an invertible edge as soon as their maps of functors of points are isomorphic.

## Main results

* `DerivedGeometry.mapModel φ`: the animated map of `φ`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The animated map given by a map of semifree algebras. -/
def mapModel {X Y : SemifreeObj k} (φ : X.1 ⟶ Y.1) : (animatedAlgebraMaps k) _⦋0⦌ :=
  SSet.diagramVertex (SSet.yonedaEquiv.symm ((toAnimated k).app _ (algebraEdge φ).edge))

end SatakeTheory.RankOne.DerivedGeometry

end
