import Canon.Lemmas.AffineGroup.Cohomological.Localization
import Canon.Lemmas.AffineGroup.Torsor.Frame
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.Torsor.HomDerivation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Basic
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.ChartValues
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.DeRhamPoints

/-!
# The points of the charts

The coordinate of the affine line and that of the overlap of the two charts identify their points
over reduced algebras with all elements and with the units, and on the overlap the second
coordinate is the inverse of the first.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

variable (k : Type u) [Field k]

/-- The points of a scheme over the base on algebras. -/
abbrev pointsFunctorOf (X : Over (Spec (CommRingCat.of k))) : CommAlgCat.{u} k ⥤ Type u :=
  (Scheme.schemePoints (CommRingCat.of k)).obj X

end SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

end
