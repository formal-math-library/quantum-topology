import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.SectionDescent
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.FinitePoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.Charts

/-!
# Torsors over the points of the projective line, pointed at one

Torsors over the values in a `ℚ`-algebra `R` of the points of finite type of the projective line
restrict to rigidified families on the two charts and glue from them, so between any two with a
given trivialisation at the point one there is exactly one map.  Hence sections of the torsors
over the points and the rational point with trivial value at the rational point form a category
equivalent to a point.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SatakeTheory.RankOne.HopfAlgebra
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.DeRhamLine
  DerivedGeometry.DeRhamLine.LinePoint
open DerivedGeometry.ClassicalPrestack
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : CommAlgCat.{u} k}

/-- The trivial torsor over `R`. -/
abbrev trivialPoint (H : Type u) [CommRing H] [HopfAlgebra k H] (R : CommAlgCat.{u} k) :
    LocallyTrivialTorsor k H :=
  ⟨R, AffineTorsor.trivial k H R, AffineTorsor.isLocallyTrivial_trivial R⟩

end SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

end
