import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.BaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.DegreeZero
import Canon.Lemmas.DerivedGeometry.DeRhamLine.PointCategory
import Canon.Lemmas.InfinityCat.CoCartesianSections

/-!
# Tuples of connections as coCartesian sections over the points of finite type

The crystal of connections on the line, read at the points whose algebras are of finite type,
gives each tuple of connections a coCartesian section of the family of modules over the semifree
resolutions of these algebras, compatibly with the positions.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.DeRhamLine

open _root_.DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k]

/-- The points whose algebras are of finite type. -/
abbrev finitePoints : ObjectProperty (LinePoint k) := fun z => Algebra.FiniteType k z.alg

end SatakeTheory.RankOne.DerivedGeometry.DeRhamLine
