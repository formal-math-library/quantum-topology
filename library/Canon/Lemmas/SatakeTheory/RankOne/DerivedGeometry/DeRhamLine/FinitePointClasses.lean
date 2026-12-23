import Canon.Lemmas.DerivedGeometry.DeRhamLine.PointCategory
import Canon.RingTheory.ReducedQuotient
import Mathlib.CategoryTheory.Elements

/-!
# The points of finite type as elements of the reduced algebras

An isomorphism of an algebra `A` with the reduced quotient of `k[X]` identifies the points of
finite type with the elements of `B ↦ Hom(A, B_red)` over the algebras of finite type: a point
gives the class of its coordinate, and two points are joined along the maps that carry the class
of the one to that of the other.
-/

noncomputable section

universe u

open CategoryTheory Polynomial Opposite

namespace SatakeTheory.RankOne.DerivedGeometry.DeRhamLine

variable {k : Type u} [CommRing k]

variable (k) in
/-- The algebras of finite type. -/
abbrev finiteTypeAlgebras : ObjectProperty (CommAlgCat.{u} k) := fun B => Algebra.FiniteType k B

end SatakeTheory.RankOne.DerivedGeometry.DeRhamLine

end
