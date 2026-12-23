import Canon.Lemmas.DerivedGeometry.SpecRestrictedPoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.ConnectionSections
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.FinitePointClasses
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.ReductionClass

/-!
# The points of finite type among those of the de Rham prestack

For an animated algebra `A` equivalent to the discrete `k[X]` and an isomorphism of its
components with the reduced quotient of `k[X]`, the points of finite type are, up to equivalence,
the points of the de Rham prestack of `Spec A` over algebras of finite type, with classes given by
the coordinates.  A transport of such a point with the class of the quotient by the nilradical is
joined to the image of the identity point.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet
  InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.DeRhamLine

open _root_.DerivedGeometry
open Prestack animatedAlgebras

variable {k : Type u} [Field k]

/-- The embedding of the algebras of finite type in the animated algebras. -/
abbrev finiteTypeEmbedding (k : Type u) [Field k] :
    (nerve (finiteTypeAlgebras k).FullSubcategory : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  nerveMap (finiteTypeAlgebras k).ι ≫ ofAlgebraFunctor k

/-- The points of a de Rham prestack over an algebra, as points over the reduced components. -/
abbrev toReducedPoint (Y : Prestack k) : (deRham Y).points ⟶ Y.points :=
  (fibreProduct Y.proj (reducedPoints k)).ι ≫ fst _ _

end SatakeTheory.RankOne.DerivedGeometry.DeRhamLine

end
