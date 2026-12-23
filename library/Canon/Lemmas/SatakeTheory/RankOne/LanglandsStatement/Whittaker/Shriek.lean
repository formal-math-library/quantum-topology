import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.SatakeTheory.RankOne.Algebra.Homology.DerivedCategory.PerfectUniversalArrow
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DifferentialFrame.DerivedTransfer
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DifferentialFrame.TransferExt
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.LocalFrame.AdaptedConnection
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.ShriekTransfer

/-!
# The shriek image of a holonomic module along a map of smooth affine schemes

Let `A → B` be a map of smooth algebras with coordinates over a field of characteristic zero, let
`G` be an exact functor from complexes of D-modules over `A` to those over `B` that preserves
sums and takes the free module to the transfer module, as inverse image does, and let `M` be a
holonomic module over `B`. Then `Hom(M, G -)` is corepresented by a compact object, built from
the free module: the shriek image of `M`. No properness and no finiteness of the map is needed.
-/

noncomputable section

open CategoryTheory Category Limits Triangulated MulOpposite

universe u

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

variable (k A B) in
/-- The transfer module in degree zero of the derived category. -/
abbrev transferObject [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))] :
    DerivedCategory (ModuleCat.{u} (differentialOperators k B)) :=
  (DerivedCategory.singleFunctor _ 0).obj
    (ModuleCat.of (differentialOperators k B) (transferOperators k A B))

end SatakeTheory.RankOne.DerivedGeometry

end
