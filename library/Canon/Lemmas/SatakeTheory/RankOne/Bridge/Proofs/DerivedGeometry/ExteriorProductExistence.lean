import Canon.Bridge.Proofs.InfinityCat.SelfModule.Basic
import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.FibrewiseTrivialFibration
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.EdgeFamilies
import Canon.Lemmas.InfinityCat.Monadicity.Deformation
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows

/-!
# Exterior products of quasi-coherent sheaves exist

For any maps `p : Z ⟶ X` and `q : Z ⟶ Y` of prestacks there is an exterior product
`(F, G) ↦ p^* F ⊗ q^* G`, bilinear over the complexes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Maps to the point are unique. -/
theorem comp_toPoint {X Z : Prestack k} (p : Z ⟶ X) : p ≫ toPoint X = toPoint Z :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Hom.points_proj p))

end SatakeTheory.RankOne.DerivedGeometry.Prestack
