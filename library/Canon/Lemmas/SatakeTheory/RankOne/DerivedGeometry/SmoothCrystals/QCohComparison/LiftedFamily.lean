import Canon.DerivedGeometry.CrystalComparison
import Canon.Lemmas.InfinityCat.MappingSimplexPairs
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.LiftedPoints

/-!
# The family of modules of K-flat tuples at lifted points

Pairs of a chain of tuples of K-flat complexes and a chain of lifted points of its last scheme map
to the pairs with affine points and to the pairs with dg points of the stacks; the family of
modules at affine points lies over both, on the same algebras and positions.  A family on the pairs
with dg points extending it is a family of quasi-coherent sheaves compatible with pullback.

## Main definitions and results

* `DerivedGeometry.liftedPairs`, with `toPointPairs` and `toQCohPairs`;
* `DerivedGeometry.liftedPairs.family`, with `family_proj`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (D : DiscreteHomotopy k) (F : P.FullSubcategory ⥤ Prestack k)
  (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

/-- The pairs of a chain of tuples and a chain of lifted points of its last scheme. -/
abbrev liftedPairs :
    (nerve (Scheme.KFlatTuple P) ⊗ diagramMappingSimplex (liftedPoints D F η)).Subcomplex :=
  fibreProduct (operatorToBase (Scheme.KFlatTuple.proj.{u} (P := P)))
    (diagramMappingSimplex.base _)

namespace liftedPairs

/-- Forgetting the lifts. -/
def toPointPairs : (liftedPairs D F η : SSet.{u + 1}) ⟶ (pointPairs P : SSet.{u + 1}) :=
  diagramMappingSimplex.pairsMap (liftedPoints.source D F η)

/-- The pairs with dg points of the stacks. -/
def toQCohPairs : (liftedPairs D F η : SSet.{u + 1}) ⟶ qcohPairs F :=
  diagramMappingSimplex.pairsMap (liftedPoints.toDgPoints D F η)

end liftedPairs

end SatakeTheory.RankOne.DerivedGeometry

namespace SatakeTheory.RankOne.DerivedGeometry.liftedPairs

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (hP : P ≤ qcsSchemes k) (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
  (D : DiscreteHomotopy k) (F : P.FullSubcategory ⥤ Prestack k)
  (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

/-- **The family of modules at lifted points.** -/
def family : (liftedPairs D F η : SSet.{u + 1}) ⟶ moduleFamily k :=
  toPointPairs D F η ≫ pointPairs.family P hP c

/-- It lies over the algebras and positions of the pairs with dg points. -/
theorem family_proj :
    family hP c D F η ≫ moduleFamilyProj k =
      toQCohPairs D F η ≫
        lift ((familyPairs (Scheme.KFlatTuple.proj.{u} (P := P)) F).ι ≫ snd _ _ ≫
            Prestack.pointsFamily.algebra F)
          ((familyPairs (Scheme.KFlatTuple.proj.{u} (P := P)) F).ι ≫ fst _ _ ≫
            operatorToNFin (Scheme.KFlatTuple.proj.{u} (P := P))) := by
  rw [family, Category.assoc, pointPairs.family_proj, comp_lift, comp_lift]
  congr 1

end SatakeTheory.RankOne.DerivedGeometry.liftedPairs

end
