import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.ChainPoints

/-!
# The family of modules of K-flat tuples at classical points

Pulling tuples of K-flat complexes back to the affine points of their schemes and replacing global
sections by semifree modules gives a family of modules over the pairs of a chain of tuples and a
chain of points, over the resolved algebras and the positions.

## Main definitions and results

* `DerivedGeometry.pointPairs.algebra`: the resolved algebras of the points;
* `DerivedGeometry.pointPairs.family`, with `family_proj`: the family.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.pointPairs

open _root_.DerivedGeometry

/-- The algebras of a chain of points. -/
def algebras {k : Type u} [CommRing k] (P : ObjectProperty (Over (Spec (CommRingCat.of k)))) :
    diagramMappingSimplex (affinePointsDiagram P) ⟶ nerve (CommAlgCat.{u} k) where
  app d := ↾fun x => x.2 ⋙ CategoryOfElements.π _
  naturality _ _ _ := rfl

variable {k : Type u} [Field k] [CharZero k] (P : ObjectProperty (Over (Spec (CommRingCat.of k))))
  (hP : P ≤ qcsSchemes k) (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))

/-- The resolved algebras of the points. -/
def algebra : (pointPairs P : SSet.{u + 1}) ⟶ DGAlgebra k :=
  (pointPairs P).ι ≫ snd _ _ ≫ algebras P ≫ resolvedPoints k

/-- **The family of modules at classical points.** -/
def family : (pointPairs P : SSet.{u + 1}) ⟶ moduleFamily k :=
  toTuplePoint P hP ≫ TuplePoint.family hP c

/-- The chains of tuples with points have the algebras and positions of the pairs. -/
theorem toTuplePoint_pairs :
    toTuplePoint P hP ≫ nerveMap (TuplePoint.base hP) ≫ (affinePairs k).hom =
      lift ((pointPairs P).ι ≫ snd _ _ ≫ algebras P)
        ((pointPairs P).ι ≫ fst _ _ ≫
          operatorToNFin (Scheme.KFlatTuple.proj.{u} (P := P))) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact congrArg (fun F : ComposableArrows (CommAlgCat.{u} k × FinPtd.{u + 1}) d.unop.len =>
    (F ⋙ CategoryTheory.Prod.fst _ _, F ⋙ CategoryTheory.Prod.snd _ _))
    (toTuplePoint_base P hP x)

/-- The family lies over the resolved algebras and the positions. -/
theorem family_proj :
    family P hP c ≫ moduleFamilyProj k =
      lift (algebra P) ((pointPairs P).ι ≫ fst _ _ ≫
        operatorToNFin (Scheme.KFlatTuple.proj.{u} (P := P))) := by
  rw [family, Category.assoc, TuplePoint.family_proj, reassoc_of% (toTuplePoint_pairs P hP),
    lift_whiskerRight]
  simp only [algebra, Category.assoc]

end SatakeTheory.RankOne.DerivedGeometry.pointPairs

end
