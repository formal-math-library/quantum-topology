import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.LiftedFamily

/-!
# K-flat complexes on a scheme with its points

The K-flat complexes on one scheme, as tuples of length one, make pairs with the affine points and
with the lifted points of the scheme. At affine points these are the chains of tuples with points
that come from the category of pairs of a point and a complex.

## Main definitions and results

* `DerivedGeometry.TuplePoint.single`: a complex with a point, as a tuple with a point.
* `DerivedGeometry.pointPairs.single`, with `single_toTuplePoint`: the pairs at affine points.
* `DerivedGeometry.liftedPairs.single`, with `single_toPointPairs` and `single_toQCohPairs`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- The pairs of an affine point of a scheme and a K-flat complex on it. -/
abbrev PointComplex (X : P.FullSubcategory) : Type (u + 1) :=
  ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ×
    (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory

/-- A chain of points and a chain of complexes make a chain of pairs. -/
def pointComplexes (X : P.FullSubcategory) :
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
        nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      nerve (PointComplex X) where
  app _ := ↾fun x => Functor.prod' x.1 x.2
  naturality _ _ _ := rfl

/-- A K-flat complex with an affine point of its scheme, as a tuple with a point. -/
def TuplePoint.single (hP : P ≤ qcsSchemes k) (X : P.FullSubcategory) :
    PointComplex X ⥤ TuplePoint hP where
  obj z :=
    { left := (Scheme.KFlatTuple.single X).obj z.2
      right := z.1.1
      hom := (ObjectProperty.homMk z.1.2).op }
  map θ :=
    { left := (Scheme.KFlatTuple.single X).map θ.2
      right := θ.1.1
      w := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ ((Category.comp_id _).trans θ.1.2.symm)) }
  map_id z := CommaMorphism.ext ((Scheme.KFlatTuple.single X).map_id z.2) rfl
  map_comp θ θ' := CommaMorphism.ext ((Scheme.KFlatTuple.single X).map_comp θ.2 θ'.2) rfl

namespace pointPairs

theorem range_single_le (X : P.FullSubcategory) :
    Subcomplex.range (lift
        (snd _ _ ≫ nerveMap (Scheme.KFlatTuple.single X))
        (fst ((affinePointsDiagram P).obj X) _ ≫
          diagramMappingSimplex.inclusion (affinePointsDiagram P) X)) ≤ pointPairs P := by
  rintro d _ ⟨x, rfl⟩
  rfl

/-- The pairs of points of a scheme and chains of complexes on it. -/
def single (X : P.FullSubcategory) :
    (affinePointsDiagram P).obj X ⊗
        nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      (pointPairs P : SSet.{u + 1}) :=
  Subcomplex.lift _ (range_single_le X)

/-- A chain of complexes on one scheme with a chain of points of the scheme. -/
theorem chain_single (hP : P ≤ qcsSchemes k) (X : P.FullSubcategory) {n : ℕ}
    (σ : ComposableArrows (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory n)
    (s : ComposableArrows ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements n) :
    chain hP (σ ⋙ Scheme.KFlatTuple.single X) s =
      Functor.prod' s σ ⋙ TuplePoint.single hP X := by
  let F := Functor.prod' s σ ⋙ TuplePoint.single hP X
  let η : (σ ⋙ Scheme.KFlatTuple.single X) ⋙ tupleSchemes hP ⟶
      (s ⋙ CategoryOfElements.π _) ⋙ affineSchemes k :=
    { app := fun i => (F.obj i).hom
      naturality := fun _ _ g => (F.map g).w }
  have e : pointsAt hP (σ ⋙ Scheme.KFlatTuple.single X) s = η :=
    NatTrans.ext (funext fun i => Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
      (Category.comp_id _)))
  exact congrArg (chainOfNatTrans hP _ _) e

/-- Their chains of tuples with points are those of the pairs of a point and a complex. -/
theorem single_toTuplePoint (hP : P ≤ qcsSchemes k) (X : P.FullSubcategory) :
    single X ≫ toTuplePoint P hP = pointComplexes X ≫ nerveMap (TuplePoint.single hP X) := by
  ext d ⟨s, σ⟩
  exact chain_single hP X σ s

end pointPairs

namespace liftedPairs

variable [Algebra ℚ k] (D : DiscreteHomotopy k) (F : P.FullSubcategory ⥤ Prestack k)
  (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

theorem range_single_le (X : P.FullSubcategory) :
    Subcomplex.range (lift
        (snd _ _ ≫ nerveMap (Scheme.KFlatTuple.single X))
        (fst ((liftedPoints D F η).obj X) _ ≫
          diagramMappingSimplex.inclusion (liftedPoints D F η) X)) ≤ liftedPairs D F η := by
  rintro d _ ⟨x, rfl⟩
  rfl

/-- The pairs of lifted points of a scheme and chains of complexes on it. -/
def single (X : P.FullSubcategory) :
    (liftsAt D F η X : SSet.{u + 1}) ⊗
        nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      (liftedPairs D F η : SSet.{u + 1}) :=
  Subcomplex.lift _ (range_single_le D F η X)

/-- Forgetting the lifts gives the pairs at affine points. -/
theorem single_toPointPairs (X : P.FullSubcategory) :
    single D F η X ≫ toPointPairs D F η =
      (liftedPoints.source D F η).app X ▷ _ ≫ pointPairs.single X :=
  rfl

/-- As pairs with dg points of the stack they are the pairs over the scheme. -/
theorem single_toQCohPairs (X : P.FullSubcategory)
    {s : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶
      kFlatFibre X}
    (hs : s ≫ (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι =
      nerveMap (Scheme.KFlatTuple.single X)) :
    single D F η X ≫ toQCohPairs D F η =
      (liftedPoints.toDgPointsAt D F η X ⊗ₘ s) ≫
        pairsOver Scheme.KFlatTuple.proj F X := by
  rw [← cancel_mono (familyPairs (Scheme.KFlatTuple.proj (P := P)) F).ι]
  simp only [Category.assoc, pairsOver, Subcomplex.lift_ι]
  ext d ⟨t, σ⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs d) σ).symm
  · rfl

end liftedPairs

end SatakeTheory.RankOne.DerivedGeometry

end
