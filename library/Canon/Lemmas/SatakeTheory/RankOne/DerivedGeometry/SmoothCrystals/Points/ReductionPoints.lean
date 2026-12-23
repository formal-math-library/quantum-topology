import Canon.DerivedGeometry.PointsFamily
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Points
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.InfinityCat.ElementsBaseNaturality
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.FinitePointClasses

/-!
# Points in reductions as dg points of de Rham prestacks

A classical point of the de Rham prestack of a scheme `X` is an algebra `A` of finite type with a
point of `X` in its reduction.  The reduction of the components of the resolution of `A` is that
reduction, functorially, so for a map `η` from the points of `X` to a prestack `Y` classical points
are dg points of `Y_dR` over the resolved algebras, strictly naturally in `X`, `η` and `Y`.

## Main definitions

* `DerivedGeometry.ReductionPoint X`, with `forget` and `map`: the classical points;
* `DerivedGeometry.resolvedReduction k`, with `resolvedReductionIso`;
* `DerivedGeometry.ReductionPoint.toDgPoints η`: the dg points, with `toDgPoints_natural`;
* `DerivedGeometry.ReductionPoint.toPointsFamily η`: them, as a map of diagrams.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open SatakeTheory.RankOne.DerivedGeometry.DeRhamLine (finiteTypeAlgebras)

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The reduced components of the resolutions of algebras. -/
def resolvedReduction : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k :=
  resolvedSemifree k ⋙ RanContractible.semifreePiZero k ⋙ CommAlgCat.nilradicalReduction k

variable (k) in
/-- The reduced components of the resolution of an algebra are the reduction of the algebra. -/
def resolvedReductionIso : resolvedReduction k ≅ CommAlgCat.nilradicalReduction k :=
  Functor.isoWhiskerRight (resolvedPiZeroIso k) (CommAlgCat.nilradicalReduction k) ≪≫
    Functor.leftUnitor _

omit [Field k] [CharZero k] in
/-- The nerve of a composite. -/
theorem nerveMap_trans {C D E : Type (u + 1)} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    (F : C ⥤ D) (G : D ⥤ E) : nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) :=
  rfl

omit [Field k] [CharZero k] in
/-- Elements along a composite of natural maps. -/
private theorem elementsMap_comp {A : Type (u + 1)} [Category.{u} A] {F G H : A ⥤ Type u}
    (α : F ⟶ G) (β : G ⟶ H) :
    CategoryOfElements.map (α ≫ β) = CategoryOfElements.map α ⋙ CategoryOfElements.map β :=
  rfl

omit [Field k] [CharZero k] in
/-- Elements of a composite along a natural map, projected to the base. -/
private theorem nerveMap_elementsBaseMap_π {A B C : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    [Category.{u} C] (I : A ⥤ B) {T T' : B ⥤ C} (σ : T' ⟶ T) (F : C ⥤ Type u) :
    nerveMap (CategoryOfElements.map (Functor.whiskerRight (Functor.whiskerLeft I σ) F) ⋙
        elementsBaseMap (I ⋙ T) F) ≫ nerveMap (CategoryOfElements.π F) =
      nerveMap (CategoryOfElements.π ((I ⋙ T') ⋙ F) ⋙ I) ≫ nerveMap T :=
  rfl

variable (k) in
/-- On nerves the reduced components of the resolutions are those of the animated algebras. -/
theorem resolvedPoints_reducedPiZero :
    resolvedPoints k ≫ ClosedSupport.dgReducedPiZero k = nerveMap (resolvedReduction k) := by
  refine (Category.assoc (nerveMap (resolvedSemifree k)) _ _).trans ?_
  refine (congrArg (nerveMap (resolvedSemifree k) ≫ ·) ?_).trans
    (nerveMap_trans (resolvedSemifree k)
      (RanContractible.semifreePiZero k ⋙ CommAlgCat.nilradicalReduction k))
  refine Eq.trans ?_ (nerveMap_trans (RanContractible.semifreePiZero k) _)
  rw [← RanContractible.ofNerve_piZero, Category.assoc]
  exact congrArg (CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ ·)
    (Category.assoc (toAnimated k) _ _).symm

/-- The classical points of the de Rham prestack of a scheme: algebras of finite type with a
point of the scheme in their reductions. -/
abbrev ReductionPoint (X : Over (Spec (CommRingCat.of k))) : Type (u + 1) :=
  (((finiteTypeAlgebras k).ι ⋙ CommAlgCat.nilradicalReduction k) ⋙
    (Scheme.schemePoints (CommRingCat.of k)).obj X).Elements

namespace ReductionPoint

variable {X X' : Over (Spec (CommRingCat.of k))}

/-- The algebra of a classical point. -/
abbrev forget (X : Over (Spec (CommRingCat.of k))) : ReductionPoint X ⥤ CommAlgCat.{u} k :=
  CategoryOfElements.π _ ⋙ (finiteTypeAlgebras k).ι

/-- The classical points along a map of schemes. -/
abbrev map (f : X ⟶ X') : ReductionPoint X ⥤ ReductionPoint X' :=
  CategoryOfElements.map (Functor.whiskerLeft ((finiteTypeAlgebras k).ι ⋙
    CommAlgCat.nilradicalReduction k) ((Scheme.schemePoints (CommRingCat.of k)).map f))

omit [CharZero k] in
/-- The identity of schemes keeps the classical points. -/
theorem map_id (X : Over (Spec (CommRingCat.of k))) : map (𝟙 X) = 𝟭 (ReductionPoint X) := by
  rw [map, CategoryTheory.Functor.map_id, Functor.whiskerLeft_id']
  rfl

omit [CharZero k] in
/-- Composites of maps of schemes act by composites. -/
theorem map_comp {X'' : Over (Spec (CommRingCat.of k))} (f : X ⟶ X') (g : X' ⟶ X'') :
    map (f ≫ g) = map f ⋙ map g := by
  rw [map, CategoryTheory.Functor.map_comp, Functor.whiskerLeft_comp]
  exact elementsMap_comp _ _

/-- The nerves of the classical points, as a diagram. -/
def diagram {C : Type*} [Category C] (G : C ⥤ Over (Spec (CommRingCat.of k))) :
    C ⥤ SSet.{u + 1} where
  obj c := nerve (ReductionPoint (G.obj c))
  map f := nerveMap (map (G.map f))
  map_id c := by
    rw [G.map_id, map_id]
    rfl
  map_comp f g := by
    rw [G.map_comp, map_comp]
    exact (nerveMap_trans _ _).symm

variable (X) in
/-- Classical points, read in the reduced components of the resolutions. -/
def toResolved : ReductionPoint X ⥤ (((finiteTypeAlgebras k).ι ⋙ resolvedReduction k) ⋙
    (Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
  CategoryOfElements.map (Functor.whiskerRight
    (Functor.whiskerLeft (finiteTypeAlgebras k).ι (resolvedReductionIso k).inv)
      ((Scheme.schemePoints (CommRingCat.of k)).obj X))

variable (X) in
/-- The point of the scheme of a classical point. -/
def toSchemePoint :
    ReductionPoint X ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements :=
  toResolved X ⋙ elementsBaseMap ((finiteTypeAlgebras k).ι ⋙ resolvedReduction k)
    ((Scheme.schemePoints (CommRingCat.of k)).obj X)

/-- The point of the scheme is natural. -/
theorem map_toSchemePoint (f : X ⟶ X') :
    map f ⋙ toSchemePoint X' =
      toSchemePoint X ⋙ CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f) :=
  map_elementsBaseMap (Functor.whiskerLeft (finiteTypeAlgebras k).ι (resolvedReductionIso k).inv)
    ((Scheme.schemePoints (CommRingCat.of k)).map f)

variable {Y Y' : Prestack k}

variable (η : (schemeOrdinaryPoints k).obj X ⟶ Y.obj)

/-- The classical point of `Y` of a classical point. -/
def toClassicalPoints : nerve (ReductionPoint X) ⟶ (classicalPoints Y.obj).left :=
  nerveMap (toSchemePoint X) ≫ schemeOnClassicalPoints η

/-- Its algebra is the reduced components of the resolution. -/
theorem toClassicalPoints_algebra :
    toClassicalPoints η ≫ classicalPointsAlgebra Y.obj =
      (nerveMap (forget X) ≫ resolvedPoints k) ≫ ClosedSupport.dgReducedPiZero k := by
  rw [Category.assoc, resolvedPoints_reducedPiZero]
  exact (Category.assoc _ _ _).trans ((congrArg (nerveMap (toSchemePoint X) ≫ ·)
    ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))).trans
      (nerveMap_elementsBaseMap_π (finiteTypeAlgebras k).ι (resolvedReductionIso k).inv
        ((Scheme.schemePoints (CommRingCat.of k)).obj X)))

/-- **Classical points are dg points of the de Rham prestack.** -/
def toDgPoints :
    nerve (ReductionPoint X) ⟶ (Prestack.dgPoints (Prestack.deRham Y) : SSet.{u + 1}) :=
  (ClosedSupport.isPullback_dgClassicalPoint Y).lift (toClassicalPoints η)
    (nerveMap (forget X) ≫ resolvedPoints k) (toClassicalPoints_algebra η)

/-- Their algebras are the resolved algebras. -/
theorem toDgPoints_algebra :
    toDgPoints η ≫ Prestack.dgPoints.algebra (Prestack.deRham Y) =
      nerveMap (forget X) ≫ resolvedPoints k :=
  (ClosedSupport.isPullback_dgClassicalPoint Y).lift_snd _ _ _

/-- Their classical points are the given ones. -/
theorem toDgPoints_classical :
    toDgPoints η ≫ ClosedSupport.dgClassicalPoint Y = toClassicalPoints η :=
  (ClosedSupport.isPullback_dgClassicalPoint Y).lift_fst _ _ _

variable {η} {η' : (schemeOrdinaryPoints k).obj X' ⟶ Y'.obj}

/-- The dg points are natural in the scheme, the prestack and the map. -/
theorem toDgPoints_natural (f : X ⟶ X') (g : Y ⟶ Y')
    (h : (schemeOrdinaryPoints k).map f ≫ η' = η ≫ g.hom) :
    nerveMap (map f) ≫ toDgPoints η' =
      toDgPoints η ≫ Prestack.dgPointsMap (Prestack.deRhamMap g) := by
  refine (ClosedSupport.isPullback_dgClassicalPoint Y').hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, toDgPoints_classical,
      ClosedSupport.dgPointsMap_dgClassicalPoint, reassoc_of% (toDgPoints_classical η),
      toClassicalPoints, toClassicalPoints, Category.assoc,
      ← Category.assoc (nerveMap (map f))]
    rw [nerveMap_trans, map_toSchemePoint, ← nerveMap_trans, Category.assoc]
    congr 1
    ext d x
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg CommaMorphism.left h) d) x :)
  · rw [Category.assoc, Category.assoc, toDgPoints_algebra, Prestack.dgPointsMap_algebra,
      toDgPoints_algebra]
    rfl

variable {C : Type (u + 1)} [Category.{u} C] {G : C ⥤ Over (Spec (CommRingCat.of k))}
  {F : C ⥤ Prestack k} (ν : G ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

/-- The dg points of the classical points, as a map of diagrams. -/
def toPointsFamily :
    diagram G ⟶ (F ⋙ Prestack.deRhamFunctor k) ⋙ Prestack.dgPointsFunctor k where
  app c := toDgPoints (ν.app c)
  naturality _ _ f := toDgPoints_natural (G.map f) (F.map f) (ν.naturality f)

end ReductionPoint

end SatakeTheory.RankOne.DerivedGeometry

end
