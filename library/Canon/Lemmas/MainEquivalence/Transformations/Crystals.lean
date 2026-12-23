import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Canon.Lemmas.MainEquivalence.Transformations.ActionFunctor

/-!
# Crystals and transformations of morphisms of prestacks

A transformation of morphisms of prestacks in groupoids, constant on the algebras, gives a
transformation of the pullbacks of crystals along these morphisms, and composites go to composites.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.crystalFunctor`: pullback of crystals as a functor of the
  morphism.

## Main results

* `DerivedGeometry.ClassicalPrestack.crystalFunctor_map_whiskerLeft`: restrictions.
* `DerivedGeometry.ClassicalPrestack.crystalFunctor_map_centre`: elements of the centre.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X Y : ClassicalPrestack k)

/-- Morphisms of prestacks in groupoids, evaluated at points. -/
def valueFunctor : (X.toBasedCategory ⥤ᵇ Y.toBasedCategory) × X.obj ⥤ Y.obj :=
  Functor.uncurry.obj (BasedNatTrans.forgetful X.toBasedCategory Y.toBasedCategory)

/-- The value of a morphism at a point has the algebra of the point. -/
theorem valueFunctor_comp_p : valueFunctor X Y ⋙ Y.p = CategoryTheory.Prod.snd _ _ ⋙ X.p := by
  refine CategoryTheory.Functor.ext (fun z => z.1.w_obj z.2) fun z w φ => ?_
  have h (a : X.obj) : Y.p.map (φ.1.toNatTrans.app a) =
      eqToHom ((z.1.w_obj a).trans (w.1.w_obj a).symm) := by
    have := φ.1.isHomLift' a
    simpa using IsHomLift.fac' Y.p (𝟙 (X.p.obj a)) (φ.1.toNatTrans.app a)
  have hw := Functor.congr_hom w.1.w φ.2
  refine (Y.p.map_comp _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (h z.2) hw).trans ?_
  simp
  rfl

variable {X Y}

/-- A chain of transformations moves a chain of points. -/
def evaluateChain {d : SimplexCategoryᵒᵖ}
    (τ : (nerve (X.toBasedCategory ⥤ᵇ Y.toBasedCategory)).obj d) (x : X.points.obj d) :
    Y.points.obj d :=
  Functor.prod' τ x ⋙ valueFunctor X Y

theorem evaluateChain_pointsProjection {d : SimplexCategoryᵒᵖ}
    (τ : (nerve (X.toBasedCategory ⥤ᵇ Y.toBasedCategory)).obj d) (x : X.points.obj d) :
    Y.pointsProjection.app d (evaluateChain τ x) = X.pointsProjection.app d x :=
  congrArg (Functor.prod' τ x ⋙ ·) (valueFunctor_comp_p X Y)

/-- A constant chain moves points by the morphism. -/
theorem evaluateChain_const (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {d : SimplexCategoryᵒᵖ}
    (x : X.points.obj d) :
    evaluateChain ((nerve _).map (d.unop.const _ 0).op (simplexOfObject F)) x =
      (pointsMap F).app d x :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.id_comp _)

variable (X Y)

/-- The nerve of the morphisms of prestacks in groupoids as maps of de Rham prestacks. -/
def transformationMaps : nerve (X.toBasedCategory ⥤ᵇ Y.toBasedCategory) ⟶
    SimplicialCategory.sHom (deRham X) (deRham Y) where
  app n := ↾fun τ =>
    ⟨{ app := fun m f => ↾fun (z : (deRham X).points.obj m) =>
        (⟨(evaluateChain ((nerve _).map f τ) z.1.1, z.1.2),
          (evaluateChain_pointsProjection _ _).trans z.2⟩ : (deRham Y).points.obj m)
       naturality := fun {m m'} g f => by
        ext z
        refine Subtype.ext (Prod.ext ?_ rfl)
        change evaluateChain ((nerve _).map (f ≫ g) τ) _ = _
        rfl },
      fun m f => rfl⟩
  naturality {n n'} g := by
    ext τ
    rfl

variable [Algebra ℚ k]

/-- Crystals, pulled back along chains of transformations. -/
def transformationAction : (Prestack.QCoh (deRham Y) : SSet.{u + 1}) ⊗
    nerve (X.toBasedCategory ⥤ᵇ Y.toBasedCategory) ⟶ Prestack.QCoh (deRham X) :=
  (Prestack.QCoh (deRham Y) : SSet.{u + 1}) ◁ transformationMaps X Y ≫
    Subcomplex.lift _ (Prestack.range_pullbackAction_le (deRham X) (deRham Y))

/-- The action of one morphism is pullback along it. -/
theorem lift_const_transformationAction (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    CartesianMonoidalCategory.lift (𝟙 (Prestack.QCoh (deRham Y) : SSet.{u + 1}))
        (SSet.const (simplexOfObject F)) ≫ transformationAction X Y =
      Prestack.underlyingPullback (deRhamMap F) := by
  ext n s
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
  apply Functor.HomObj.ext
  funext m f
  ext x
  refine congrArg₂ (fun g (z : (Prestack.dgPoints (deRham Y) : SSet.{u + 1}).obj m) =>
    s.1.1.1.app m g z) (Category.comp_id f).symm
      (?_ : _ = (Prestack.dgPointsMap (deRhamMap F)).app m x)
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl)
  change evaluateChain ((nerve _).map f ((nerve _).map
    (n.unop.const _ 0).op (simplexOfObject F))) _ = _
  rw [← Functor.map_comp_apply, show (n.unop.const ⦋0⦌ 0).op ≫ f = (m.unop.const ⦋0⦌ 0).op from
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
  exact evaluateChain_const F _

/-- **Pullback of crystals as a functor of the morphism** of prestacks in groupoids. -/
def crystalFunctor : (X.toBasedCategory ⥤ᵇ Y.toBasedCategory) ⥤
    hoFunctor.obj (Prestack.QCoh (deRham Y) : SSet.{u + 1}) ⥤
      hoFunctor.obj (Prestack.QCoh (deRham X) : SSet.{u + 1}) :=
  actionFunctor (lift_const_transformationAction X Y)

variable {X Y} {Z : ClassicalPrestack k}

/-- Restriction of morphisms and transformations along a morphism. -/
def precomposition (K : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (Z : ClassicalPrestack k) :
    (Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) ⥤ X.toBasedCategory ⥤ᵇ Z.toBasedCategory where
  obj F := K.comp F
  map τ := BasedCategory.whiskerLeft K τ

/-- Restriction of chains of transformations is pullback of the crystals. -/
theorem whiskerLeft_precomposition_transformationAction
    (K : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    (Prestack.QCoh (deRham Z) : SSet.{u + 1}) ◁ nerveMap (precomposition K Z) ≫
        transformationAction X Z =
      transformationAction Y Z ≫ Prestack.underlyingPullback (deRhamMap K) := by
  ext n s
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
  apply Functor.HomObj.ext
  funext m f
  ext z
  refine congrArg₂ (fun g (y : (Prestack.dgPoints (deRham Z) : SSet.{u + 1}).obj m) =>
    s.1.1.1.1.app m g y) (Category.comp_id f).symm ?_
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl rfl)) rfl)

/-- **Transformations restricted along a morphism** give the restricted transformations. -/
theorem crystalFunctor_map_whiskerLeft (K : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    {F G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} (τ : F ⟶ G)
    (M : hoFunctor.obj (Prestack.QCoh (deRham Z) : SSet.{u + 1})) :
    ((crystalFunctor X Z).map ((precomposition K Z).map τ)).app M =
      ((crystalFunctor X Y).obj K).map (((crystalFunctor Y Z).map τ).app M) := by
  obtain ⟨(M : (Prestack.QCoh (deRham Z) : SSet.{u + 1}) _⦋0⦌), rfl⟩ :=
    HomotopyCategory.mk_surjective M
  exact congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated)
    (Edge.ext (edge_pairedEdge_map (lift_const_transformationAction Y Z)
      (lift_const_transformationAction X Z) (whiskerLeft_precomposition_transformationAction K)
      (Edge.id M) τ))

/-- The centre of the target acts on a morphism. -/
def centreEndomorphisms (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    SingleObj Y.baseCenter ⥤ X.toBasedCategory ⥤ᵇ Y.toBasedCategory where
  obj _ := F
  map γ :=
    let β : Y.baseCenter := γ
    { toNatTrans := { app := fun x => β.1.app (F.obj x)
                      naturality := fun _ _ m => β.1.naturality (F.map m) }
      isHomLift' := fun x => IsHomLift.of_fac _ _ _ (F.w_obj x) (F.w_obj x) (by
        rw [β.2 (F.obj x), Category.id_comp, eqToHom_trans, eqToHom_refl]) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The endomorphism of a morphism by an element of the centre of the target. -/
def centreEndomorphism (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (γ : Y.baseCenter) : F ⟶ F :=
  (centreEndomorphisms F).map (X := SingleObj.star _) (Y := SingleObj.star _) γ

/-- Endomorphisms by elements of the centre, on crystals. -/
theorem transformationAction_app_centreEndomorphism (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (γ : Y.baseCenter) (s : (Prestack.QCoh (deRham Y) : SSet.{u + 1}) _⦋1⦌) :
    (transformationAction X Y).app (op ⦋1⦌) (s, (nerve.edgeMk (centreEndomorphism F γ)).edge) =
      (Prestack.underlyingPullback (deRhamMap F)).app (op ⦋1⦌)
        (Y.centreAction.app (op ⦋1⦌) (s, (MonoidAction.elementEdge γ).edge)) := by
  have h : (nerve.edgeMk (centreEndomorphism F γ)).edge =
      ((ComposableArrows.mk₁ (C := SingleObj Y.baseCenter) (X₀ := SingleObj.star _)
        (X₁ := SingleObj.star _) γ) ⋙ centreEndomorphisms F : ComposableArrows _ 1) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [h]
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
  apply Functor.HomObj.ext
  funext m f
  ext z
  refine congrArg₂ (fun g (y : (Prestack.dgPoints (deRham Y) : SSet.{u + 1}).obj m) =>
    s.1.1.1.app m g y) (Category.comp_id f).symm ?_
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl rfl)) rfl)

/-- **Transformations by elements of the centre** act as these elements. -/
theorem crystalFunctor_map_centre [Quasicategory (Prestack.QCoh (deRham Y) : SSet.{u + 1})]
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (γ : Y.baseCenter)
    (M : hoFunctor.obj (Prestack.QCoh (deRham Y) : SSet.{u + 1})) :
    ((crystalFunctor X Y).map (centreEndomorphism F γ)).app M =
      ((crystalFunctor X Y).obj F).map ((Y.hoCentre γ).app M) := by
  obtain ⟨(M : (Prestack.QCoh (deRham Y) : SSet.{u + 1}) _⦋0⦌), rfl⟩ :=
    HomotopyCategory.mk_surjective M
  exact congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated)
    (Edge.ext (transformationAction_app_centreEndomorphism F γ (Edge.id M).edge))

end DerivedGeometry.ClassicalPrestack

end
