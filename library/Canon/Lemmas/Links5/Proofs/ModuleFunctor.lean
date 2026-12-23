/-
The categories of cocontinuous module functors of the chapter and of the proofs are equivalent as
bimodule categories.
-/
import Canon.Bridge.Proofs.PrTensor.Cells
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.CompositionBalanced
import Canon.Published5.CocontinuousModuleFunctor.Composition
import Canon.Published5.CocontinuousModuleFunctor.Unit

/-!
# Two categories of cocontinuous module functors

For bimodule categories `M` and `N` in the presentable setting the cocontinuous module functors
`Published5.CocontinuousModuleFunctor M N` and those of `Canon.CocontinuousModuleFunctor` are the
same: `toOther M N` is an equivalence that keeps the underlying functors, the isomorphisms
`F (c ⊙ₗ m) ≅ c ⊙ₗ F m` and the underlying natural transformations. It carries each outer action to
the other one through isomorphisms with identity components. The bimodule category of the second
part of the library is a copy with small sets of morphisms, and `bimoduleToShrink M N` is the equivalence with
it as a functor of bimodule categories.
-/

open CategoryTheory Limits MonoidalCategory Canon.Bridge.PrTensorCells
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

namespace Links5

universe u

variable {k : Type u} [Field k] {C D E : PrTensor.TensCat k}

section Instances

variable (M : PrTensor.BimodCatB C D)

/-- A bimodule category of the presentable setting in the sense of `Canon.BimoduleCategory`. -/
instance otherBimodule : Canon.BimoduleCategory k C.carrier D.carrier M.carrier :=
  bimoduleCategory M

instance (d : D.carrier) :
    PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M.carrier d) :=
  (M.rightAction_bilinear.1 d).2.2

instance (m : M.carrier) :
    PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft D.carrier m) :=
  (M.rightAction_bilinear.2 m).2.2

instance (c : C.carrier) :
    PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft M.carrier c) :=
  (M.leftAction_bilinear.1 c).2.2

instance : HasColimitsOfSize.{u, u} M.carrier := by
  obtain ⟨κ, _, _⟩ := M.isLocallyPresentable.exists_cardinal
  infer_instance

instance : Canon.IsBilinearAction k C.carrier M.carrier where
  add_actionHomLeft _ _ m :=
    have := (M.leftAction_bilinear.2 m).1
    (MonoidalLeftAction.actionRight C.carrier m).map_add
  smul_actionHomLeft r _ _ f m :=
    have := (M.leftAction_bilinear.2 m).2.1
    (MonoidalLeftAction.actionRight C.carrier m).map_smul r f
  actionHomRight_add c _ _ _ _ :=
    have := (M.leftAction_bilinear.1 c).1
    (MonoidalLeftAction.actionLeft M.carrier c).map_add
  actionHomRight_smul r c _ _ f :=
    have := (M.leftAction_bilinear.1 c).2.1
    (MonoidalLeftAction.actionLeft M.carrier c).map_smul r f

end Instances

variable (M : PrTensor.BimodCatB C D) (N : PrTensor.BimodCatB C E)

/-- The functor that sends a cocontinuous module functor to the same functor, with the same
isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`, as an object of `Canon.CocontinuousModuleFunctor`. -/
noncomputable def toOther : Published5.CocontinuousModuleFunctor M N ⥤
    Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier where
  obj F := .of F.functor ⟨F.isCocontinuousLinear.1, F.isCocontinuousLinear.2.1,
    F.isCocontinuousLinear.2.2⟩
  map η := ObjectProperty.homMk ⟨Published5.CocontinuousModuleFunctor.natTrans η, fun c m =>
    (Published5.CocontinuousModuleFunctor.isLeftModuleTransformation η c m).symm⟩
  map_id F := Canon.CocontinuousModuleFunctor.hom_ext fun m =>
    NatTrans.congr_app (Published5.CocontinuousModuleFunctor.natTrans_id F) m
  map_comp η θ := Canon.CocontinuousModuleFunctor.hom_ext fun m =>
    NatTrans.congr_app (Published5.CocontinuousModuleFunctor.natTrans_comp η θ) m

instance : (toOther M N).Faithful where
  map_injective h := Published5.CocontinuousModuleFunctor.hom_ext fun m =>
    congrArg (fun α => Canon.CocontinuousModuleFunctor.app α m) h

instance : (toOther M N).Full where
  map_surjective {F G} α :=
    ⟨Published5.CocontinuousModuleFunctor.homMk α.hom.natTrans fun c m => (α.hom.comm c m).symm,
      Canon.CocontinuousModuleFunctor.hom_ext fun m => NatTrans.congr_app
        (Published5.CocontinuousModuleFunctor.natTrans_homMk (F := F) (G := G) _ _) m⟩

instance : (toOther M N).EssSurj where
  mem_essImage φ := ⟨{
    functor := φ.obj.functor
    leftLinear := φ.obj.leftLinear
    isCocontinuousLinear := ⟨φ.obj.additive, φ.obj.linear, φ.property⟩ }, ⟨Iso.refl φ⟩⟩

/-- The two categories of cocontinuous module functors are equivalent. -/
instance isEquivalence_toOther : (toOther M N).IsEquivalence where

instance :
    LocallySmall.{u} (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier) :=
  locallySmall_of_faithful (toOther M N).inv

variable {M N}

/-- The left actions on module functors agree: the isomorphism has identity components. -/
noncomputable def actionLeftIso (d : D.carrier) (F : Published5.CocontinuousModuleFunctor M N) :
    (toOther M N).obj (d ⊙ₗ F) ≅ d ⊙ₗ (toOther M N).obj F :=
  Canon.CocontinuousModuleFunctor.isoMk
    (Iso.refl (MonoidalRightAction.actionRight M.carrier d ⋙ F.functor)) fun _ _ =>
    (Category.comp_id _).trans ((congrArg (· ≫ _)
      (MonoidalLeftAction.actionHomRight_id _ _)).trans (Category.id_comp _)).symm

/-- The right actions on module functors agree: the isomorphism has identity components. -/
noncomputable def actionRightIso (F : Published5.CocontinuousModuleFunctor M N) (e : E.carrier) :
    (toOther M N).obj (F ⊙ᵣ e) ≅ (toOther M N).obj F ⊙ᵣ e :=
  Canon.CocontinuousModuleFunctor.isoMk
    (Iso.refl (F.functor ⋙ MonoidalRightAction.actionRight N.carrier e)) fun _ _ =>
    (Category.comp_id _).trans ((congrArg (· ≫ _)
      (MonoidalLeftAction.actionHomRight_id _ _)).trans (Category.id_comp _)).symm

attribute [local instance] Canon.shrinkHomsLeftAction Canon.shrinkHomsRightAction
  Canon.shrinkHomsRightActionStruct Canon.shrinkHomsLeftActionStruct

variable (M N) in
/-- The functor `toOther M N` to the copy of its target with small sets of morphisms. -/
noncomputable abbrev toShrink : Published5.CocontinuousModuleFunctor M N ⥤
    ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier) :=
  toOther M N ⋙ ShrinkHoms.functor _

/-- The component at `m` of a morphism in the copy with small sets of morphisms. -/
noncomputable abbrev shrinkApp
    {X Y : ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier)}
    (f : X ⟶ Y) (m : M.carrier) :
    (ShrinkHoms.fromShrinkHoms X).obj.functor.obj m ⟶
      (ShrinkHoms.fromShrinkHoms Y).obj.functor.obj m :=
  Canon.CocontinuousModuleFunctor.app ((ShrinkHoms.inverse _).map f) m

/-- The equivalence keeps the components of a morphism. -/
theorem shrinkApp_toShrink_map {F G : Published5.CocontinuousModuleFunctor M N} (η : F ⟶ G)
    (m : M.carrier) : shrinkApp ((toShrink M N).map η) m =
      (Published5.CocontinuousModuleFunctor.natTrans η).app m :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_map_functor_map ((toOther M N).map η))

/-- The components of a composite. -/
theorem shrinkApp_comp
    {X Y Z : ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier)}
    (f : X ⟶ Y) (g : Y ⟶ Z) (m : M.carrier) :
    shrinkApp (f ≫ g) m = shrinkApp f m ≫ shrinkApp g m :=
  Canon.CocontinuousModuleFunctor.app_inverse_map_comp f g m

variable (M N) in
/-- The comparison of the left actions on the copy with small sets of morphisms. -/
noncomputable def shrinkActionLeftIso (d : D.carrier)
    (F : Published5.CocontinuousModuleFunctor M N) :
    (toShrink M N).obj (d ⊙ₗ F) ≅ d ⊙ₗ (toShrink M N).obj F :=
  (ShrinkHoms.functor (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier)).mapIso
    (actionLeftIso d F)

variable (M N) in
/-- The comparison of the right actions on the copy with small sets of morphisms. -/
noncomputable def shrinkActionRightIso (F : Published5.CocontinuousModuleFunctor M N)
    (e : E.carrier) : (toShrink M N).obj (F ⊙ᵣ e) ≅ (toShrink M N).obj F ⊙ᵣ e :=
  (ShrinkHoms.functor (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier)).mapIso
    (actionRightIso F e)

/-- The comparison of the left actions has identity components. -/
theorem shrinkApp_actionLeftIso (d : D.carrier) (F : Published5.CocontinuousModuleFunctor M N)
    (m : M.carrier) :
    shrinkApp (shrinkActionLeftIso M N d F).hom m = 𝟙 (F.functor.obj (m ⊙ᵣ d)) :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_map_functor_map (actionLeftIso d F).hom)

/-- The comparison of the right actions has identity components. -/
theorem shrinkApp_actionRightIso (F : Published5.CocontinuousModuleFunctor M N) (e : E.carrier)
    (m : M.carrier) :
    shrinkApp (shrinkActionRightIso M N F e).hom m = 𝟙 (F.functor.obj m ⊙ᵣ e) :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_map_functor_map (actionRightIso F e).hom)

/-- The inverse comparison of the left actions has identity components. -/
theorem shrinkApp_actionLeftIso_inv (d : D.carrier)
    (F : Published5.CocontinuousModuleFunctor M N) (m : M.carrier) :
    shrinkApp (shrinkActionLeftIso M N d F).inv m = 𝟙 (F.functor.obj (m ⊙ᵣ d)) :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_map_functor_map (actionLeftIso d F).inv)

/-- The inverse comparison of the right actions has identity components. -/
theorem shrinkApp_actionRightIso_inv (F : Published5.CocontinuousModuleFunctor M N)
    (e : E.carrier) (m : M.carrier) :
    shrinkApp (shrinkActionRightIso M N F e).inv m = 𝟙 (F.functor.obj m ⊙ᵣ e) :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_map_functor_map (actionRightIso F e).inv)

section Values

variable {d d' : D.carrier} {e e' : E.carrier}

/-- The components of the left action of a morphism. -/
theorem shrinkApp_leftHomLeft (f : d ⟶ d') (F : Published5.CocontinuousModuleFunctor M N)
    (m : M.carrier) :
    shrinkApp (f ⊵ₗ (toShrink M N).obj F) m = F.functor.map (m ⊴ᵣ f) :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_actionHomLeft f ((toShrink M N).obj F))

/-- The components of the left action on a morphism. -/
theorem shrinkApp_leftHomRight (d : D.carrier)
    {X Y : ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier)}
    (g : X ⟶ Y) (m : M.carrier) : shrinkApp (d ⊴ₗ g) m = shrinkApp g (m ⊙ᵣ d) :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_actionHomRight d g)

/-- The components of the associators of the left action. -/
theorem shrinkApp_leftAssoc (F : Published5.CocontinuousModuleFunctor M N) (m : M.carrier) :
    shrinkApp (αₗ d d' ((toShrink M N).obj F)).hom m = F.functor.map (αᵣ m d d').hom :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_leftAssoc_hom d d' ((toShrink M N).obj F))

/-- The components of the unitors of the left action. -/
theorem shrinkApp_leftUnit (F : Published5.CocontinuousModuleFunctor M N) (m : M.carrier) :
    shrinkApp (λₗ[D.carrier] ((toShrink M N).obj F)).hom m = F.functor.map (ρᵣ m).hom :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_leftUnit_hom ((toShrink M N).obj F))

/-- The components of the right action on a morphism. -/
theorem shrinkApp_rightHomLeft
    {X Y : ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier)}
    (g : X ⟶ Y) (e : E.carrier) (m : M.carrier) :
    shrinkApp (g ⊵ᵣ e) m = shrinkApp g m ⊵ᵣ e :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_rightActionHomLeft g e)

/-- The components of the right action of a morphism. -/
theorem shrinkApp_rightHomRight (F : Published5.CocontinuousModuleFunctor M N) (f : e ⟶ e')
    (m : M.carrier) :
    shrinkApp ((toShrink M N).obj F ⊴ᵣ f) m = F.functor.obj m ⊴ᵣ f :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_rightActionHomRight ((toShrink M N).obj F) f)

/-- The components of the associators of the right action. -/
theorem shrinkApp_rightAssoc (F : Published5.CocontinuousModuleFunctor M N) (m : M.carrier) :
    shrinkApp (αᵣ ((toShrink M N).obj F) e e').hom m = (αᵣ (F.functor.obj m) e e').hom :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_rightAssoc_hom ((toShrink M N).obj F) e e')

/-- The components of the unitors of the right action. -/
theorem shrinkApp_rightUnit (F : Published5.CocontinuousModuleFunctor M N) (m : M.carrier) :
    shrinkApp (ρᵣ[E.carrier] ((toShrink M N).obj F)).hom m = (ρᵣ (F.functor.obj m)).hom :=
  congrArg (fun t => Canon.CocontinuousModuleFunctor.app t m)
    (Canon.shrinkHoms_inverse_rightUnit_hom ((toShrink M N).obj F))

end Values

variable (M N) in
/-- The equivalence of the two categories of module functors respects the left actions. -/
@[instance_reducible]
noncomputable def leftLinearToShrink : (toShrink M N).LeftLinear D.carrier :=
  TensorCat.leftLinearOfLineator _ (shrinkActionLeftIso M N)
    (fun {d d'} f F => Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m => by
      refine (shrinkApp_comp _ _ m).trans (Eq.trans ?_ (shrinkApp_comp _ _ m).symm)
      rw [shrinkApp_actionLeftIso, shrinkApp_actionLeftIso, shrinkApp_toShrink_map,
        shrinkApp_leftHomLeft, Published5.CocontinuousModuleFunctor.natTrans_actionHomLeft_app]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun d {F G} η => Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m => by
      refine (shrinkApp_comp _ _ m).trans (Eq.trans ?_ (shrinkApp_comp _ _ m).symm)
      rw [shrinkApp_actionLeftIso, shrinkApp_actionLeftIso, shrinkApp_toShrink_map,
        shrinkApp_leftHomRight, shrinkApp_toShrink_map,
        Published5.CocontinuousModuleFunctor.natTrans_actionHomRight_app]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun d d' F => Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m => by
      refine (shrinkApp_comp _ _ m).trans (Eq.trans ?_ ((shrinkApp_comp _ _ m).trans
        (congrArg (_ ≫ ·) (shrinkApp_comp _ _ m))).symm)
      rw [shrinkApp_actionLeftIso, shrinkApp_actionLeftIso, shrinkApp_toShrink_map,
        shrinkApp_leftHomRight, shrinkApp_actionLeftIso, shrinkApp_leftAssoc,
        Published5.CocontinuousModuleFunctor.natTrans_actionAssocIso_hom_app]
      exact (Category.id_comp _).trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (Category.comp_id _)).symm)
    (fun F => Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m => by
      refine (shrinkApp_comp _ _ m).trans (Eq.trans ?_ (shrinkApp_toShrink_map _ m).symm)
      rw [shrinkApp_actionLeftIso, shrinkApp_leftUnit,
        Published5.CocontinuousModuleFunctor.natTrans_actionUnitIso_hom_app]
      exact Category.id_comp _)

variable (M N) in
/-- The equivalence of the two categories of module functors respects the right actions. -/
@[instance_reducible]
noncomputable def rightLinearToShrink : (toShrink M N).RightLinear E.carrier :=
  TensorCat.rightLinearOfLineator _ (shrinkActionRightIso M N)
    (fun F {e e'} f => Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m => by
      refine (shrinkApp_comp _ _ m).trans (Eq.trans ?_ (shrinkApp_comp _ _ m).symm)
      rw [shrinkApp_actionRightIso, shrinkApp_actionRightIso, shrinkApp_toShrink_map,
        shrinkApp_rightHomRight,
        Published5.CocontinuousModuleFunctor.natTrans_rightActionHomRight_app]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun {F G} η e => Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m => by
      refine (shrinkApp_comp _ _ m).trans (Eq.trans ?_ (shrinkApp_comp _ _ m).symm)
      rw [shrinkApp_actionRightIso, shrinkApp_actionRightIso, shrinkApp_toShrink_map,
        shrinkApp_rightHomLeft, shrinkApp_toShrink_map,
        Published5.CocontinuousModuleFunctor.natTrans_rightActionHomLeft_app]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun F e e' => Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m => by
      refine (shrinkApp_comp _ _ m).trans (Eq.trans ?_ ((shrinkApp_comp _ _ m).trans
        (congrArg (_ ≫ ·) (shrinkApp_comp _ _ m))).symm)
      rw [shrinkApp_actionRightIso, shrinkApp_actionRightIso, shrinkApp_toShrink_map,
        shrinkApp_rightHomLeft, shrinkApp_actionRightIso, shrinkApp_rightAssoc,
        Published5.CocontinuousModuleFunctor.natTrans_rightActionAssocIso_hom_app]
      exact (Category.id_comp _).trans ((congrArg (_ ≫ ·) ((Category.id_comp _).trans
        (MonoidalRightAction.id_actionHomLeft _ _))).trans (Category.comp_id _)).symm)
    (fun F => Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m => by
      refine (shrinkApp_comp _ _ m).trans (Eq.trans ?_ (shrinkApp_toShrink_map _ m).symm)
      rw [shrinkApp_actionRightIso, shrinkApp_rightUnit,
        Published5.CocontinuousModuleFunctor.natTrans_rightActionUnitIso_hom_app]
      exact Category.id_comp _)

/-- The bimodule category `Fun_C(M, N)` in the sense of `Canon.BimoduleCategory`. -/
noncomputable instance otherBimoduleFunctors : Canon.BimoduleCategory k D.carrier E.carrier
    (Published5.CocontinuousModuleFunctor M N) where
  left_actionLeft d := isRightExactLinear
    ((Published5.CocontinuousModuleFunctor.isCocontinuousBilinear_compFunctor M M N).1
      (Published5.CocontinuousModuleFunctor.actionRight M d))
  left_actionRight F := isRightExactLinear
    ((Published5.CocontinuousModuleFunctor.isCocontinuousLinear_unitFunctor M).comp k
      ((Published5.CocontinuousModuleFunctor.isCocontinuousBilinear_compFunctor M M N).2 F))
  right_actionRight e := isRightExactLinear
    ((Published5.CocontinuousModuleFunctor.isCocontinuousBilinear_compFunctor M N N).2
      (Published5.CocontinuousModuleFunctor.actionRight N e))
  right_actionLeft F := isRightExactLinear
    ((Published5.CocontinuousModuleFunctor.isCocontinuousLinear_unitFunctor N).comp k
      ((Published5.CocontinuousModuleFunctor.isCocontinuousBilinear_compFunctor M N N).1 F))
  middle d F e := TensorCat.BimoduleCategory.middleAssocIso d F e
  middle_naturality_left f F e := by
    simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 F) (𝟙 e)
  middle_naturality d _ _ g e := by
    simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 d) g (𝟙 e)
  middle_naturality_right d F _ _ h := by
    simpa using TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 d) (𝟙 F) h
  pentagon_left d d' F e := (TensorCat.BimoduleCategory.pentagon_left d d' F e).symm
  pentagon_right d F e e' := TensorCat.BimoduleCategory.pentagon_right d F e e'
  triangle_left F e := TensorCat.BimoduleCategory.triangle_left F e
  triangle_right d F := TensorCat.BimoduleCategory.triangle_right d F

/-- The equivalence of the two categories of module functors is linear and right exact. -/
theorem isRightExactLinear_toShrink : Canon.IsRightExactLinear k (toShrink M N) where
  additive := ⟨fun {F G} η θ => Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m => by
    refine (shrinkApp_toShrink_map _ m).trans (Eq.trans ?_
      (Canon.CocontinuousModuleFunctor.app_inverse_map_add _ _ m).symm)
    rw [Published5.CocontinuousModuleFunctor.natTrans_add]
    exact (congrArg₂ (· + ·) (shrinkApp_toShrink_map η m) (shrinkApp_toShrink_map θ m)).symm⟩
  linear := ⟨fun {F G} η r => Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m => by
    refine (shrinkApp_toShrink_map _ m).trans (Eq.trans ?_
      (Canon.CocontinuousModuleFunctor.app_inverse_map_smul r _ m).symm)
    rw [Published5.CocontinuousModuleFunctor.natTrans_smul]
    exact (congrArg (r • ·) (shrinkApp_toShrink_map η m)).symm⟩
  preservesFiniteColimits := inferInstance

/-- Composites of identities agree. -/
theorem comp_eq_comp_of_id {X : Type*} [Category X] {a : X} {f g f' g' : a ⟶ a} (hf : f = 𝟙 a)
    (hg : g = 𝟙 a) (hf' : f' = 𝟙 a) (hg' : g' = 𝟙 a) : f ≫ g = f' ≫ g' := by
  simp [hf, hg, hf', hg']

/-- Composites of identities agree. -/
theorem comp₃_eq_comp₃_of_id {X : Type*} [Category X] {a : X} {f g h f' g' h' : a ⟶ a}
    (hf : f = 𝟙 a) (hg : g = 𝟙 a) (hh : h = 𝟙 a) (hf' : f' = 𝟙 a) (hg' : g' = 𝟙 a)
    (hh' : h' = 𝟙 a) : f ≫ g ≫ h = f' ≫ g' ≫ h' := by
  simp [hf, hg, hh, hf', hg', hh']

/-- The components of a composite of three morphisms. -/
theorem shrinkApp_comp₃
    {X Y Z W : ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier)}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (m : M.carrier) :
    shrinkApp (f ≫ g ≫ h) m = shrinkApp f m ≫ shrinkApp g m ≫ shrinkApp h m :=
  (shrinkApp_comp _ _ m).trans (congrArg (_ ≫ ·) (shrinkApp_comp _ _ m))

variable (M N) in
/-- **The two bimodule categories of cocontinuous module functors are equivalent**, by a bimodule
functor that keeps the underlying functors and natural transformations. -/
noncomputable def bimoduleToShrink : Canon.BimoduleFunctor k D.carrier E.carrier
    (Published5.CocontinuousModuleFunctor M N)
    (ShrinkHoms (Canon.CocontinuousModuleFunctor k C.carrier M.carrier N.carrier)) where
  toFunctor := toShrink M N
  rightExactLinear := isRightExactLinear_toShrink
  leftLinear := leftLinearToShrink M N
  rightLinear := rightLinearToShrink M N
  μ_middle d F e := Canon.CocontinuousModuleFunctor.shrink_hom_ext fun m =>
    (shrinkApp_comp₃ _ _ _ m).trans (Eq.trans (comp₃_eq_comp₃_of_id
      (a := F.functor.obj (m ⊙ᵣ d) ⊙ᵣ e)
      ((shrinkApp_rightHomLeft _ e m).trans ((congrArg (· ⊵ᵣ e)
        (shrinkApp_actionLeftIso_inv d F m)).trans (MonoidalRightAction.id_actionHomLeft _ _)))
      (shrinkApp_actionRightIso_inv (d ⊙ₗ F) e m)
      ((shrinkApp_toShrink_map _ m).trans
        (Published5.CocontinuousModuleFunctor.natTrans_middleAssocIso_hom_app d F e m))
      (Canon.CocontinuousModuleFunctor.app_shrinkMiddle_hom d ((toShrink M N).obj F) e m)
      ((shrinkApp_leftHomRight d _ m).trans (shrinkApp_actionRightIso_inv F e (m ⊙ᵣ d)))
      (shrinkApp_actionLeftIso_inv d (F ⊙ᵣ e) m)) (shrinkApp_comp₃ _ _ _ m).symm)

end Links5
