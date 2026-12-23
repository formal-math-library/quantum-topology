/-
Central objects of `C ⊠ Dᵐᵒᵖ` acting on a bimodule category.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.CentreProduct
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.PairCentral
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Realization
import Canon.Lemmas.TensorCat.KongZheng.Identity.Tensorator
import Canon.Lemmas.TensorCat.KongZheng.RelativeUnique.Exact

/-!
# The action of the centre of `C ⊠ Dᵐᵒᵖ` on a bimodule category

Let `P` present `A` as `C ⊠ Dᵐᵒᵖ` and let `A` act on the copy of a small bimodule category `M`
in such a way that the action of `C × Dᵐᵒᵖ` is restricted from it along `P`.

* `TensorCat.FinTensorCat.Product.liftedEnd`: the opposite of the dual category of `A`, as
  bimodule endofunctors of the copy.
* `TensorCat.FinTensorCat.Product.actComparison`: the action of the image of a pair `(z, w)` of
  central objects is the endofunctor `m ↦ (z ⊙ₗ m) ⊙ᵣ w`, monoidally in the pair
  (`isMonoidal_actComparison`) and compatibly with the half-braidings
  (`actComparison_halfBraiding`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Functor.OplaxLeftLinear Functor.OplaxRightLinear

noncomputable section

universe w v

namespace TensorCat

attribute [local instance] FinBimodCat.pairAction

namespace BimoduleCategory

attribute [local instance] prodAction

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v + 1} k} (M : FinBimodCat k C D)

/-- Reading a bimodule endofunctor as a module endofunctor of the pairs and back changes
nothing. -/
def ofToModuleEndIso (F : M ⟶ M) :
    (ofModuleEndObj (toModuleEndObj F) : M ⟶ M) ≅ F :=
  FinBimodCat.isoMk₂ (fun m => Iso.refl (F.toFunctor.obj m))
    (fun {m m'} g => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun c m => by
      change (leftLineator (D := D.carrier) (toModuleEndObj F).toFunctor c m).hom ≫
          c ⊴ₗ 𝟙 _ = 𝟙 _ ≫ δₗ F.toFunctor c m
      rw [leftLineator_toModuleEndObj]
      exact (congrArg (δₗ F.toFunctor c m ≫ ·)
        (MonoidalLeftAction.actionHomRight_id c (F.toFunctor.obj m))).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun m d => by
      change (rightLineator (C := C.carrier) (toModuleEndObj F).toFunctor m d).hom ≫
          𝟙 _ ⊵ᵣ d = 𝟙 _ ≫ δᵣ F.toFunctor m d
      rw [rightLineator_toModuleEndObj]
      exact (congrArg (δᵣ F.toFunctor m d ≫ ·)
        (MonoidalRightAction.id_actionHomLeft d (F.toFunctor.obj m))).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm))

end BimoduleCategory

namespace FinBimodCat

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v} k} (M : FinBimodCat k C D)

/-- The unit constraint of the canonical functor in the convention `F ⊗ G = G ∘ F`. -/
theorem ε_oppositeEndCentreFunctor_app (m : M.carrier) :
    ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (ε M.oppositeEndCentreFunctor))).1.app m =
      (ρᵣ[D.carrier] m).inv ≫ (λₗ[C.carrier] m).inv ⊵ᵣ 𝟙_ D.carrier := by
  change ((oppositeEndCat.toHom M).map ((DrinfeldCenter.forget M.oppositeEndCat).map
    ((λ_ (𝟙_ (DrinfeldCenter M.oppositeEndCat))).inv ≫
      (ε M.leftCentreFunctor ⊗ₘ ε M.rightCentreFunctor)))).1.app m = _
  simp only [MonoidalCategory.tensorHom_def, Functor.map_comp,
    DrinfeldCenter.forget_map_whiskerLeft, DrinfeldCenter.forget_map_whiskerRight,
    DrinfeldCenter.forget_map_leftUnitor_inv, oppositeEndCat.toHom]
  change 𝟙 m ≫ (λₗ[C.carrier] m).inv ≫ (ρᵣ[D.carrier] (𝟙_ C.carrier ⊙ₗ m)).inv = _
  simp

end FinBimodCat

namespace FinTensorCat.Product

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v} k}
  {A : FinTensorCat.{w, v, v + 1} k} (P : Product C.ulift D.ulift.mop A)
  {M : FinBimodCat k C D} [MonoidalLeftAction A.carrier M.ulift.carrier]
  [ActionLinear k A.carrier M.ulift.carrier]
  (l : LeftLinearOver P.functor (𝟭 M.ulift.carrier))

/-- The opposite of the dual category of `A`, as bimodule endofunctors of the copy of `M`. -/
def liftedEnd : (ModuleEnd k A.carrier M.ulift.carrier)ᴹᵒᵖ ⥤ EndMonoidal M.ulift :=
  (l.restrictModuleEnd (k := k)).mopLift ⋙ M.ulift.ofPairModuleEnd

/-- The passage to bimodule endofunctors is monoidal. -/
instance liftedEndMonoidal : (P.liftedEnd l).Monoidal :=
  inferInstanceAs ((l.restrictModuleEnd (k := k)).mopLift ⋙ M.ulift.ofPairModuleEnd).Monoidal

variable [IsAlgClosed k] [IsSemisimple C.carrier] [IsSemisimple D.carrier]
  [∀ X : A.carrier, PreservesFiniteColimits (MonoidalLeftAction.actionLeft M.ulift.carrier X)]

/-- The pair of underlying objects, in the copies of the two categories. -/
abbrev pairOf (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) :
    C.ulift.carrier × D.ulift.mop.carrier :=
  (C.uliftUp.obj ((DrinfeldCenter.forget C.carrier).obj x.1),
    (mopUp D).obj (MonoidalOpposite.mop ((DrinfeldCenter.forget D.carrier).obj x.2)))

/-- The exchange of the pair of `x` with a pair `y` by the half-braidings. -/
def pairExchange (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier)
    (y : C.ulift.carrier × D.ulift.mop.carrier) : pairOf x ⊗ y ⟶ y ⊗ pairOf x :=
  Prod.mkHom (C.uliftUp.map (DrinfeldCenter.halfBraiding x.1 y.1.down).hom)
    ((mopUp D).map (DrinfeldCenter.halfBraiding x.2 y.2.unmop.down).inv.mop)

/-- The half-braiding of the image of a pair at the image of a pair. -/
theorem halfBraiding_centreFunctor_obj
    (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier)
    (y : C.ulift.carrier × D.ulift.mop.carrier) :
    (DrinfeldCenter.halfBraiding (P.centreFunctor.obj x) (P.functor.obj y)).hom =
      μ P.functor (pairOf x) y ≫ P.functor.map (pairExchange x y) ≫
        δ P.functor y (pairOf x) := by
  have h := DrinfeldCenter.halfBraiding_pairObj_obj P.isDeligneProduct_smallFunctor x.1
    ((centreMop D).obj x.2) (y.1.down, MonoidalOpposite.mop y.2.unmop.down)
  refine h.trans ?_
  rw [pushHalfBraiding_hom]
  change (μ P.functor (pairOf x) y ≫ P.functor.map (𝟙 _)) ≫ P.functor.map (pairExchange x y) ≫
      (P.functor.map (𝟙 _) ≫ δ P.functor y (pairOf x)) = _
  simp

variable (M) in
/-- The bimodule endofunctor `m ↦ (z ⊙ₗ m) ⊙ᵣ w` on the copy. -/
abbrev pairEnd (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) : M.ulift ⟶ M.ulift :=
  M.uliftEnd.obj ((DrinfeldCenter.forget M.oppositeEndCat).obj (M.oppositeEndCentreFunctor.obj x))

/-- The component of the comparison of the two endofunctors of a pair. -/
def actApp (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) (n : M.ulift.carrier) :
    P.functor.obj (pairOf x) ⊙ₗ n ≅ (pairEnd M x).toFunctor.obj n :=
  (l.compareIso (pairOf x) n).symm ≪≫
    (BimoduleCategory.middleAssocIso (pairOf x).1 n (pairOf x).2.unmop).symm

set_option backward.isDefEq.respectTransparency false in
/-- On the copy, the action of the image of a pair is that of `z ⊙ₗ -` and `- ⊙ᵣ w`, as module
endofunctors over the pairs. -/
def restrictActIso (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) :
    l.restrictObj ((KongZheng.centreAct k A.carrier M.ulift.carrier).obj
        (P.centreFunctor.obj x)).unmop ≅
      BimoduleCategory.toModuleEndObj (pairEnd M x) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun n => P.actApp l x n) (fun {n n'} g => by
      change P.functor.obj (pairOf x) ⊴ₗ g ≫ (l.compareIso (pairOf x) n').inv ≫
          (BimoduleCategory.middleAssocIso (pairOf x).1 n' (pairOf x).2.unmop).inv =
        ((l.compareIso (pairOf x) n).inv ≫
          (BimoduleCategory.middleAssocIso (pairOf x).1 n (pairOf x).2.unmop).inv) ≫
          ((pairOf x).1 ⊴ₗ g) ⊵ᵣ (pairOf x).2.unmop
      rw [LeftLinearOver.compareIso_inv_natural_right_assoc, Category.assoc,
        ← BimoduleCategory.middle_inv_natural]
      rfl))
    (fun y p => by
      change ((P.functor.obj (pairOf x) ⊴ₗ (l.compareIso y p).hom) ≫
          ((αₗ (P.functor.obj (pairOf x)) (P.functor.obj y) p).inv ≫
            (DrinfeldCenter.halfBraiding (P.centreFunctor.obj x) (P.functor.obj y)).hom ⊵ₗ p ≫
              (αₗ (P.functor.obj y) (P.functor.obj (pairOf x)) p).hom) ≫
            (l.compareIso y (P.functor.obj (pairOf x) ⊙ₗ p)).inv) ≫
          y ⊴ₗ ((l.compareIso (pairOf x) p).inv ≫
            (BimoduleCategory.middleAssocIso (pairOf x).1 p (pairOf x).2.unmop).inv) =
        ((l.compareIso (pairOf x) (y ⊙ₗ p)).inv ≫
          (BimoduleCategory.middleAssocIso (pairOf x).1 (y ⊙ₗ p) (pairOf x).2.unmop).inv) ≫
          δₗ (pairEnd M x).toFunctor y.1 (p ⊙ᵣ y.2.unmop) ≫
            y.1 ⊴ₗ δᵣ (pairEnd M x).toFunctor p y.2.unmop
      rw [P.halfBraiding_centreFunctor_obj x y]
      simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
      erw [← LeftLinearOver.compareIso_inv_natural_right_assoc]
      erw [← cancel_epi (l.compareIso (pairOf x) (y ⊙ₗ p)).hom]
      simp only [Iso.hom_inv_id_assoc]
      erw [reassoc_of% (l.compareIso_exchange (pairOf x) y (pairExchange x y) p)]
      exact BimoduleCategory.pair_exchange_middle (pairOf x).1 y.1 (pairOf x).2.unmop y.2.unmop
        (pairExchange x y).1 (pairExchange x y).2.unmop p)

/-- On the copy, the action of the image of a pair is `m ↦ (z ⊙ₗ m) ⊙ᵣ w`. -/
def actComparisonApp (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) :
    (P.liftedEnd l).obj ((KongZheng.centreAct k A.carrier M.ulift.carrier).obj
        (P.centreFunctor.obj x)) ≅ pairEnd M x :=
  (BimoduleCategory.ofModuleEnd k C.ulift.carrier D.ulift.carrier M.ulift.carrier).mapIso
      (P.restrictActIso l x) ≪≫
    BimoduleCategory.ofToModuleEndIso M.ulift (pairEnd M x)

/-- The components of the comparison. -/
theorem actComparisonApp_hom_app (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier)
    (n : M.ulift.carrier) :
    (P.actComparisonApp l x).hom.1.app n = (l.compareIso (pairOf x) n).inv ≫
      (BimoduleCategory.middleAssocIso (pairOf x).1 n (pairOf x).2.unmop).inv :=
  Category.comp_id _

variable (M) in
/-- Bimodule endofunctors of `M` with the product of `M.oppositeEndCat`, read on the copy. -/
def oppositeUliftEnd : M.oppositeEndCat ⥤ EndMonoidal M.ulift :=
  M.uliftEnd

/-- Reading bimodule endofunctors on the copy is monoidal. -/
instance : (oppositeUliftEnd M).Monoidal :=
  (inferInstance : M.uliftEnd.Monoidal)

set_option backward.isDefEq.respectTransparency false in
/-- **The action of the centre of `A` on the copy of a bimodule category**, compared with
`(z, w) ↦ (m ↦ (z ⊙ₗ m) ⊙ᵣ w)`. -/
def actComparison :
    P.centreFunctor ⋙ KongZheng.centreAct k A.carrier M.ulift.carrier ⋙ P.liftedEnd l ≅
      M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ⋙ oppositeUliftEnd M :=
  NatIso.ofComponents (fun x => P.actComparisonApp l x) (fun {x x'} f => by
    refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun n => ?_))
    let f₁ : (pairOf x).1 ⟶ (pairOf x').1 :=
      C.uliftUp.map ((DrinfeldCenter.forget C.carrier).map f.1)
    let f₂ : (pairOf x).2.unmop ⟶ (pairOf x').2.unmop :=
      D.uliftUp.map ((DrinfeldCenter.forget D.carrier).map f.2)
    let g : pairOf x ⟶ pairOf x' := Prod.mkHom f₁ f₂.mop
    change P.functor.map g ⊵ₗ n ≫ (P.actComparisonApp l x').hom.1.app n =
      (P.actComparisonApp l x).hom.1.app n ≫
        ((f₁ ⊵ₗ n) ⊵ᵣ (pairOf x).2.unmop ≫ ((pairOf x').1 ⊙ₗ n) ⊴ᵣ f₂)
    rw [actComparisonApp_hom_app, actComparisonApp_hom_app]
    erw [LeftLinearOver.compareIso_inv_natural_left_assoc]
    rw [Category.assoc]
    congr 1
    change (f₁ ⊵ₗ (n ⊙ᵣ (pairOf x).2.unmop) ≫ (pairOf x').1 ⊴ₗ n ⊴ᵣ f₂) ≫ _ = _
    rw [Category.assoc, BimoduleCategory.middle_inv_natural_right,
      BimoduleCategory.middle_inv_natural_left_assoc])

/-- The tensorator of the pairs of underlying objects, as the exchange by the half-braiding in
the first coordinate. -/
def pairTensor (x x' : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) :
    pairOf x' ⊗ pairOf x ⟶ pairOf (x ⊗ x') :=
  Prod.mkHom (C.uliftUp.map (DrinfeldCenter.halfBraiding x'.1 (pairOf x).1.down).hom) (𝟙 _)

/-- The half-braiding of the image of one pair at the image of another, followed by the
tensorator. -/
theorem halfBraiding_comp_μ_centreFunctor
    (x x' : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) :
    (DrinfeldCenter.halfBraiding (P.centreFunctor.obj x') (P.functor.obj (pairOf x))).hom ≫
        (DrinfeldCenter.forget A.carrier).map (μ P.centreFunctor x x') =
      μ P.functor (pairOf x') (pairOf x) ≫ P.functor.map (pairTensor x x') := by
  let g : pairOf x ⊗ pairOf x' ⟶ pairOf (x ⊗ x') := Prod.mkHom (𝟙 _)
    ((mopUp D).map (DrinfeldCenter.halfBraiding x'.2
      ((DrinfeldCenter.forget D.carrier).obj x.2)).hom.mop)
  have hμ : (DrinfeldCenter.forget A.carrier).map (μ P.centreFunctor x x') =
      μ P.functor (pairOf x) (pairOf x') ≫ P.functor.map g := by
    let p : C.carrier × D.mop.carrier := (((DrinfeldCenter.forget C.carrier).obj x.1),
      MonoidalOpposite.mop ((DrinfeldCenter.forget D.carrier).obj x.2))
    let p' : C.carrier × D.mop.carrier := (((DrinfeldCenter.forget C.carrier).obj x'.1),
      MonoidalOpposite.mop ((DrinfeldCenter.forget D.carrier).obj x'.2))
    change (μ P.functor (pairOf x) (pairOf x') ≫
        P.functor.map (μ (C.uliftUp.prod (mopUp D)) p p')) ≫
      P.functor.map ((C.uliftUp.prod (mopUp D)).map (Prod.mkHom (𝟙 _) (_ : _ ⟶ _))) = _
    rw [Category.assoc, ← P.functor.map_comp]
    congr 2
    exact Prod.hom_ext ((Category.id_comp _).trans (C.uliftUp.map_id _))
      ((Category.id_comp _).trans (congrArg (mopUp D).map (Quiver.Hom.unmop_inj
        (Category.id_comp _))))
  rw [hμ, P.halfBraiding_centreFunctor_obj]
  erw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ_assoc]
  refine congrArg (μ P.functor (pairOf x') (pairOf x) ≫ ·)
    ((P.functor.map_comp _ _).symm.trans (congrArg P.functor.map ?_))
  exact Prod.hom_ext ((Category.comp_id _).trans rfl) (Quiver.Hom.unmop_inj
    (DrinfeldCenter.halfBraiding x'.2 ((DrinfeldCenter.forget D.carrier).obj x.2)).inv_hom_id)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison respects the tensor products. -/
theorem actComparison_tensor (x x' : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier)
    (n : M.ulift.carrier) :
    ((αₗ (P.functor.obj (pairOf x')) (P.functor.obj (pairOf x)) n).inv ≫
        (DrinfeldCenter.halfBraiding (P.centreFunctor.obj x') (P.functor.obj (pairOf x))).hom ⊵ₗ n ≫
          (DrinfeldCenter.forget A.carrier).map (μ P.centreFunctor x x') ⊵ₗ n) ≫
        (P.actComparisonApp l (x ⊗ x')).hom.1.app n =
      P.functor.obj (pairOf x') ⊴ₗ (P.actComparisonApp l x).hom.1.app n ≫
        (P.actComparisonApp l x').hom.1.app ((pairEnd M x).toFunctor.obj n) ≫
          (BimoduleCategory.middleAssocIso (pairOf x').1 ((pairOf x).1 ⊙ₗ n)
              (pairOf x).2.unmop).inv ⊵ᵣ (pairOf x').2.unmop ≫
            (((αₗ (pairOf x').1 (pairOf x).1 n).inv ≫
              (pairTensor x x').1 ⊵ₗ n) ⊵ᵣ (pairOf x).2.unmop) ⊵ᵣ (pairOf x').2.unmop ≫
              (αᵣ (((pairOf x).1 ⊗ (pairOf x').1) ⊙ₗ n) (pairOf x).2.unmop
                (pairOf x').2.unmop).inv := by
  rw [← MonoidalLeftAction.comp_actionHomLeft, P.halfBraiding_comp_μ_centreFunctor x x',
    actComparisonApp_hom_app, actComparisonApp_hom_app, actComparisonApp_hom_app]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  erw [← cancel_epi (P.functor.obj (pairOf x') ⊴ₗ (l.compareIso (pairOf x) n).hom)]
  erw [← cancel_epi (l.compareIso (pairOf x') (pairOf x ⊙ₗ n)).hom]
  erw [reassoc_of% (l.compareIso_tensor (pairOf x') (pairOf x) (pairOf (x ⊗ x'))
    (pairTensor x x') n)]
  simp only [MonoidalLeftAction.actionHomRight_hom_inv_assoc]
  erw [LeftLinearOver.compareIso_inv_natural_right_assoc, Iso.hom_inv_id_assoc]
  erw [BimoduleCategory.middle_inv_natural_assoc]
  refine Eq.trans ?_ (BimoduleCategory.pair_tensor_middle (pairOf x).1 (pairOf x').1
    (pairOf x).2.unmop (pairOf x').2.unmop (pairTensor x x').1 n).symm
  have h : pairTensor x x' ⊵ₗ n =
      (pairTensor x x').1 ⊵ₗ (n ⊙ᵣ ((pairOf x).2.unmop ⊗ (pairOf x').2.unmop)) := by
    change _ ≫ _ ⊴ₗ n ⊴ᵣ 𝟙 _ = _
    rw [MonoidalRightAction.actionHomRight_id, MonoidalLeftAction.actionHomRight_id,
      Category.comp_id]
    rfl
  rw [h]
  rfl

/-- The unit constraint of the functor between the centres is that of the presentation. -/
theorem forget_map_ε_centreFunctor :
    (DrinfeldCenter.forget A.carrier).map (ε P.centreFunctor) = ε P.functor := by
  change (ε P.functor ≫ P.functor.map (𝟙 _)) ≫ P.functor.map (𝟙 _) = _
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The comparison respects the units. -/
theorem actComparison_unit (n : M.ulift.carrier) :
    ((λₗ[A.carrier] n).inv ≫ (DrinfeldCenter.forget A.carrier).map (ε P.centreFunctor) ⊵ₗ n) ≫
        (P.actComparisonApp l (𝟙_ _)).hom.1.app n =
      (ρᵣ n).inv ≫ (λₗ[C.ulift.carrier] n).inv ⊵ᵣ 𝟙_ D.ulift.carrier := by
  let x : C.ulift.carrier × D.ulift.mop.carrier := 𝟙_ _
  rw [P.forget_map_ε_centreFunctor, actComparisonApp_hom_app]
  have h : ((λₗ[A.carrier] n).inv ≫ ε P.functor ⊵ₗ n) ≫ (l.compareIso x n).inv =
      (λₗ[C.ulift.carrier × D.ulift.mop.carrier] n).inv := by
    rw [← cancel_mono (λₗ[C.ulift.carrier × D.ulift.mop.carrier] n).hom, Iso.inv_hom_id,
      ← l.compareIso_unitality n, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.ε_η,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.inv_hom_id]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  change ((ρᵣ n).inv ≫ (λₗ[C.ulift.carrier] (n ⊙ᵣ 𝟙_ D.ulift.carrier)).inv) ≫ _ = _
  erw [Category.assoc, BimoduleCategory.pair_unit_middle]

set_option backward.isDefEq.respectTransparency false in
/-- **The comparison is monoidal.** -/
theorem isMonoidal_actComparison : NatTrans.IsMonoidal (P.actComparison l).hom where
  unit := by
    refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun n => ?_))
    simp only [Functor.LaxMonoidal.comp_ε]
    change (((𝟙 n ≫ 𝟙 n) ≫
        (ModuleEnd.natTrans (ε (KongZheng.centreAct k A.carrier M.ulift.carrier)).unmop).app n) ≫
        (DrinfeldCenter.forget A.carrier).map (ε P.centreFunctor) ⊵ₗ n) ≫
          (P.actComparisonApp l (𝟙_ _)).hom.1.app n =
      (𝟙 n ≫ 𝟙 n) ≫ ((FinBimodCat.oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
        (ε M.oppositeEndCentreFunctor))).1.app n.down
    rw [show (ModuleEnd.natTrans (ε (KongZheng.centreAct k A.carrier M.ulift.carrier)).unmop).app n
        = (λₗ[A.carrier] n).inv from DoubleCentralizer.natTrans_ε_toModuleEndMop_app _ _ _ n]
    simp only [Category.id_comp]
    exact (P.actComparison_unit l n).trans (M.ε_oppositeEndCentreFunctor_app n.down).symm
  tensor x x' := by
    refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun n => ?_))
    have h := P.actComparison_tensor l x x' n
    simp only [Functor.LaxMonoidal.comp_μ]
    change (((𝟙 _ ≫ 𝟙 _) ≫
        (ModuleEnd.natTrans (μ (KongZheng.centreAct k A.carrier M.ulift.carrier)
          (P.centreFunctor.obj x) (P.centreFunctor.obj x')).unmop).app n) ≫
        (DrinfeldCenter.forget A.carrier).map (μ P.centreFunctor x x') ⊵ₗ n) ≫
          (P.actComparisonApp l (x ⊗ x')).hom.1.app n =
      (P.functor.obj (pairOf x') ⊴ₗ (P.actComparisonApp l x).hom.1.app n ≫
          (P.actComparisonApp l x').hom.1.app ((pairEnd M x).toFunctor.obj n)) ≫
        (𝟙 _ ≫ 𝟙 _) ≫ ((FinBimodCat.oppositeEndCat.toHom M).map ((DrinfeldCenter.forget _).map
          (μ M.oppositeEndCentreFunctor x x'))).1.app n.down
    rw [show (ModuleEnd.natTrans (μ (KongZheng.centreAct k A.carrier M.ulift.carrier)
        (P.centreFunctor.obj x) (P.centreFunctor.obj x')).unmop).app n =
      (αₗ (P.functor.obj (pairOf x')) (P.functor.obj (pairOf x)) n).inv ≫
        (DrinfeldCenter.halfBraiding (P.centreFunctor.obj x') (P.functor.obj (pairOf x))).hom ⊵ₗ n
      from rfl]
    simp only [Category.id_comp, Category.assoc]
    simp only [Category.assoc] at h
    refine h.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    exact (M.μ_oppositeEndCentreFunctor_app x.1 x'.1 x.2 x'.2 n.down).symm

attribute [local instance] BimoduleCategory.prodAction in
set_option backward.isDefEq.respectTransparency false in
/-- **The comparison carries the half-braiding of the action to that of `(z, w)`.** At a module
endofunctor `G` read as the bimodule endofunctor `U`, the lineator of `G` at the image of the
pair corresponds to the two lineators of `U`. -/
theorem actComparison_halfBraiding (x : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier)
    (G : (ModuleEnd k A.carrier M.ulift.carrier)ᴹᵒᵖ) (U : M.oppositeEndCat)
    (e : (P.liftedEnd l).obj G ≅ (oppositeUliftEnd M).obj U) (n : M.ulift.carrier) :
    δₗ G.unmop.toFunctor (P.functor.obj (pairOf x)) n ≫
        (P.actComparisonApp l x).hom.1.app (G.unmop.toFunctor.obj n) ≫
          (pairEnd M x).toFunctor.map (e.hom.1.app n) =
      G.unmop.toFunctor.map ((P.actComparisonApp l x).hom.1.app n) ≫
        e.hom.1.app ((pairEnd M x).toFunctor.obj n) ≫
          ((FinBimodCat.oppositeEndCat.toHom M).map
            (DrinfeldCenter.halfBraiding (M.oppositeEndCentreFunctor.obj x) U).hom).1.app
              n.down := by
  let z := (pairOf x).1
  let w := (pairOf x).2.unmop
  let B := (P.liftedEnd l).obj G
  let U' := (oppositeUliftEnd M).obj U
  have hU : ((FinBimodCat.oppositeEndCat.toHom M).map
      (DrinfeldCenter.halfBraiding (M.oppositeEndCentreFunctor.obj x) U).hom).1.app n.down =
        δᵣ U'.toFunctor (z ⊙ₗ n) w ≫ δₗ U'.toFunctor z n ⊵ᵣ w := by
    have h := M.halfBraiding_oppositeEndCentreFunctor_inv_app x.1 x.2 n.down U
    let H := (DrinfeldCenter.halfBraiding (M.oppositeEndCentreFunctor.obj x) U)
    have h1 : ((FinBimodCat.oppositeEndCat.toHom M).map H.inv).1.app n.down ≫
        ((FinBimodCat.oppositeEndCat.toHom M).map H.hom).1.app n.down = 𝟙 _ :=
      congrArg (fun t => t.1.app n.down)
        (((FinBimodCat.oppositeEndCat.toHom M).mapIso H).inv_hom_id)
    rw [h] at h1
    let V := ((FinBimodCat.oppositeEndCat.toHom M).obj U).toFunctor
    have h2 : (μₗ V x.1.1 n.down ⊵ᵣ x.2.1 ≫ μᵣ V (x.1.1 ⊙ₗ n.down) x.2.1) ≫
        (δᵣ V (x.1.1 ⊙ₗ n.down) x.2.1 ≫ δₗ V x.1.1 n.down ⊵ᵣ x.2.1) = 𝟙 _ := by
      rw [Category.assoc, Functor.RightLinear.μᵣ_comp_δᵣ_assoc,
        ← MonoidalRightAction.comp_actionHomLeft, Functor.LeftLinear.μₗ_comp_δₗ,
        MonoidalRightAction.id_actionHomLeft]
    have : IsIso (μₗ V x.1.1 n.down ⊵ᵣ x.2.1 ≫ μᵣ V (x.1.1 ⊙ₗ n.down) x.2.1) := inferInstance
    exact (cancel_epi _).1 (h1.trans h2.symm)
  let _ : (l.restrictObj G.unmop).toFunctor.LeftLinear (C.ulift.carrier × D.ulift.carrierᴹᵒᵖ) :=
    (inferInstance : (l.restrictObj G.unmop).toFunctor.LeftLinear
      (C.ulift.carrier × D.ulift.mop.carrier))
  have hpair : δₗ B.toFunctor z (n ⊙ᵣ w) ≫ z ⊴ₗ δᵣ B.toFunctor n w =
      G.unmop.toFunctor.map (l.compareIso (pairOf x) n).hom ≫
        δₗ G.unmop.toFunctor (P.functor.obj (pairOf x)) n ≫
          (l.compareIso (pairOf x) (G.unmop.toFunctor.obj n)).inv :=
    (BimoduleCategory.pairIso_eq (l.restrictObj G.unmop).toFunctor z n w).symm.trans
      (l.δₗ_restrictObj G.unmop (pairOf x) n)
  have hm := BimoduleCategory.pair_lineator_middle B z n w
  have he1 := e.hom.2.1 z n
  have he2 := e.hom.2.2 (z ⊙ₗ n) w
  rw [hU, actComparisonApp_hom_app, actComparisonApp_hom_app]
  symm
  change G.unmop.toFunctor.map ((l.compareIso (pairOf x) n).inv ≫
      (BimoduleCategory.middleAssocIso z n w).inv) ≫ e.hom.1.app ((z ⊙ₗ n) ⊙ᵣ w) ≫
        δᵣ U'.toFunctor (z ⊙ₗ n) w ≫ δₗ U'.toFunctor z n ⊵ᵣ w = _
  rw [Functor.map_comp, Category.assoc, ← reassoc_of% he2,
    ← MonoidalRightAction.comp_actionHomLeft, ← he1, MonoidalRightAction.comp_actionHomLeft]
  erw [reassoc_of% hm, reassoc_of% hpair]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.assoc]
  rfl

end FinTensorCat.Product

end TensorCat
