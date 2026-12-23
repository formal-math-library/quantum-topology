/-
Natural transformations out of the action correspond for two realisations of one functor.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Extension

/-!
# The transfer between two realisations

Let `(M, F)` and `(N, F')` realise the same equivalence `Ψ : Z(D) ⥤ Z(A)`, with `F` and `F'`
fully faithful. The natural transformations `V ⊙ₗ - ⟶ 𝟭` on `M` then correspond to those on `N`.

* `TensorCat.KongZheng.NatTransfer`: a family of such bijections respecting restriction,
  products, zero and the module endomorphisms of the identity.
* `TensorCat.KongZheng.Realization.nonempty_natTransfer`: two realisations give one.
-/

universe w w' v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace TensorCat.KongZheng

open DrinfeldCenter (forget halfBraiding)
open MoritaCentre (indCenter indDesc inductionUnit_indDesc)
open CenterInduction (IsSplitSemisimple inductionUnit)

section Nat

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₃} [Category.{v₃} M]
  [MonoidalLeftAction A M] {V V' : A}

/-- Restriction along a morphism of the acting category. -/
def pullNat (u : V ⟶ V') (ν : actionLeft M V' ⟶ 𝟭 M) : actionLeft M V ⟶ 𝟭 M :=
  (curriedAction A M).map u ≫ ν

/-- The components of a restriction. -/
theorem natApp_pullNat (u : V ⟶ V') (ν : actionLeft M V' ⟶ 𝟭 M) (p : M) :
    natApp (pullNat u ν) p = u ⊵ₗ p ≫ natApp ν p := rfl

/-- Natural transformations out of an action are equal when their components are. -/
theorem natApp_ext {ν ν' : actionLeft M V ⟶ 𝟭 M} (hν : ∀ p, natApp ν p = natApp ν' p) :
    ν = ν' :=
  NatTrans.ext (funext hν)

/-- Restriction is functorial. -/
theorem pullNat_comp {V'' : A} (u : V ⟶ V') (u' : V' ⟶ V'') (ν : actionLeft M V'' ⟶ 𝟭 M) :
    pullNat (u ≫ u') ν = pullNat u (pullNat u' ν) :=
  natApp_ext fun p => by simp [natApp_pullNat]

/-- The product of two natural transformations out of actions. -/
def mulNat (ν' : actionLeft M V' ⟶ 𝟭 M) (ν : actionLeft M V ⟶ 𝟭 M) :
    actionLeft M (V' ⊗ V) ⟶ 𝟭 M where
  app p := (αₗ V' V p).hom ≫ V' ⊴ₗ natApp ν p ≫ natApp ν' p
  naturality p p' f := by
    have ha : (V' ⊗ V) ⊴ₗ f ≫ (αₗ V' V p').hom = (αₗ V' V p).hom ≫ V' ⊴ₗ V ⊴ₗ f := by simp
    change @CategoryStruct.comp M _ ((V' ⊗ V) ⊙ₗ p) ((V' ⊗ V) ⊙ₗ p') p' ((V' ⊗ V) ⊴ₗ f)
        ((αₗ V' V p').hom ≫ V' ⊴ₗ natApp ν p' ≫ natApp ν' p') =
      @CategoryStruct.comp M _ ((V' ⊗ V) ⊙ₗ p) p p'
        ((αₗ V' V p).hom ≫ V' ⊴ₗ natApp ν p ≫ natApp ν' p) f
    rw [reassoc_of% ha, ← actionHomRight_comp_assoc, natApp_naturality ν f,
      actionHomRight_comp_assoc,
      natApp_naturality ν' f, Category.assoc, Category.assoc]

/-- The components of a product. -/
theorem natApp_mulNat (ν' : actionLeft M V' ⟶ 𝟭 M) (ν : actionLeft M V ⟶ 𝟭 M) (p : M) :
    natApp (mulNat ν' ν) p = (αₗ V' V p).hom ≫ V' ⊴ₗ natApp ν p ≫ natApp ν' p := rfl

/-- The restriction of a product is the product of the restrictions. -/
theorem mulNat_pullNat {W W' : A} (u : V ⟶ W) (u' : V' ⟶ W') (ν : actionLeft M W ⟶ 𝟭 M)
    (ν' : actionLeft M W' ⟶ 𝟭 M) :
    mulNat (pullNat u' ν') (pullNat u ν) = pullNat (u' ⊗ₘ u) (mulNat ν' ν) := by
  refine natApp_ext fun p => ?_
  simp only [natApp_mulNat, natApp_pullNat, MonoidalCategory.tensorHom_def, comp_actionHomLeft,
    whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft, actionHomRight_comp, Category.assoc,
    Iso.inv_hom_id_assoc]
  simp only [action_exchange_assoc]

variable (A) in
/-- An endomorphism of the identity functor as a transformation out of the action of the unit. -/
def unitNat (e : 𝟭 M ⟶ 𝟭 M) : actionLeft M (𝟙_ A) ⟶ 𝟭 M :=
  (actionUnitNatIso A M).hom ≫ e

/-- The components of `unitNat`. -/
theorem natApp_unitNat (e : 𝟭 M ⟶ 𝟭 M) (p : M) :
    natApp (unitNat A e) p = (λₗ p).hom ≫ e.app p := rfl

/-- An endomorphism of the identity functor commutes with the action. -/
def IsActionEnd (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A] [MonoidalLeftAction A M]
    (e : 𝟭 M ⟶ 𝟭 M) : Prop :=
  ∀ (c : A) (p : M), c ⊴ₗ e.app p = e.app (c ⊙ₗ p)

end Nat

/-- Bijections between the natural transformations `V ⊙ₗ - ⟶ 𝟭` on two module categories that
respect restriction, products, zero and the endomorphisms commuting with the action. -/
structure NatTransfer (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A]
    (M : Type u₃) [Category.{v₃} M] [Preadditive M] [MonoidalLeftAction A M]
    (N : Type u₄) [Category.{v₄} N] [Preadditive N] [MonoidalLeftAction A N] where
  /-- The bijections. -/
  equiv (V : A) : (actionLeft M V ⟶ 𝟭 M) ≃ (actionLeft N V ⟶ 𝟭 N)
  map_pullNat {V V' : A} (u : V ⟶ V') (ν : actionLeft M V' ⟶ 𝟭 M) :
    equiv V (pullNat u ν) = pullNat u (equiv V' ν)
  map_mulNat {V V' : A} (ν' : actionLeft M V' ⟶ 𝟭 M) (ν : actionLeft M V ⟶ 𝟭 M) :
    equiv (V' ⊗ V) (mulNat ν' ν) = mulNat (equiv V' ν') (equiv V ν)
  map_zero : equiv (𝟙_ A) (unitNat A 0) = unitNat A 0
  map_isActionEnd (e : 𝟭 M ⟶ 𝟭 M) (he : IsActionEnd A e) :
    ∃ e' : 𝟭 N ⟶ 𝟭 N, IsActionEnd A e' ∧ equiv (𝟙_ A) (unitNat A e) = unitNat A e'
  symm_isActionEnd (e : 𝟭 N ⟶ 𝟭 N) (he : IsActionEnd A e) :
    ∃ e' : 𝟭 M ⟶ 𝟭 M, IsActionEnd A e' ∧ equiv (𝟙_ A) (unitNat A e') = unitNat A e

namespace Realization

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {Ψ : DrinfeldCenter D ⥤ DrinfeldCenter A} [Ψ.Braided]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [ActionLinear k A M] [∀ X : A, PreservesFiniteColimits (actionLeft M X)]
  {N : Type u₄} [Category.{v₄} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  [ActionLinear k A N] [∀ X : A, PreservesFiniteColimits (actionLeft N X)]
  {F : D ⥤ (ModuleEnd k A M)ᴹᵒᵖ} [F.Monoidal] {F' : D ⥤ (ModuleEnd k A N)ᴹᵒᵖ} [F'.Monoidal]
  (θ : Realization k Ψ F) (θ' : Realization k Ψ F')

/-- The transformation out of the action of `Ψ Y` given by a morphism `Y ⟶ 𝟙` of `D`. -/
def natValue (Y : DrinfeldCenter D) (f : (forget D).obj Y ⟶ 𝟙_ D) :
    actionLeft M ((forget A).obj (Ψ.obj Y)) ⟶ 𝟭 M :=
  ModuleEnd.natTrans (θ.iso.hom.app Y ≫ F.map f ≫ η F).unmop

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- The components of `natValue`. -/
theorem natApp_natValue (Y : DrinfeldCenter D) (f : (forget D).obj Y ⟶ 𝟙_ D) (p : M) :
    natApp (θ.natValue Y f) p = (θ.app Y p).hom ≫
      (ModuleEnd.natTrans (F.map f).unmop).app p ≫ (ModuleEnd.natTrans (η F).unmop).app p := rfl

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- Restriction along a morphism of central objects. -/
theorem pullNat_natValue {Y Y' : DrinfeldCenter D} (g : Y ⟶ Y')
    (f : (forget D).obj Y' ⟶ 𝟙_ D) :
    pullNat ((forget A).map (Ψ.map g)) (θ.natValue Y' f) =
      θ.natValue Y ((forget D).map g ≫ f) := by
  refine natApp_ext fun p => ?_
  rw [natApp_pullNat, natApp_natValue, natApp_natValue, F.map_comp, unmop_comp,
    ModuleEnd.natTrans_comp, NatTrans.comp_app, Category.assoc]
  exact θ.app_naturality_centre_assoc g p _

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
set_option backward.isDefEq.respectTransparency false in
/-- The value at a product is the product of the values. -/
theorem natValue_tensor (Y Y' : DrinfeldCenter D) (f : (forget D).obj Y ⟶ 𝟙_ D)
    (f' : (forget D).obj Y' ⟶ 𝟙_ D) :
    pullNat ((halfBraiding (Ψ.obj Y') ((forget A).obj (Ψ.obj Y))).hom ≫
        (forget A).map (μ Ψ Y Y')) (θ.natValue (Y ⊗ Y') ((f ⊗ₘ f') ≫ (λ_ (𝟙_ D)).hom)) =
      mulNat (θ.natValue Y' f') (θ.natValue Y f) := by
  refine natApp_ext fun p => ?_
  have hm : μ F ((forget D).obj Y) ((forget D).obj Y') ≫
      F.map ((f ⊗ₘ f') ≫ (λ_ (𝟙_ D)).hom) ≫ η F =
        ((F.map f ≫ η F) ⊗ₘ (F.map f' ≫ η F)) ≫ (λ_ (𝟙_ _)).hom := by
    rw [F.map_comp, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      ← μ_natural_assoc, tensorHom_def' (η F) (η F)]
    simp [unitors_equal]
  have hh := congrArg (fun t => (ModuleEnd.natTrans (Quiver.Hom.unmop t)).app p) hm
  rw [← cancel_epi (αₗ ((forget A).obj (Ψ.obj Y')) ((forget A).obj (Ψ.obj Y)) p).inv,
    natApp_mulNat, Iso.inv_hom_id_assoc, natApp_pullNat, comp_actionHomLeft, Category.assoc,
    natApp_natValue, reassoc_of% θ.app_tensor Y Y' p, natApp_natValue, natApp_natValue]
  refine (congrArg (fun t => (θ.app Y' _).hom ≫
    (F.obj ((forget D).obj Y')).unmop.toFunctor.map (θ.app Y p).hom ≫ t) hh).trans ?_
  let G := (F.obj ((forget D).obj Y')).unmop
  let b : G ⟶ 𝟙_ (ModuleEnd k A M) := (F.map f' ≫ η F).unmop
  let a : (F.obj ((forget D).obj Y)).unmop ⟶ 𝟙_ (ModuleEnd k A M) := (F.map f ≫ η F).unmop
  change (θ.app Y' _).hom ≫ G.toFunctor.map (θ.app Y p).hom ≫
      ((ModuleEnd.natTrans b).app _ ≫ (ModuleEnd.natTrans a).app p) ≫ 𝟙 p =
    (forget A).obj (Ψ.obj Y') ⊴ₗ ((θ.app Y p).hom ≫ (ModuleEnd.natTrans a).app p) ≫
      (θ.app Y' p).hom ≫ (ModuleEnd.natTrans b).app p
  refine (congrArg (fun t => (θ.app Y' _).hom ≫ G.toFunctor.map (θ.app Y p).hom ≫ t)
    (Category.comp_id _)).trans ?_
  have hb := (ModuleEnd.natTrans b).naturality (θ.app Y p).hom
  have ha := (ModuleEnd.natTrans b).naturality ((θ.app Y p).hom ≫ (ModuleEnd.natTrans a).app p)
  refine Eq.trans ?_ ((congrArg (fun t => (θ.app Y' _).hom ≫ t) ha.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (ModuleEnd.natTrans b).app p)
      (θ.app_naturality Y' _).symm).trans (Category.assoc _ _ _))))
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ (ModuleEnd.natTrans a).app p) hb).trans (Category.assoc _ _ _)

variable (F) in
/-- The endomorphism of the identity given by an endomorphism of the unit of `D`. -/
def endNat (f : 𝟙_ D ⟶ 𝟙_ D) : 𝟭 M ⟶ 𝟭 M :=
  ModuleEnd.natTrans (ε F ≫ F.map f ≫ η F).unmop

variable (F) in
omit [Preadditive A] [Linear k A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [ActionLinear k A M] [∀ (X : A), PreservesFiniteColimits (actionLeft M X)] in
/-- The endomorphisms `endNat` commute with the action. -/
theorem isActionEnd_endNat (f : 𝟙_ D ⟶ 𝟙_ D) : IsActionEnd A (endNat F f) := fun c p =>
  (Category.id_comp _).symm.trans
    ((ModuleEnd.δₗ_natTrans (ε F ≫ F.map f ≫ η F).unmop c p).trans (Category.comp_id _))

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ (X : A), PreservesFiniteColimits (actionLeft M X)] in
/-- Zero is an `endNat`. -/
theorem endNat_zero [Preadditive D] [F.Additive] : endNat F (0 : 𝟙_ D ⟶ 𝟙_ D) = 0 := by
  rw [endNat, F.map_zero]
  refine NatTrans.ext (funext fun p => ?_)
  change (ModuleEnd.natTrans (ε F).unmop).app p ≫ (0 : _ ⟶ _) ≫ _ = 0
  rw [zero_comp, comp_zero]

omit [Preadditive A] [Linear k A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [ActionLinear k A M] [∀ (X : A), PreservesFiniteColimits (actionLeft M X)] in
/-- Every endomorphism of the identity that commutes with the action is an `endNat`, when `F` is
full. -/
theorem exists_eq_endNat [F.Full] (e : 𝟭 M ⟶ 𝟭 M) (he : IsActionEnd A e) :
    ∃ f : 𝟙_ D ⟶ 𝟙_ D, endNat F f = e := by
  let e' : 𝟙_ (ModuleEnd k A M) ⟶ 𝟙_ _ := ⟨e, fun c p => by
    change 𝟙 _ ≫ c ⊴ₗ e.app p = e.app (c ⊙ₗ p) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact he c p⟩
  refine ⟨F.preimage (η F ≫ e'.mop ≫ ε F), ?_⟩
  rw [endNat, F.map_preimage]
  simp only [Category.assoc, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η_assoc]
  erw [Category.comp_id]
  rfl

omit [MonoidalPreadditive A] [MonoidalLinear k A] in
/-- The value at the unit. -/
theorem natValue_unit (f : 𝟙_ D ⟶ 𝟙_ D) :
    pullNat ((forget A).map (ε Ψ)) (θ.natValue (𝟙_ _) f) =
      unitNat A (endNat F f) := by
  refine natApp_ext fun p => ?_
  change (forget A).map (ε Ψ) ⊵ₗ p ≫ (θ.app (𝟙_ (DrinfeldCenter D)) p).hom ≫
      (ModuleEnd.natTrans (F.map f).unmop).app p ≫ (ModuleEnd.natTrans (η F).unmop).app p =
    (λₗ[A] p).hom ≫ (ModuleEnd.natTrans (ε F).unmop).app p ≫
      (ModuleEnd.natTrans (F.map f).unmop).app p ≫ (ModuleEnd.natTrans (η F).unmop).app p
  have h := θ.app_unit p
  refine (cancel_epi (λₗ[A] p).inv).1 ?_
  rw [Iso.inv_hom_id_assoc, ← h]
  erw [Category.assoc, Category.assoc]
  rfl

section Equiv

variable [RigidCategory A] [HasFiniteBiproducts A] {ι : Type w'} [Fintype ι] {X : ι → A}
  (X' : ι → A) [∀ i, ExactPairing (X i) (X' i)] (h : IsSplitSemisimple k X)
  [Ψ.IsEquivalence]

variable (Ψ) in
/-- The central object of `D` over the induction of `V`. -/
def preInd (V : A) : DrinfeldCenter D :=
  Ψ.objPreimage (indCenter X' h V)

variable (Ψ) in
/-- The image of `preInd` is the induction of `V`. -/
def preIndIso (V : A) : Ψ.obj (preInd Ψ X' h V) ≅ indCenter X' h V :=
  Ψ.objObjPreimageIso _

variable [F.Full] [F.Faithful] [F'.Full] [F'.Faithful]

/-- Morphisms to the unit of `D` parametrise the transformations out of the action of `V`. -/
def natEquiv (V : A) :
    ((forget D).obj (preInd Ψ X' h V) ⟶ 𝟙_ D) ≃ (actionLeft M V ⟶ 𝟭 M) :=
  (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans <|
    (Iso.homCongr ((θ.iso.app (preInd Ψ X' h V)).symm ≪≫
      (centreAct k A M).mapIso (preIndIso Ψ X' h V)) (Functor.Monoidal.εIso F).symm).trans <|
    Equiv.trans
      { toFun := Quiver.Hom.unmop
        invFun := Quiver.Hom.mop
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } (extensionEquiv X' h)

/-- The parametrisation, unfolded. -/
theorem natEquiv_apply (V : A) (f : (forget D).obj (preInd Ψ X' h V) ⟶ 𝟙_ D) :
    θ.natEquiv X' h V f = pullNat (inductionUnit X' V h ≫
      (forget A).map (preIndIso Ψ X' h V).inv) (θ.natValue (preInd Ψ X' h V) f) := by
  refine natApp_ext fun p => ?_
  refine Eq.trans ?_ (congrArg (· ≫ natApp (θ.natValue _ f) p)
    (comp_actionHomLeft (inductionUnit X' V h)
      ((forget A).map (preIndIso Ψ X' h V).inv) p)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  change inductionUnit X' V h ⊵ₗ p ≫
      (((forget A).map (preIndIso Ψ X' h V).inv ⊵ₗ p ≫ (θ.app (preInd Ψ X' h V) p).hom) ≫
        (ModuleEnd.natTrans (F.map f).unmop).app p ≫ (ModuleEnd.natTrans (η F).unmop).app p) = _
  refine congrArg (_ ≫ ·) ?_
  exact Category.assoc _ _ _

/-- The morphism of central objects through which a morphism into a value of `Ψ` factors. -/
def factor {V : A} {Y : DrinfeldCenter D} (u : V ⟶ (forget A).obj (Ψ.obj Y)) :
    preInd Ψ X' h V ⟶ Y :=
  Ψ.preimage ((preIndIso Ψ X' h V).hom ≫ indDesc X' h u)

omit [Ψ.Braided] in
/-- A morphism into a value of `Ψ` factors through the unit of the induction. -/
theorem inductionUnit_factor {V : A} {Y : DrinfeldCenter D}
    (u : V ⟶ (forget A).obj (Ψ.obj Y)) :
    (inductionUnit X' V h ≫ (forget A).map (preIndIso Ψ X' h V).inv) ≫
      (forget A).map (Ψ.map (factor X' h u)) = u := by
  rw [factor, Ψ.map_preimage]
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans (congrArg (inductionUnit X' V h ≫ ·) ?_) (inductionUnit_indDesc X' h u)
  exact ((forget A).map_comp _ _).symm.trans (congrArg _ (Iso.inv_hom_id_assoc _ _))

/-- Restrictions of values are values of the parametrisation. -/
theorem natEquiv_factor {V : A} {Y : DrinfeldCenter D} (u : V ⟶ (forget A).obj (Ψ.obj Y))
    (f : (forget D).obj Y ⟶ 𝟙_ D) :
    θ.natEquiv X' h V ((forget D).map (factor X' h u) ≫ f) = pullNat u (θ.natValue Y f) := by
  rw [natEquiv_apply, ← pullNat_natValue, ← pullNat_comp, inductionUnit_factor]

/-- The bijection between the transformations out of the action of `V` on `M` and on `N`. -/
def transferEquiv (V : A) : (actionLeft M V ⟶ 𝟭 M) ≃ (actionLeft N V ⟶ 𝟭 N) :=
  (θ.natEquiv X' h V).symm.trans (θ'.natEquiv X' h V)

/-- The bijection carries the values of one realisation to those of the other. -/
theorem transferEquiv_pullNat_natValue {V : A} {Y : DrinfeldCenter D}
    (u : V ⟶ (forget A).obj (Ψ.obj Y)) (f : (forget D).obj Y ⟶ 𝟙_ D) :
    θ.transferEquiv θ' X' h V (pullNat u (θ.natValue Y f)) = pullNat u (θ'.natValue Y f) := by
  rw [← natEquiv_factor θ X' h, ← natEquiv_factor θ' X' h, transferEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply]

include θ X' h in
/-- Every transformation out of an action is the restriction of a value. -/
theorem exists_eq_pullNat_natValue {V : A} (ν : actionLeft M V ⟶ 𝟭 M) :
    ∃ (Y : DrinfeldCenter D) (u : V ⟶ (forget A).obj (Ψ.obj Y))
      (f : (forget D).obj Y ⟶ 𝟙_ D), pullNat u (θ.natValue Y f) = ν :=
  ⟨_, _, (θ.natEquiv X' h V).symm ν,
    (natEquiv_apply θ X' h V _).symm.trans ((θ.natEquiv X' h V).apply_symm_apply ν)⟩

include X' h in
/-- **Two realisations of an equivalence of centres have a transfer.** -/
theorem nonempty_natTransfer [Preadditive D] [F.Additive] [F'.Additive]
    (θ : Realization k Ψ F) (θ' : Realization k Ψ F') : Nonempty (NatTransfer A M N) := by
  refine ⟨
    { equiv := θ.transferEquiv θ' X' h
      map_pullNat := fun {V V'} w ν => ?_
      map_mulNat := fun {V V'} ν' ν => ?_
      map_zero := ?_
      map_isActionEnd := fun e he => ?_
      symm_isActionEnd := fun e he => ?_ }⟩
  · obtain ⟨Y, u, f, rfl⟩ := θ.exists_eq_pullNat_natValue X' h ν
    rw [transferEquiv_pullNat_natValue, ← pullNat_comp, ← pullNat_comp,
      transferEquiv_pullNat_natValue]
  · obtain ⟨Y', u', f', rfl⟩ := θ.exists_eq_pullNat_natValue X' h ν'
    obtain ⟨Y, u, f, rfl⟩ := θ.exists_eq_pullNat_natValue X' h ν
    rw [transferEquiv_pullNat_natValue, transferEquiv_pullNat_natValue, mulNat_pullNat,
      mulNat_pullNat, ← natValue_tensor, ← natValue_tensor, ← pullNat_comp, ← pullNat_comp,
      transferEquiv_pullNat_natValue]
  · rw [← endNat_zero (F := F), ← endNat_zero (F := F'), ← natValue_unit θ, ← natValue_unit θ']
    exact transferEquiv_pullNat_natValue θ θ' X' h _ _
  · obtain ⟨f, rfl⟩ := exists_eq_endNat (F := F) e he
    refine ⟨endNat F' f, isActionEnd_endNat F' f, ?_⟩
    rw [← natValue_unit θ, ← natValue_unit θ']
    exact transferEquiv_pullNat_natValue θ θ' X' h _ _
  · obtain ⟨f, rfl⟩ := exists_eq_endNat (F := F') e he
    refine ⟨endNat F f, isActionEnd_endNat F f, ?_⟩
    rw [← natValue_unit θ, ← natValue_unit θ']
    exact transferEquiv_pullNat_natValue θ θ' X' h _ _

end Equiv

end Realization

end TensorCat.KongZheng
