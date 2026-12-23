/-
Natural transformations out of an action extend to the action of the induced central object.
-/
import Canon.Lemmas.Center.InductionCoend
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Realization
import Canon.Lemmas.TensorCat.MoritaCentre.InductionExistence

/-!
# Extending natural transformations along the induction to the centre

Let a rigid category `A` with a finite split semisimple family act on `M`. A natural
transformation `V ⊙ₗ - ⟶ 𝟭` is the restriction along the unit `V ⟶ ind V` of exactly one morphism
of module endofunctors from the action of the central object `ind V` to the identity.

* `TensorCat.KongZheng.conjIota_actionHomLeft_comp`: composites with the canonical morphisms of
  the induction are adjuncts.
* `TensorCat.KongZheng.extendNat`, `TensorCat.KongZheng.restrictNat`: the two directions.
* `TensorCat.KongZheng.extensionEquiv`: they are inverse to each other.
-/

universe w w' v₁ u₁ v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open CategoryTheory.Semisimple Pivotal
open CenterInduction (IsSplitSemisimple iota conjIota inductionUnit indObj sigma prj)

noncomputable section

namespace TensorCat.KongZheng

open MoritaCentre (indCenter)
open ModFunctor (toCenter)

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [ActionLinear k A M]
  {ι : Type w'} [Fintype ι] {X : ι → A} (X' : ι → A) [∀ i, ExactPairing (X i) (X' i)]
  {V : A} [HasBiproduct (CenterInduction.summand X X' V)] (h : IsSplitSemisimple k X)

omit [MonoidalPreadditive A] [MonoidalLinear k A] [Preadditive M] [Linear k M] [ActionLinear k A M]
  [Fintype ι] in
/-- A composite with a canonical morphism of the induction is the transpose of the composite
with the corresponding summand. -/
theorem conjIota_actionHomLeft_comp (Z Z' : A) [ExactPairing Z Z'] {p r : M}
    (g : indObj X X' V ⊙ₗ p ⟶ r) :
    conjIota X' V h Z Z' ⊵ₗ p ≫ (αₗ Z (indObj X X' V) p).hom ≫ Z ⊴ₗ g =
      ((λₗ ((V ⊗ Z) ⊙ₗ p)).inv ≫ η_ Z Z' ⊵ₗ ((V ⊗ Z) ⊙ₗ p) ≫
        (αₗ Z Z' ((V ⊗ Z) ⊙ₗ p)).hom) ≫
          Z ⊴ₗ ((αₗ Z' (V ⊗ Z) p).inv ≫ iota X' V h Z Z' ⊵ₗ p ≫ g) := by
  dsimp only [conjIota]
  simp [associator_hom_actionHomLeft, leftUnitor_inv_actionHomLeft]

/-- Morphisms out of the induced object acting on `p` agree when their composites with the
canonical morphisms do. -/
theorem indObj_action_hom_ext {p r : M} {g g' : indObj X X' V ⊙ₗ p ⟶ r}
    (hg : ∀ i, conjIota X' V h (X i) (X' i) ⊵ₗ p ≫ (αₗ (X i) (indObj X X' V) p).hom ≫
        X i ⊴ₗ g =
      conjIota X' V h (X i) (X' i) ⊵ₗ p ≫ (αₗ (X i) (indObj X X' V) p).hom ≫ X i ⊴ₗ g') :
    g = g' := by
  have : (actionRight A p).Additive :=
    ⟨fun {_ _ f f'} => ActionLinear.add_actionHomLeft (k := k) f f' p⟩
  refine CenterInduction.map_indObj_hom_ext X' V (actionRight A p) fun i => ?_
  have key := hg i
  rw [conjIota_actionHomLeft_comp, conjIota_actionHomLeft_comp] at key
  have key' : (αₗ (X' i) (V ⊗ X i) p).inv ≫ iota X' V h (X i) (X' i) ⊵ₗ p ≫ g =
      (αₗ (X' i) (V ⊗ X i) p).inv ≫ iota X' V h (X i) (X' i) ⊵ₗ p ≫ g' :=
    ((actionLeftAdjunction M (X i) (X' i)).homEquiv ((V ⊗ X i) ⊙ₗ p) r).injective (by
      erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      exact key)
  have key'' := (cancel_epi _).1 key'
  rw [CenterInduction.iota_family] at key''
  exact key''

variable (ν : actionLeft M V ⟶ 𝟭 M)

/-- The component at `p` of a transformation out of the action of `V`. -/
def natApp (p : M) : V ⊙ₗ p ⟶ p :=
  ν.app p

omit [Preadditive A] [Linear k A] [MonoidalPreadditive A] [MonoidalLinear k A] [Preadditive M]
  [Linear k M] [ActionLinear k A M] in
/-- The components are natural. -/
@[reassoc]
theorem natApp_naturality {p p' : M} (f : p ⟶ p') :
    V ⊴ₗ f ≫ natApp ν p' = natApp ν p ≫ f :=
  ν.naturality f

/-- The component on `Z' ⊗ V ⊗ Z` of the extension. -/
def extendComp (p : M) (Z Z' : A) [ExactPairing Z Z'] : (Z' ⊗ V ⊗ Z) ⊙ₗ p ⟶ p :=
  (αₗ Z' (V ⊗ Z) p).hom ≫ Z' ⊴ₗ ((αₗ V Z p).hom ≫ natApp ν (Z ⊙ₗ p)) ≫
    (αₗ Z' Z p).inv ≫ ε_ Z Z' ⊵ₗ p ≫ (λₗ p).hom

omit [Preadditive A] [Linear k A] [MonoidalPreadditive A] [MonoidalLinear k A] [Preadditive M]
  [Linear k M] [ActionLinear k A M] in
/-- The components of the extension are dinatural. -/
theorem extendComp_dinatural (p : M) (Z Z' W W' : A) [ExactPairing Z Z'] [ExactPairing W W']
    (f : Z ⟶ W) :
    CenterInduction.dmap V (rightMate Z Z' W W' f) (𝟙 Z) ⊵ₗ p ≫ extendComp ν p Z Z' =
      CenterInduction.dmap V (𝟙 W') f ⊵ₗ p ≫ extendComp ν p W W' := by
  have hε : rightMate Z Z' W W' f ▷ Z ≫ ε_ Z Z' = W' ◁ f ≫ ε_ W W' := by
    rw [rightMate_evaluation]
  have hε' := congrArg (fun t => t ⊵ₗ p) hε
  simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
    Category.assoc] at hε'
  rw [cancel_epi] at hε'
  have hν := congrArg (fun t => W' ⊴ₗ t) (natApp_naturality ν (f ⊵ₗ p))
  simp only [actionHomRight_comp] at hν
  have h1 : (W' ◁ V ◁ f) ⊵ₗ p ≫ (αₗ W' (V ⊗ W) p).hom ≫ W' ⊴ₗ (αₗ V W p).hom =
      (αₗ W' (V ⊗ Z) p).hom ≫ W' ⊴ₗ (αₗ V Z p).hom ≫ W' ⊴ₗ V ⊴ₗ f ⊵ₗ p := by
    simp
  have h2 : (rightMate Z Z' W W' f ▷ (V ⊗ Z)) ⊵ₗ p ≫ (αₗ Z' (V ⊗ Z) p).hom =
      (αₗ W' (V ⊗ Z) p).hom ≫ rightMate Z Z' W W' f ⊵ₗ ((V ⊗ Z) ⊙ₗ p) :=
    by simp
  dsimp only [extendComp, CenterInduction.dmap]
  rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    id_whiskerRight, Category.id_comp, actionHomRight_comp, actionHomRight_comp, Category.assoc,
    Category.assoc, reassoc_of% h2, reassoc_of% h1, ← action_exchange_assoc,
    ← action_exchange_assoc, reassoc_of% hε', reassoc_of% hν]

/-- The components at `p` of the extension. -/
def extendApp (p : M) : indObj X X' V ⊙ₗ p ⟶ p :=
  ∑ i, prj X X' V i ⊵ₗ p ≫ extendComp ν p (X i) (X' i)

/-- The extension restricts along the canonical morphisms to `ν`. -/
theorem conjIota_extendApp (p : M) (Z Z' : A) [ExactPairing Z Z'] :
    conjIota X' V h Z Z' ⊵ₗ p ≫ (αₗ Z (indObj X X' V) p).hom ≫ Z ⊴ₗ extendApp X' ν p =
      (αₗ V Z p).hom ≫ natApp ν (Z ⊙ₗ p) := by
  have : (actionRight A p).Additive :=
    ⟨fun {_ _ f f'} => ActionLinear.add_actionHomLeft (k := k) f f' p⟩
  have key : iota X' V h Z Z' ⊵ₗ p ≫ extendApp X' ν p = extendComp ν p Z Z' :=
    CenterInduction.map_iota_desc X' V (actionRight A p) h
      (fun Z Z' _ => extendComp ν p Z Z')
      (fun Z Z' W W' _ _ f => extendComp_dinatural ν p Z Z' W W' f) Z Z'
  rw [conjIota_actionHomLeft_comp, key, extendComp, Iso.inv_hom_id_assoc]
  have hz := coevaluation_actionHomRight_evaluation Z Z' p
  have hn : (αₗ V Z p).hom ≫ natApp ν (Z ⊙ₗ p) ≫ (λₗ (Z ⊙ₗ p)).inv ≫
      η_ Z Z' ⊵ₗ (Z ⊙ₗ p) ≫ (αₗ Z Z' (Z ⊙ₗ p)).hom =
      ((λₗ ((V ⊗ Z) ⊙ₗ p)).inv ≫ η_ Z Z' ⊵ₗ ((V ⊗ Z) ⊙ₗ p) ≫
        (αₗ Z Z' ((V ⊗ Z) ⊙ₗ p)).hom) ≫
          Z ⊴ₗ Z' ⊴ₗ ((αₗ V Z p).hom ≫ natApp ν (Z ⊙ₗ p)) :=
    ((Category.assoc _ _ _).symm.trans ((actionLeftAdjunction M Z Z').unit.naturality
      ((αₗ V Z p).hom ≫ natApp ν (Z ⊙ₗ p))))
  simp only [actionHomRight_comp, Category.assoc] at hz hn ⊢
  rw [← reassoc_of% hn, hz, Category.comp_id]

/-- The extension restricts along the unit of the induction to `ν`. -/
theorem inductionUnit_extendApp (p : M) :
    inductionUnit X' V h ⊵ₗ p ≫ extendApp X' ν p = natApp ν p := by
  have hn : (αₗ V (𝟙_ A) p).hom ≫ natApp ν (𝟙_ A ⊙ₗ p) ≫ (λₗ p).hom =
      (ρ_ V).hom ⊵ₗ p ≫ natApp ν p := by
    rw [← natApp_naturality, rightUnitor_actionHom, Category.assoc]
  have h1 := conjIota_extendApp X' h ν p (𝟙_ A) (𝟙_ A)
  rw [CenterInduction.inductionUnit_eq, ← cancel_epi ((ρ_ V).hom ⊵ₗ p), ← hn, ← reassoc_of% h1]
  simp only [comp_actionHomLeft, Category.assoc, hom_inv_actionHomLeft_assoc,
    leftUnitor_actionHom, actionUnitIso_hom_naturality]

variable [∀ X : A, PreservesFiniteColimits (actionLeft M X)] [RigidCategory A]
  [HasFiniteBiproducts A]

variable (V) in
/-- The action of the induced central object. -/
abbrev indAct : ModuleEnd k A M :=
  centerObj k M (toCenter (indCenter X' h V))

/-- **The extension of `ν` to the action of the induced central object.** -/
def extendNat : indAct (M := M) X' V h ⟶ 𝟙_ (ModuleEnd k A M) :=
  ⟨{ app := extendApp X' ν
     naturality := fun p p' f => by
       refine indObj_action_hom_ext X' h fun i => ?_
       have hn := natApp_naturality ν (X i ⊴ₗ f)
       change _ ≫ _ ≫ X i ⊴ₗ (indObj X X' V ⊴ₗ f ≫ extendApp X' ν p') =
         _ ≫ _ ≫ X i ⊴ₗ (extendApp X' ν p ≫ f)
       have ha : (αₗ (X i) (indObj X X' V) p).hom ≫ X i ⊴ₗ indObj X X' V ⊴ₗ f =
           (X i ⊗ indObj X X' V) ⊴ₗ f ≫ (αₗ (X i) (indObj X X' V) p').hom := by
         simp
       rw [actionHomRight_comp, actionHomRight_comp,
         reassoc_of% conjIota_extendApp X' h ν p (X i) (X' i), ← hn, reassoc_of% ha,
         ← action_exchange_assoc, conjIota_extendApp X' h ν p' (X i) (X' i)]
       simp },
    fun c p => by
      change (centerAction (toCenter (indCenter X' h V)) c p).inv ≫ c ⊴ₗ extendApp X' ν p =
        extendApp X' ν (c ⊙ₗ p) ≫ 𝟙 _
      rw [Category.comp_id]
      refine indObj_action_hom_ext X' h fun i => ?_
      rw [conjIota_extendApp, centerAction_inv]
      have hσ : ((toCenter (indCenter X' h V)).2.β c).hom = sigma X' V h c cᘁ := rfl
      change _ ≫ _ ≫ X i ⊴ₗ (((αₗ (indObj X X' V) c p).inv ≫ _ ⊵ₗ p ≫ _) ≫ _) = _
      rw [hσ]
      have h1 := congrArg (fun t => t ⊵ₗ p)
        (CenterInduction.conjIota_sigma X' V h (X i) (X' i) c cᘁ)
      have h2 := conjIota_extendApp X' h ν p (X i ⊗ c) (cᘁ ⊗ X' i)
      have hn := natApp_naturality ν (αₗ (X i) c p).hom
      simp only [comp_actionHomLeft, associator_hom_actionHomLeft,
        whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft, actionHomRight_comp,
        Category.assoc] at h1 h2 ⊢
      simp only [Iso.inv_hom_id_assoc] at h1
      have h3 := congrArg (fun t => (αₗ (V ⊗ X i) c p).inv ≫ t ≫
        (αₗ (X i) (c ⊗ indObj X X' V) p).hom ≫ X i ⊴ₗ (αₗ c (indObj X X' V) p).hom ≫
          X i ⊴ₗ c ⊴ₗ extendApp X' ν p) h1
      simp only [Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_inv_hom_assoc] at h3
      refine h3.trans ?_
      have ha : (αₗ (X i) c (indObj X X' V ⊙ₗ p)).hom ≫ X i ⊴ₗ c ⊴ₗ extendApp X' ν p =
          (X i ⊗ c) ⊴ₗ extendApp X' ν p ≫ (αₗ (X i) c p).hom := by
        simp
      rw [ha, reassoc_of% h2, ← hn]
      simp⟩

/-- The restriction along the unit of the induction. -/
def restrictNat (g : indAct (M := M) X' V h ⟶ 𝟙_ (ModuleEnd k A M)) : actionLeft M V ⟶ 𝟭 M :=
  (curriedAction A M).map (inductionUnit X' V h) ≫ ModuleEnd.natTrans g

/-- **Natural transformations `V ⊙ₗ - ⟶ 𝟭` are the morphisms of module endofunctors out of the
action of the induced central object.** -/
def extensionEquiv :
    (indAct (M := M) X' V h ⟶ 𝟙_ (ModuleEnd k A M)) ≃ (actionLeft M V ⟶ 𝟭 M) where
  toFun g := restrictNat X' h g
  invFun ν := extendNat X' h ν
  left_inv g := ModuleEnd.hom_ext fun p => indObj_action_hom_ext X' h fun i => by
    change _ ≫ _ ≫ X i ⊴ₗ extendApp X' (restrictNat X' h g) p = _
    rw [conjIota_extendApp]
    change (αₗ V (X i) p).hom ≫ inductionUnit X' V h ⊵ₗ (X i ⊙ₗ p) ≫
      (ModuleEnd.natTrans g).app (X i ⊙ₗ p) = _
    have hg : (ModuleEnd.natTrans g).app (X i ⊙ₗ p) =
        (centerAction (toCenter (indCenter X' h V)) (X i) p).inv ≫
          X i ⊴ₗ (ModuleEnd.natTrans g).app p :=
      ((Category.comp_id _).symm.trans (ModuleEnd.δₗ_natTrans g (X i) p).symm)
    rw [hg, centerAction_inv, ← CenterInduction.inductionUnit_sigma X' V h (X i) (X' i)]
    have hσ : ((toCenter (indCenter X' h V)).2.β (X i)).hom = sigma X' V h (X i) (X' i) :=
      CenterInduction.induction_β_hom X' V h (X i) (X' i)
    rw [hσ]
    change _ ≫ _ ≫ ((αₗ (indObj X X' V) (X i) p).inv ≫ _ ⊵ₗ p ≫
      (αₗ (X i) (indObj X X' V) p).hom) ≫ _ = _
    simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, Category.assoc]
    erw [Category.assoc, Category.assoc]
    rfl
  right_inv ν := NatTrans.ext (funext fun p => inductionUnit_extendApp X' h ν p)

end TensorCat.KongZheng
