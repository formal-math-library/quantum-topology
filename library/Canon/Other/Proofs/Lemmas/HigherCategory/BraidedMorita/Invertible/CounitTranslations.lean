import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.TwoSidedBimodule
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing.Mop
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Counit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.TwoSidedAction

/-!
# Translations of the counit bimodule

For a central algebra `C`, a composite `Q` of `C` and its second opposite acts on that opposite
from both sides, with the acting category moved past pairs by the inverse half-braidings. So the
module transformations of right translations, and the compact-preserving module endofunctors, are
described by the centre of the opposite.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear

namespace Canon.CentralAlgebra

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k} {C : CentralAlgebra A B}
  {Q : CentralAlgebra A A} {γ : CentralAlgebraComposition C C.mopInv Q}
  (G : Q.carrier ⥤ (CocontinuousLinearFunctor k C.mopInv.carrier C.mopInv.carrier)ᴹᵒᵖ) [G.Monoidal]
  (α : γ.proj ⋙ G ≅ C.mopInvPairing.copairAction) [NatTrans.IsMonoidal α.hom]

variable (C) in
/-- Pairs of the opposites, as pairs of `C` and its second opposite. -/
noncomputable abbrev unfoldPairs :
    C.mopInv.carrierᴹᵒᵖ × C.mopInv.carrier ⥤ C.carrier × C.mopInv.carrier :=
  (mopMopEquivalence C.carrier).functor.prod (𝟭 C.mopInv.carrier)

noncomputable instance : (unfoldPairs C).Monoidal :=
  inferInstanceAs ((mopMopEquivalence C.carrier).functor.prod (𝟭 C.carrierᴹᵒᵖ)).Monoidal

/-- On unfolded pairs the composite acts by multiplication from both sides. -/
noncomputable def unfoldPairsIso :
    (unfoldPairs C ⋙ γ.proj) ⋙ G ≅ C.mopInv.toTensorCat.twoSidedTensorMop :=
  NatIso.ofComponents (fun p ↦ α.app ((unfoldPairs C).obj p))
    fun f ↦ α.hom.naturality ((unfoldPairs C).map f)

variable (C) in
/-- Unfolding pairs and folding them back changes nothing. -/
noncomputable def unfoldPairsFold :
    unfoldPairs C ⋙ C.mopInvPairing.functor.prod (𝟭 C.mopInv.carrier) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

instance : NatTrans.IsMonoidal (unfoldPairsFold C).hom where
  unit := Prod.ext (MonoidalOpposite.hom_ext (MonoidalOpposite.hom_ext (by
    change (𝟙 (𝟙_ C.carrier) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp))) (MonoidalOpposite.hom_ext (by
    change (𝟙 (𝟙_ C.carrier) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp))
  tensor p q := Prod.ext (MonoidalOpposite.hom_ext (MonoidalOpposite.hom_ext (by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 p.1.unmop.unmop ⊗ₘ 𝟙 q.1.unmop.unmop) ≫ 𝟙 _
    simp))) (MonoidalOpposite.hom_ext (by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 q.2.unmop ⊗ₘ 𝟙 p.2.unmop) ≫ 𝟙 _
    simp))

instance : NatTrans.IsMonoidal (unfoldPairsIso G α).hom := by
  let t := Functor.isoWhiskerLeft (unfoldPairs C) α ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (unfoldPairsFold C) _ ≪≫ Functor.leftUnitor _
  have h : (unfoldPairsIso G α).hom = (Functor.associator _ _ _).hom ≫ t.hom :=
    NatTrans.ext (funext fun p ↦ by
      simp [t, unfoldPairsIso, unfoldPairsFold]
      exact ((congrArg (_ ≫ ·) (C.mopInv.toTensorCat.twoSidedTensorMop.map_id p)).trans
        (Category.comp_id _)).symm)
  rw [h]
  simp only [t, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Iso.symm_hom]
  infer_instance

attribute [local instance] MopPairing.counitRightAction

/-- The commutation on a pair cancels the passage of an object of the centre. -/
private theorem middle_throughPair {V : Type*} [Category V] [MonoidalCategory V] {z : V}
    (hz : HalfBraiding z) (c m e : V) {x y : V} (f : x ⟶ ((c ⊗ m) ⊗ e) ⊗ z)
    (i : (c ⊗ (m ⊗ z)) ⊗ e ⟶ y) (j : y ⟶ (c ⊗ (m ⊗ z)) ⊗ e) (h : i ≫ j = 𝟙 _) :
    (f ≫ (λ_ ((c ⊗ m) ⊗ e)).inv ▷ z ≫
        ((((α_ (𝟙_ V) (c ⊗ m) e).inv ≫ (α_ (𝟙_ V) c m).inv ▷ e) ▷ z ≫ (α_ _ e z).hom) ≫
          ((((λ_ c).hom ≫ (ρ_ c).inv) ▷ m) ⊗ₘ (hz.β e).inv) ≫
            (α_ _ z e).inv ≫
              ((α_ c (𝟙_ V) m).hom ▷ z ≫ (α_ c (𝟙_ V ⊗ m) z).hom) ▷ e) ≫
          (c ◁ (λ_ m).hom ▷ z) ▷ e ≫ i) ≫
      j ≫ ((α_ c m z).inv ▷ e ≫ (α_ (c ⊗ m) z e).hom ≫ (c ⊗ m) ◁ (hz.β e).hom ≫
        (α_ (c ⊗ m) e z).inv) = f := by
  simp only [Category.assoc]
  rw [reassoc_of% h]
  refine (congrArg (f ≫ ·) ?_).trans (Category.comp_id _)
  simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
  calc _ = (α_ (c ⊗ m) e z).hom ≫ (c ⊗ m) ◁ ((hz.β e).inv ≫ (hz.β e).hom) ≫
        (α_ (c ⊗ m) e z).inv := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal
    _ = _ := by simp

/-- On a pair the actions of the counit commute by the half-braidings. -/
theorem counit_middle_pair (p : C.mopInv.carrierᴹᵒᵖ × C.mopInv.carrier) (m : C.mopInv.carrier)
    (b : A.carrier) :
    letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
      (MopPairing.leftEndofunctor G)
    ((C.mopInvPairing.counitComparison G α).middle (γ.proj.obj ((unfoldPairs C).obj p)) m b).hom ≫
        (α.hom.app ((unfoldPairs C).obj p)).unmop.hom.app _ ≫
          DrinfeldCenter.throughPair (C.mopInv.central.right.obj b) p.2 m p.1.unmop =
      (α.hom.app ((unfoldPairs C).obj p)).unmop.hom.app m ▷
        (C.mopInv.central.right.obj b).1 := by
  let y := (unfoldPairs C).obj p
  have hμ : ∀ X Y, μ (cocontinuousMopι (k := k) (P := C.mopInv.carrier)) X Y = 𝟙 _ :=
    fun _ _ ↦ rfl
  have hδ : ∀ X Y, δ (cocontinuousMopι (k := k) (P := C.mopInv.carrier)) X Y = 𝟙 _ :=
    fun _ _ ↦ rfl
  let h := C.mopInvPairing
  let := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (MopPairing.leftEndofunctor G)
  refine (congrArg (· ≫ _) (LeftCentralComparison.ofEndofunctor_middle Q.central.left
    (MopPairing.leftEndofunctor G)
    (h.counitLeftIso G α) (fun a b ↦ (β_ a b).inv) Q.μ_left_map_swap
    (C.mopInv.toTensorCat.ofCoCentralRight C.mopInv.central.right) _ _ _ _ (γ.proj.obj y) m b
    (cocontinuousMopι.mapIso (α.app y)) _ (by
      rw [h.counitLeftIso_hom_app G α b]
      simp only [comp_μ, comp_δ]
      erw [hμ, hδ, Category.id_comp, Category.comp_id]
      exact congrArg (cocontinuousMopι (k := k) (P := C.mopInv.carrier)).map
        (h.counitLeftIso_crossing G α b y)))).trans ?_
  let e := p.1.unmop
  let c := p.2
  let z := C.mopInv.central.right.obj b
  change (_ ▷ z.1 ≫ (λ_ ((c ⊗ m) ⊗ e)).inv ▷ z.1 ≫
      ((((α_ (𝟙_ C.mopInv.carrier) (c ⊗ m) e).inv ≫
            (α_ (𝟙_ C.mopInv.carrier) c m).inv ▷ e) ▷ z.1 ≫ (α_ _ e z.1).hom) ≫
        ((((λ_ c).hom ≫ (ρ_ c).inv) ▷ m) ⊗ₘ (z.2.β e).inv) ≫
          (α_ _ z.1 e).inv ≫
            ((α_ c (𝟙_ C.mopInv.carrier) m).hom ▷ z.1 ≫
              (α_ c (𝟙_ C.mopInv.carrier ⊗ m) z.1).hom) ▷ e) ≫
      (c ◁ (λ_ m).hom ▷ z.1) ▷ e ≫ (α.inv.app y).unmop.hom.app (m ⊗ z.1)) ≫
    (α.hom.app y).unmop.hom.app (m ⊗ z.1) ≫
      ((α_ c m z.1).inv ▷ e ≫ (α_ (c ⊗ m) z.1 e).hom ≫ (c ⊗ m) ◁ (z.2.β e).hom ≫
        (α_ (c ⊗ m) e z.1).inv) =
    (α.hom.app y).unmop.hom.app m ▷ z.1
  have hα : (α.inv.app y).unmop.hom.app (m ⊗ z.1) ≫ (α.hom.app y).unmop.hom.app (m ⊗ z.1) = 𝟙 _ :=
    congrArg (fun t ↦ t.unmop.hom.app (m ⊗ z.1)) (α.inv_hom_id_app y)
  exact middle_throughPair z.2 c m e _ _ _ hα

variable (hG : ∀ m, IsCocontinuousLinear k
  ((G ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))

/-- The right actions of the counit preserve colimits. -/
theorem preservesColimits_counit (d : (CentralAlgebra.id A).carrier) :
    PreservesColimitsOfSize.{v, v}
    (MonoidalRightAction.actionRight (C.mopInvPairing.counit G α hG).carrier d) :=
  (C.mopInvPairing.counit G α hG).preservesColimits_right d

/-- The two-sided action of pairs in the counit. -/
noncomputable abbrev counitTwoSidedAction :
    letI := leftActionOfCocontinuous G
    TwoSidedAction (unfoldPairs C ⋙ γ.proj) :=
  TwoSidedAction.ofEndofunctor C.mopInv.toTensorCat (unfoldPairs C ⋙ γ.proj) G (unfoldPairsIso G α)

/-- The translations of the counit are translations by objects of the centre. -/
noncomputable def counitTranslationIso (d : (CentralAlgebra.id A).carrier) :
    haveI := preservesColimits_counit G α hG
    tensorRight (C.mopInv.central.right.obj d).1 ≅ (d ⊙ₗ CocontinuousModuleFunctor.idObj k
      Q.carrier (C.mopInvPairing.counit G α hG).carrier).obj.functor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

/-- The commutation read backwards is the passage of an object of the centre. -/
private theorem comparison_of_middle {V : Type*} [Category V] {X Y Z W : V} (m : X ≅ Y)
    (j : Y ⟶ Z) (i : Z ⟶ Y) (t : Z ⟶ W) (f : X ⟶ W) (μ' : Y ⟶ X) (hμ : μ' = m.inv)
    (hi : i ≫ j = 𝟙 _) (hm : m.hom ≫ j ≫ t = f) : i ≫ μ' ≫ f = t := by
  subst hm hμ
  rw [Iso.inv_hom_id_assoc, reassoc_of% hi]

/-- The translations of the counit pass pairs by the half-braidings. -/
theorem counitTranslationIso_comparison (d : (CentralAlgebra.id A).carrier)
    (p : C.mopInv.carrierᴹᵒᵖ × C.mopInv.carrier) (x : C.mopInv.carrier) :
    haveI := preservesColimits_counit G α hG
    letI : MonoidalLeftAction Q.carrier C.mopInv.carrier :=
      (C.mopInvPairing.counit G α hG).leftAction
    letI F := d ⊙ₗ CocontinuousModuleFunctor.idObj k Q.carrier
      (C.mopInvPairing.counit G α hG).carrier
    (p.2 ◁ (counitTranslationIso G α hG d).hom.app x) ▷ p.1.unmop ≫
        (@TwoSidedAction.comparison _ _ _ _ _ _ _ _ _ (counitTwoSidedAction G α) F.obj.functor
          F.obj.leftLinear p x).hom =
      DrinfeldCenter.throughPair (C.mopInv.central.right.obj d) p.2 x p.1.unmop ≫
        (counitTranslationIso G α hG d).hom.app ((p.2 ⊗ x) ⊗ p.1.unmop) := by
  let y := (unfoldPairs C).obj p
  let z := C.mopInv.central.right.obj d
  have := preservesColimits_counit G α hG
  have hm := counit_middle_pair G α p x d
  let M := C.mopInvPairing.counit G α hG
  have hF : μₗ (d ⊙ₗ CocontinuousModuleFunctor.idObj k Q.carrier M.carrier).obj.functor
      (γ.proj.obj y) x =
        (BimoduleCategory.middle k (γ.proj.obj y) (show M.carrier from x) d).inv :=
    CocontinuousModuleFunctor.μₗ_action_idObj d (γ.proj.obj y) (show M.carrier from x)
  have hα : (α.inv.app y).unmop.hom.app (x ⊗ z.1) ≫ (α.hom.app y).unmop.hom.app (x ⊗ z.1) = 𝟙 _ :=
    congrArg (fun t ↦ t.unmop.hom.app (x ⊗ z.1)) (α.inv_hom_id_app y)
  have h₁ : (p.2 ◁ 𝟙 (x ⊗ z.1)) ▷ p.1.unmop = 𝟙 _ := by simp
  exact ((congrArg (· ≫ _) h₁).trans (Category.id_comp _)).trans
    ((comparison_of_middle _ _ _ _ _ _ hF hα hm).trans (Category.comp_id _).symm)

/-- A square, read with both isomorphisms inverted. -/
private theorem inv_comp_of_comp {V : Type*} [Category V] {a b c e : V} (i : a ≅ b) (i' : c ≅ e)
    {f : a ⟶ c} {g : b ⟶ e} (h : i.hom ≫ g = f ≫ i'.hom) : i.inv ≫ f = g ≫ i'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- When the second central functor is bijective on morphisms between two objects, each
transformation of translations of the counit compatible with the middle isomorphisms is the action
of exactly one morphism. -/
theorem existsUnique_actionHomRight_counit {d d' : (CentralAlgebra.id A).carrier}
    (hR : Function.Bijective fun g : d ⟶ d' ↦ C.mopInv.central.right.map g)
    (φ : MonoidalRightAction.actionRight (C.mopInvPairing.counit G α hG).carrier d ⟶
      MonoidalRightAction.actionRight (C.mopInvPairing.counit G α hG).carrier d')
    (hφ : ∀ (c : Q.carrier) (m : (C.mopInvPairing.counit G α hG).carrier),
      (BimoduleCategory.middle k c m d).hom ≫ c ⊴ₗ φ.app m =
        φ.app (c ⊙ₗ m) ≫ (BimoduleCategory.middle k c m d').hom) :
    ∃! g : d ⟶ d', ∀ m, φ.app m = m ⊴ᵣ g := by
  have := preservesColimits_counit G α hG
  let M := C.mopInvPairing.counit G α hG
  let F := fun d : (CentralAlgebra.id A).carrier ↦
    d ⊙ₗ CocontinuousModuleFunctor.idObj k Q.carrier M.carrier
  let φ₀ : (F d).obj.functor ⟶ (F d').obj.functor :=
    { app := fun m ↦ φ.app m
      naturality := fun _ _ g ↦ φ.naturality g }
  let β : F d ⟶ F d' := CocontinuousModuleFunctor.homMk φ₀ fun c m ↦ by
    rw [CocontinuousModuleFunctor.μₗ_action_idObj, CocontinuousModuleFunctor.μₗ_action_idObj]
    exact inv_comp_of_comp _ _ (hφ c m)
  let _ : MonoidalCategory M.carrier := (inferInstance : MonoidalCategory C.mopInv.carrier)
  let J : M.carrierᴹᵒᵖ × M.carrier ⥤ Q.carrier := unfoldPairs C ⋙ γ.proj
  let _ : J.Monoidal := (inferInstance : (unfoldPairs C ⋙ γ.proj).Monoidal)
  let S : TwoSidedAction J := counitTwoSidedAction G α
  let R : (CentralAlgebra.id A).carrier ⥤ DrinfeldCenter M.carrier := C.mopInv.central.right
  have := M.toPresentableLinearCategory.isLocallyPresentable
  obtain ⟨g, hg, huniq⟩ := S.existsUnique_actionHomRight (k := k)
    (R := R) (counitTranslationIso G α hG)
    (fun g _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (counitTranslationIso_comparison G α hG) hR β
  exact ⟨g, hg, huniq⟩

/-- When the objects of the centre of the opposite with a compact carrier are direct summands of
images, the compact-preserving module endofunctors of the counit are direct summands of
translations. -/
theorem exists_retract_actionObj_counit [IsFinitelyPresentable.{v} (𝟙_ C.mopInv.carrier)]
    (hZ : ∀ Z : DrinfeldCenter C.mopInv.carrier, IsFinitelyPresentable.{v} Z.1 →
      ∃ d : (CentralAlgebra.id A).carrier, Nonempty (Retract Z (C.mopInv.central.right.obj d)))
    (F : CocontinuousModuleFunctor k Q.carrier (C.mopInvPairing.counit G α hG).carrier
      (C.mopInvPairing.counit G α hG).carrier)
    (hF : IsCompactPreserving F.obj.functor) :
    haveI := preservesColimits_counit G α hG
    ∃ d : (CentralAlgebra.id A).carrier,
      Nonempty (Retract F (d ⊙ₗ CocontinuousModuleFunctor.idObj k Q.carrier
      (C.mopInvPairing.counit G α hG).carrier)) := by
  have := preservesColimits_counit G α hG
  let M := C.mopInvPairing.counit G α hG
  let _ : MonoidalCategory M.carrier := (inferInstance : MonoidalCategory C.mopInv.carrier)
  let J : M.carrierᴹᵒᵖ × M.carrier ⥤ Q.carrier := unfoldPairs C ⋙ γ.proj
  let _ : J.Monoidal := (inferInstance : (unfoldPairs C ⋙ γ.proj).Monoidal)
  let S : TwoSidedAction J := counitTwoSidedAction G α
  let R : (CentralAlgebra.id A).carrier ⥤ DrinfeldCenter M.carrier := C.mopInv.central.right
  have := M.toPresentableLinearCategory.isLocallyPresentable
  have : IsFinitelyPresentable.{v} (𝟙_ M.carrier) :=
    (inferInstance : IsFinitelyPresentable.{v} (𝟙_ C.mopInv.carrier))
  exact S.exists_retract_actionObj (k := k) (R := R) (counitTranslationIso G α hG)
    (counitTranslationIso_comparison G α hG) γ
    (fun q ↦ ⟨((mopMopEquivalence C.carrier).inverse.obj q.1, q.2), ⟨Iso.refl _⟩⟩)
    hG (fun Z hc _ ↦ hZ Z hc) F hF

end Canon.CentralAlgebra
