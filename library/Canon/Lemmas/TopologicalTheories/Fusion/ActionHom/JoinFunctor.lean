/-
Joining successive 1-morphisms respects 2-morphisms, identities and composites.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.ComparisonFunctor
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.JoinSplit

/-!
# Joining successive 1-morphisms, functorially

The cells that join `g` and then `f` are natural in `f` and `g` and respect identities and
composites: as `f` and `g` vary they are the naturality cells of a transformation.

* `FarTopology.Fusion.legsComm_joinNat_map₂`, `FarTopology.Fusion.legsComm_joinNat_id`,
  `FarTopology.Fusion.legsComm_joinNat_comp`: the three laws.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {E : Type u₁} [Bicategory.{w₁, v₁} E] {D : Type u} [Bicategory.{w, v} D] (T : E ⥤ᵖ D)

/-- Two merged images change along 2-morphisms. -/
theorem core_mergeNatural {a b c : E} {p p' : a ⟶ b} {r r' : b ⟶ c} {u u' : a ⟶ c} (φ : p ⟶ p')
    (ψ : r ⟶ r') (ι : p ≫ r ⟶ u) (ι' : p' ≫ r' ⟶ u') (ν : u ⟶ u')
    (h : φ ▷ r ≫ p' ◁ ψ ≫ ι' = ι ≫ ν) :
    ((T.mapComp p r).inv ≫ T.map₂ ι) ≫ T.map₂ ν =
      (T.map₂ φ ▷ T.map r ≫ T.map p' ◁ T.map₂ ψ) ≫ (T.mapComp p' r').inv ≫ T.map₂ ι' := by
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp, ← h]
  simp [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right]

/-- A merged image followed by that of an identity. -/
theorem core_mergeId {a : E} {p u : a ⟶ a} (φ : p ⟶ 𝟙 a) (ι : p ≫ 𝟙 a ⟶ u) (ν : u ⟶ 𝟙 a)
    (h : ι ≫ ν = φ ▷ 𝟙 a ≫ (ρ_ (𝟙 a)).hom) :
    ((T.mapComp p (𝟙 a)).inv ≫ T.map₂ ι) ≫ T.map₂ ν ≫ (T.mapId a).hom =
      (T.map₂ φ ▷ T.map (𝟙 a) ≫ T.map (𝟙 a) ◁ (T.mapId a).hom) ≫ (ρ_ _).hom ≫
        (T.mapId a).hom := by
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, h, ← whisker_exchange_assoc]
  simp

/-- Four images, the middle two exchanged and each pair merged, as one image. -/
theorem core_mergeFour {a b b' c d e : E} {p₀ p' : a ⟶ c} {r₀ : c ⟶ e} {p₁ : a ⟶ b}
    {p₂ : b ⟶ c} {r₁ : c ⟶ d} {r₂ : d ⟶ e} {r₁' : b ⟶ b'} {p₂' : b' ⟶ d} {u₁ : a ⟶ b'}
    {u₂ : b' ⟶ e} {u₀ : a ⟶ e} (φ₁ : p₀ ⟶ p') (φ₂ : p' ⟶ p₁ ≫ p₂) (ψ : r₀ ⟶ r₁ ≫ r₂)
    (θ : p₂ ≫ r₁ ⟶ r₁' ≫ p₂') (ι₁ : p₁ ≫ r₁' ⟶ u₁) (ι₂ : p₂' ≫ r₂ ⟶ u₂)
    (κ : u₁ ≫ u₂ ⟶ u₀) :
    ((T.map₂ φ₁ ▷ T.map r₀ ≫ T.map p' ◁ (T.map₂ ψ ≫ (T.mapComp r₁ r₂).hom)) ≫
        (T.map₂ φ₂ ≫ (T.mapComp p₁ p₂).hom) ▷ (T.map r₁ ≫ T.map r₂) ≫
          (α_ _ _ _).hom ≫ T.map p₁ ◁ ((α_ _ _ _).inv ≫
            ((T.mapComp p₂ r₁).inv ≫ T.map₂ θ ≫ (T.mapComp r₁' p₂').hom) ▷ T.map r₂ ≫
              (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
          ((T.mapComp p₁ r₁').inv ≫ T.map₂ ι₁) ▷ (T.map p₂' ≫ T.map r₂) ≫
            T.map u₁ ◁ ((T.mapComp p₂' r₂).inv ≫ T.map₂ ι₂) ≫
              (T.mapComp u₁ u₂).inv ≫ T.map₂ κ =
      (T.mapComp p₀ r₀).inv ≫ T.map₂ ((φ₁ ≫ φ₂) ▷ r₀ ≫ (p₁ ≫ p₂) ◁ ψ ≫ (α_ _ _ _).hom ≫
        p₁ ◁ ((α_ _ _ _).inv ≫ θ ▷ r₂ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
          ι₁ ▷ (p₂' ≫ r₂) ≫ u₁ ◁ ι₂ ≫ κ) := by
  have hα {x₀ x₁ x₂ x₃ : E} (f : x₀ ⟶ x₁) (g : x₁ ⟶ x₂) (h : x₂ ⟶ x₃) :
      T.map₂ (α_ f g h).inv = (T.mapComp f (g ≫ h)).hom ≫ T.map f ◁ (T.mapComp g h).hom ≫
        (α_ _ _ _).inv ≫ (T.mapComp f g).inv ▷ T.map h ≫ (T.mapComp (f ≫ g) h).inv := by
    rw [← cancel_epi (T.map₂ (α_ f g h).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id]
    simp
  simp only [Category.assoc]
  rw [whisker_exchange_assoc]
  simp [hα, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator]

end Plain

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {x x' x'' y y' y'' : C} (m : M)

/-- **Joining respects 2-morphisms.** -/
theorem legsComm_joinNat_map₂ {f f' : x ⟶ x'} {g g' : y ⟶ y'} (s : f ⟶ f') (t : g ⟶ g') :
    LegsComm (joinNat A f g m) (joinNat A f' g' m)
      ((A.actBy x).map₂ (A.act.map₂ (f := g ×ₘ 𝟙 m) (g := g' ×ₘ 𝟙 m) (t ×ₘ 𝟙 (𝟙 m))) ▷
          A.actHom f (𝟙 (A.actObj y' m)) ≫
        A.actHom (𝟙 x) (A.actHom g' (𝟙 m)) ◁
          A.act.map₂ (f := f ×ₘ 𝟙 (A.actObj y' m)) (g := f' ×ₘ 𝟙 (A.actObj y' m))
            (s ×ₘ 𝟙 (𝟙 (A.actObj y' m))))
      (A.act.map₂ (f := MC.tensorHom f g ×ₘ 𝟙 m) (g := MC.tensorHom f' g' ×ₘ 𝟙 m)
        (MC.tensor.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (s ×ₘ t) ×ₘ 𝟙 (𝟙 m))) := by
  let η : ((f ×ₘ g) ×ₘ 𝟙 m : ((x, y), m) ⟶ ((x', y'), m)) ⟶ ((f' ×ₘ g') ×ₘ 𝟙 m) :=
    (s ×ₘ t) ×ₘ 𝟙 (𝟙 m)
  have hη : LegsComm (actInvNat A f g (𝟙 m)) (actInvNat A f' g' (𝟙 m))
      ((Twist.iterAct A).map₂ η) ((Twist.pairAct A).map₂ η) :=
    A.assoc.inv.naturality_naturality η
  have h := ((legsComm_joinNat A f g m).comp hη).comp
    (LegsComm.inv (splitNat A f' g' m) (Iso.refl _) (legsComm_joinNat A f' g' m))
  refine LegsComm.of_eq h ?_ ?_
  · refine (Iso.comp_inv_eq _).2 ?_
    refine core_mergeNatural A.act
      (p := (𝟙 x ×ₘ A.actHom g (𝟙 m) : (x, A.actObj y m) ⟶ (x, A.actObj y' m)))
      (p' := (𝟙 x ×ₘ A.actHom g' (𝟙 m) : (x, A.actObj y m) ⟶ (x, A.actObj y' m)))
      (r := (f ×ₘ 𝟙 (A.actObj y' m) : (x, A.actObj y' m) ⟶ (x', A.actObj y' m)))
      (r' := (f' ×ₘ 𝟙 (A.actObj y' m) : (x, A.actObj y' m) ⟶ (x', A.actObj y' m)))
      (u := (f ×ₘ A.actHom g (𝟙 m) : (x, A.actObj y m) ⟶ (x', A.actObj y' m)))
      (u' := (f' ×ₘ A.actHom g' (𝟙 m) : (x, A.actObj y m) ⟶ (x', A.actObj y' m)))
      (𝟙 (𝟙 x) ×ₘ A.act.map₂ (f := g ×ₘ 𝟙 m) (g := g' ×ₘ 𝟙 m) (t ×ₘ 𝟙 (𝟙 m)))
      (s ×ₘ 𝟙 (𝟙 (A.actObj y' m))) ((λ_ f).hom ×ₘ (ρ_ _).hom) ((λ_ f').hom ×ₘ (ρ_ _).hom)
      (s ×ₘ A.act.map₂ (f := g ×ₘ 𝟙 m) (g := g' ×ₘ 𝟙 m) (t ×ₘ 𝟙 (𝟙 m))) ?_
    refine Prod.ext ?_ ?_
    · simp
    · simp
  · exact (Category.comp_id _).trans (Category.id_comp _)

/-- **Joining respects identities.** -/
theorem legsComm_joinNat_id (x y : C) :
    LegsComm (joinNat A (𝟙 x) (𝟙 y) m) (idNat (actInvApp A x y m)).symm
      (((A.actBy x).map₂ (A.actIdIso y m).hom ▷ A.actHom (𝟙 x) (𝟙 (A.actObj y m)) ≫
          A.actHom (𝟙 x) (𝟙 (A.actObj y m)) ◁ (A.actIdIso x (A.actObj y m)).hom) ≫
        (ρ_ _).hom ≫ (A.actIdIso x (A.actObj y m)).hom)
      ((A.actHomIso (MC.tensorIdIso x y) (Iso.refl (𝟙 m))).hom ≫
        (A.actIdIso (MC.tensorObj x y) m).hom) := by
  have h₀ : LegsComm (actInvNat A (𝟙 x) (𝟙 y) (𝟙 m)) (idNat (actInvApp A x y m)).symm
      ((Twist.iterAct A).mapId ((x, y), m)).hom ((Twist.pairAct A).mapId ((x, y), m)).hom := by
    simp only [LegsComm, idNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
    exact (A.assoc.inv.naturality_id ((x, y), m)).symm
  refine LegsComm.of_eq ((legsComm_joinNat A (𝟙 x) (𝟙 y) m).comp h₀) ?_ ?_
  · have e₁ : ((Twist.iterAct A).mapId ((x, y), m)).hom =
        (A.actHomIso (Iso.refl (𝟙 x)) (A.actIdIso y m)).hom ≫
          (A.actIdIso x (A.actObj y m)).hom := by
      change (((Pseudofunctor.id C).prod A.act).comp A.act).map₂ (𝟙 _) ≫ _ = _
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    rw [e₁]
    refine core_mergeId A.act
      (p := (𝟙 x ×ₘ A.actHom (𝟙 y) (𝟙 m) : (x, A.actObj y m) ⟶ (x, A.actObj y m)))
      (u := (𝟙 x ×ₘ A.actHom (𝟙 y) (𝟙 m) : (x, A.actObj y m) ⟶ (x, A.actObj y m)))
      (𝟙 (𝟙 x) ×ₘ (A.actIdIso y m).hom) ((λ_ (𝟙 x)).hom ×ₘ (ρ_ _).hom)
      (𝟙 (𝟙 x) ×ₘ (A.actIdIso y m).hom) ?_
    refine Prod.ext ?_ ?_
    · simp [Bicategory.unitors_equal]
    · simp
  · exact (Category.id_comp _).trans rfl

/-- **Joining respects composites.** -/
theorem legsComm_joinNat_comp (f : x ⟶ x') (f' : x' ⟶ x'') (g : y ⟶ y') (g' : y' ⟶ y'') :
    LegsComm (joinNat A (f ≫ f') (g ≫ g') m) (sqVPaste (joinNat A f g m) (joinNat A f' g' m))
      (((A.actBy x).map₂ (Twist.actTransComp A g g' m).hom ▷ _ ≫
          A.actHom (𝟙 x) (A.actHom g (𝟙 m) ≫ A.actHom g' (𝟙 m)) ◁
            (Twist.actTransComp A f f' (A.actObj y'' m)).hom) ≫
        ((A.actBy x).mapComp (A.actHom g (𝟙 m)) (A.actHom g' (𝟙 m))).hom ▷ _ ≫
          (α_ _ _ _).hom ≫ A.actHom (𝟙 x) (A.actHom g (𝟙 m)) ◁ ((α_ _ _ _).inv ≫
            ((actTrans A f).naturality (A.actHom g' (𝟙 m))).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv)
      ((A.act.map₂ (f := MC.tensorHom (f ≫ f') (g ≫ g') ×ₘ 𝟙 m)
          (g := (MC.tensorHom f g ≫ MC.tensorHom f' g') ×ₘ 𝟙 m)
          ((MC.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom ×ₘ 𝟙 (𝟙 m))) ≫
        (Twist.actTransComp A (MC.tensorHom f g) (MC.tensorHom f' g') m).hom) := by
  let p : ((x, y), m) ⟶ ((x', y'), m) := (f ×ₘ g) ×ₘ 𝟙 m
  let q : ((x', y'), m) ⟶ ((x'', y''), m) := (f' ×ₘ g') ×ₘ 𝟙 m
  let r : ((x, y), m) ⟶ ((x'', y''), m) := ((f ≫ f') ×ₘ (g ≫ g')) ×ₘ 𝟙 m
  let i : p ≫ q ≅ r := Iso.prod (Iso.refl _) (λ_ (𝟙 m))
  let EL := whiskerRightIso (splitNat A f g m) _ ≪≫ whiskerLeftIso _ (splitNat A f' g' m) ≪≫
    ((Twist.iterAct A).mapComp p q).symm ≪≫ (Twist.iterAct A).map₂Iso i
  let ER := ((Twist.pairAct A).mapComp p q).symm ≪≫ (Twist.pairAct A).map₂Iso i
  have h₁ : LegsComm (sqVPaste (joinNat A f g m) (joinNat A f' g' m))
      (actInvNat A (f ≫ f') (g ≫ g') (𝟙 m)) EL.hom ER.hom := by
    refine LegsComm.of_eq (((legsComm_joinNat A f g m).sqVPaste
      (legsComm_joinNat A f' g' m)).comp
      (LegsComm.comp (A.assoc.inv.naturality_sqVPaste p q)
        (A.assoc.inv.naturality_naturality i.hom))) ?_ ?_
    · exact Category.assoc _ _ _
    · refine (congrArg (· ≫ _) ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
        ((Category.id_comp _).trans (Bicategory.whiskerLeft_id _ _)))).trans (Category.id_comp _)
  refine LegsComm.of_eq
    ((legsComm_joinNat A (f ≫ f') (g ≫ g') m).comp (LegsComm.inv EL ER h₁)) ?_ ?_
  · refine (Iso.comp_inv_eq _).2 ?_
    have hM : ((A.actBy x).mapComp (A.actHom g (𝟙 m)) (A.actHom g' (𝟙 m))).hom =
        A.act.map₂ (f := 𝟙 x ×ₘ (A.actHom g (𝟙 m) ≫ A.actHom g' (𝟙 m)))
          (g := (𝟙 x ≫ 𝟙 x) ×ₘ (A.actHom g (𝟙 m) ≫ A.actHom g' (𝟙 m)))
          ((λ_ (𝟙 x)).inv ×ₘ 𝟙 _) ≫
          (A.act.mapComp (𝟙 x ×ₘ A.actHom g (𝟙 m)) (𝟙 x ×ₘ A.actHom g' (𝟙 m))).hom :=
      congrArg Iso.inv (A.actBy_mapComp x (A.actHom g (𝟙 m)) (A.actHom g' (𝟙 m)))
    have hθ : ((actTrans A f).naturality (A.actHom g' (𝟙 m))).hom =
        (A.act.mapComp (𝟙 x ×ₘ A.actHom g' (𝟙 m)) (f ×ₘ 𝟙 (A.actObj y'' m))).inv ≫
          A.act.map₂ ((idNat f).symm.hom ×ₘ (idNat (A.actHom g' (𝟙 m))).hom) ≫
            (A.act.mapComp (f ×ₘ 𝟙 (A.actObj y' m)) (𝟙 x' ×ₘ A.actHom g' (𝟙 m))).hom :=
      congrArg Iso.hom ((actTrans_naturality A f _).trans (actNat_eq_mapSquare A _ _))
    have hi : ((Twist.iterAct A).mapComp p q).inv ≫ (Twist.iterAct A).map₂ i.hom =
        (A.act.mapComp (f ×ₘ A.actHom g (𝟙 m)) (f' ×ₘ A.actHom g' (𝟙 m))).inv ≫
          A.act.map₂ (f := (f ≫ f') ×ₘ (A.actHom g (𝟙 m) ≫ A.actHom g' (𝟙 m)))
            (g := (f ≫ f') ×ₘ A.actHom (g ≫ g') (𝟙 m))
            (𝟙 _ ×ₘ ((A.act.mapComp (g ×ₘ 𝟙 m) (g' ×ₘ 𝟙 m)).inv ≫
              A.act.map₂ (f := (g ≫ g') ×ₘ (𝟙 m ≫ 𝟙 m)) (g := (g ≫ g') ×ₘ 𝟙 m)
                (𝟙 _ ×ₘ (λ_ (𝟙 m)).hom))) := by
      have e : ((Twist.iterAct A).mapComp p q).inv =
          (A.actComp f f' (A.actHom g (𝟙 m)) (A.actHom g' (𝟙 m))).hom ≫
            (A.actHomIso (Iso.refl (f ≫ f')) (A.actComp g g' (𝟙 m) (𝟙 m))).hom := by
        change (_ ≫ _) ≫ (((Pseudofunctor.id C).prod A.act).comp A.act).map₂
          (𝟙 (((Bicategory.Prod.reassoc C C M).map (p ≫ q)))) = _
        rw [PrelaxFunctor.map₂_id]
        exact Category.comp_id _
      refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans ?_)
      simp only [ActionData.actComp, ActionData.actHomIso, Iso.symm_hom,
        PrelaxFunctor.map₂Iso_hom]
      refine congrArg (CategoryStruct.comp _) ((A.act.map₂_comp _ _).symm.trans
        (congrArg A.act.map₂ (Prod.ext (Category.id_comp _) rfl)))
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hi.symm)))
    rw [hM, hθ]
    refine Eq.trans ?_ (core_mergeFour A.act
      (p₀ := (𝟙 x ×ₘ A.actHom (g ≫ g') (𝟙 m) : (x, A.actObj y m) ⟶ (x, A.actObj y'' m)))
      (p' := (𝟙 x ×ₘ (A.actHom g (𝟙 m) ≫ A.actHom g' (𝟙 m)) :
        (x, A.actObj y m) ⟶ (x, A.actObj y'' m)))
      (r₀ := ((f ≫ f') ×ₘ 𝟙 (A.actObj y'' m) : (x, A.actObj y'' m) ⟶ (x'', A.actObj y'' m)))
      (p₁ := (𝟙 x ×ₘ A.actHom g (𝟙 m) : (x, A.actObj y m) ⟶ (x, A.actObj y' m)))
      (p₂ := (𝟙 x ×ₘ A.actHom g' (𝟙 m) : (x, A.actObj y' m) ⟶ (x, A.actObj y'' m)))
      (r₁ := (f ×ₘ 𝟙 (A.actObj y'' m) : (x, A.actObj y'' m) ⟶ (x', A.actObj y'' m)))
      (r₂ := (f' ×ₘ 𝟙 (A.actObj y'' m) : (x', A.actObj y'' m) ⟶ (x'', A.actObj y'' m)))
      (r₁' := (f ×ₘ 𝟙 (A.actObj y' m) : (x, A.actObj y' m) ⟶ (x', A.actObj y' m)))
      (p₂' := (𝟙 x' ×ₘ A.actHom g' (𝟙 m) : (x', A.actObj y' m) ⟶ (x', A.actObj y'' m)))
      (u₁ := (f ×ₘ A.actHom g (𝟙 m) : (x, A.actObj y m) ⟶ (x', A.actObj y' m)))
      (u₂ := (f' ×ₘ A.actHom g' (𝟙 m) : (x', A.actObj y' m) ⟶ (x'', A.actObj y'' m)))
      (u₀ := ((f ≫ f') ×ₘ A.actHom (g ≫ g') (𝟙 m) : (x, A.actObj y m) ⟶ (x'', A.actObj y'' m)))
      (𝟙 (𝟙 x) ×ₘ (Twist.actTransComp A g g' m).hom) ((λ_ (𝟙 x)).inv ×ₘ 𝟙 _)
      (𝟙 (f ≫ f') ×ₘ (λ_ (𝟙 (A.actObj y'' m))).inv)
      ((idNat f).symm.hom ×ₘ (idNat (A.actHom g' (𝟙 m))).hom)
      ((λ_ f).hom ×ₘ (ρ_ _).hom) ((λ_ f').hom ×ₘ (ρ_ _).hom)
      (𝟙 _ ×ₘ ((A.act.mapComp (g ×ₘ 𝟙 m) (g' ×ₘ 𝟙 m)).inv ≫
        A.act.map₂ (f := (g ≫ g') ×ₘ (𝟙 m ≫ 𝟙 m)) (g := (g ≫ g') ×ₘ 𝟙 m)
          (𝟙 _ ×ₘ (λ_ (𝟙 m)).hom)))).symm
    refine congrArg (fun z => _ ≫ A.act.map₂ z) (Prod.ext ?_ ?_)
    · simp [idNat, Bicategory.unitors_equal]
      bicategory
    · simp [idNat, Twist.actTransComp, ActionData.actComp, ActionData.actHomIso,
        Bicategory.unitors_equal, ← PrelaxFunctor.map₂_comp]
      exact ((congrArg (_ ≫ ·) (A.act.map₂_id _)).trans (Category.comp_id _)).symm
  · refine (Category.id_comp _).trans ?_
    simp only [ER, Iso.trans_inv, Iso.symm_inv, Twist.actTransComp, ActionData.actComp,
      ActionData.actHomIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv]
    change A.act.map₂ _ ≫ A.act.map₂ _ ≫ (A.act.mapComp _ _).hom = _
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((A.act.map₂_comp _ _).symm.trans
      (congrArg A.act.map₂ ?_)))).trans ((congrArg (· ≫ _) (A.act.map₂_comp _ _)).trans
        (Category.assoc _ _ _))
    refine Prod.ext ?_ ?_
    · exact (congrArg (· ≫ _) (MC.tensor.map₂_id _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

end FarTopology.Fusion

end
