/-
Two successive commutations as the commutation of successive 1-morphisms.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Comparison
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.JoinNatural
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AssocComposites

/-!
# Commuting past two 1-morphisms one after the other

Let `f` act after `g`. Commuting past `f` and past `g` separately, then exchanging them, is
commuting past both at once, between the cells that split them.

* `FarTopology.Fusion.Twist.crossTwist`: the composite of the separate commutations.
* `FarTopology.Fusion.Twist.crossTwist_eq`: it is the square at both.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.Twist

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {o o' o'' p p' p'' : D}

/-- Two squares one above the other with changed legs, against a square with changed legs. -/
theorem core_crossSquares {x : o ⟶ p} {y : o' ⟶ p'} {z : o'' ⟶ p''} {G : o ⟶ o'}
    {F F' : o' ⟶ o''} {R₁ G' : p ⟶ p'} {R₂ : p' ⟶ p''} {U : p ⟶ p''} {L : o ⟶ o''} {R : p ⟶ p''}
    (σ : G ≫ y ≅ x ≫ R₁) (τ : F ≫ z ≅ y ≫ R₂) (ρ : L ≫ z ≅ x ≫ R) (e : F' ⟶ F) (d : R₁ ⟶ G')
    (ν : G' ≫ R₂ ⟶ U) {s : G ≫ F ⟶ L} {t : R₁ ≫ R₂ ⟶ R} (h : LegsComm (sqVPaste σ τ) ρ s t)
    {s' : G ≫ F' ⟶ L} {t' : R ⟶ U} (hs : G ◁ e ≫ s = s') (ht : d ▷ R₂ ≫ ν = t ≫ t') :
    (α_ G F' z).hom ≫ G ◁ (e ▷ z ≫ τ.hom) ≫ (α_ G y R₂).inv ≫ (σ.hom ≫ x ◁ d) ▷ R₂ ≫
        (α_ x G' R₂).hom ≫ x ◁ ν =
      s' ▷ z ≫ ρ.hom ≫ x ◁ t' := by
  subst hs
  unfold LegsComm at h
  simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
  calc _ = (G ◁ e) ▷ z ≫ ((α_ G F z).hom ≫ G ◁ τ.hom ≫ (α_ G y R₂).inv ≫ σ.hom ▷ R₂ ≫
        (α_ x R₁ R₂).hom) ≫ x ◁ (d ▷ R₂ ≫ ν) := by bicategory
    _ = _ := by
      rw [ht, Bicategory.whiskerLeft_comp, comp_whiskerRight]
      simp only [Category.assoc]
      rw [reassoc_of% h]

variable {E : Type u₁} [Bicategory.{w₁, v₁} E] (P : E ⥤ᵖ D)

/-- An image of a 2-morphism in front of an inverse constraint, on the left factor. -/
theorem core_mapComp_inv_left {a b c : E} {f f' : a ⟶ b} (σ : f ⟶ f') (g : b ⟶ c) :
    P.map₂ σ ▷ P.map g ≫ (P.mapComp f' g).inv = (P.mapComp f g).inv ≫ P.map₂ (σ ▷ g) := by
  simp [P.map₂_whisker_right]

/-- An image of a 2-morphism in front of an inverse constraint, on the right factor. -/
theorem core_mapComp_inv_right {a b c : E} (f : a ⟶ b) {g g' : b ⟶ c} (σ : g ⟶ g') :
    P.map f ◁ P.map₂ σ ≫ (P.mapComp f g').inv = (P.mapComp f g).inv ≫ P.map₂ (f ◁ σ) := by
  simp [P.map₂_whisker_left]

/-- A constraint at an identity on the right, moved across. -/
theorem core_mapComp_inv_unit_right {a b : E} (f : a ⟶ b) :
    (P.mapComp f (𝟙 b)).inv ≫ P.map₂ (ρ_ f).hom = P.map f ◁ (P.mapId b).hom ≫ (ρ_ _).hom := by
  simp

/-- A constraint at an identity on the left, moved across. -/
theorem core_mapComp_inv_unit_left {a b : E} (f : a ⟶ b) :
    (P.mapComp (𝟙 a) f).inv ≫ P.map₂ (λ_ f).hom = (P.mapId a).hom ▷ P.map f ≫ (λ_ _).hom := by
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  (β : Braiding MC.toTensorAssociator) {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y') (m : M)

/-- The two identity factors of the successive 1-morphisms merge. -/
abbrev splitUnits :
    (((𝟙 x ×ₘ g) ×ₘ 𝟙 m : ((x, y), m) ⟶ ((x, y'), m)) ≫
        ((f ×ₘ 𝟙 y') ×ₘ 𝟙 m : ((x, y'), m) ⟶ ((x', y'), m))) ⟶
      ((f ×ₘ g) ×ₘ 𝟙 m : ((x, y), m) ⟶ ((x', y'), m)) :=
  ((λ_ f).hom ×ₘ (ρ_ g).hom) ×ₘ (ρ_ (𝟙 m)).hom

/-- Commuting past `f` and past `g` separately and exchanging them. -/
def crossTwist :
    (A.actHom (𝟙 x) (A.actHom g (𝟙 m)) ≫ A.actHom f (𝟙 (A.actObj y' m))) ≫
        twistApp A β x' y' m ⟶
      twistApp A β x y m ≫
        A.actHom (𝟙 y) (A.actHom f (𝟙 m)) ≫ A.actHom g (𝟙 (A.actObj x' m)) :=
  (α_ _ _ _).hom ≫
    A.actHom (𝟙 x) (A.actHom g (𝟙 m)) ◁
      ((A.actHomIso (Iso.refl f) (A.actIdIso y' m)).inv ▷ twistApp A β x' y' m ≫
        (twistNat A β f (𝟙 y') (𝟙 m)).hom) ≫
    (α_ _ _ _).inv ≫ (comparisonCell A β g x m).inv ▷ A.actHom (𝟙 y') (A.actHom f (𝟙 m)) ≫
    (α_ _ _ _).hom ≫
    twistApp A β x y m ◁ ((actTrans A g).naturality (A.actHom f (𝟙 m))).inv

/-- The constraint on the left merges as splitting. -/
theorem crossTwist_left :
    A.actHom (𝟙 x) (A.actHom g (𝟙 m)) ◁ (A.actHomIso (Iso.refl f) (A.actIdIso y' m)).inv ≫
        (A.actComp (𝟙 x) f (A.actHom g (𝟙 m)) (A.actHom (𝟙 y') (𝟙 m))).hom ≫
        (A.actHomIso (Iso.refl (𝟙 x ≫ f)) (A.actComp g (𝟙 y') (𝟙 m) (𝟙 m))).hom ≫
        (A.actHomIso (λ_ f) (A.actHomIso (ρ_ g) (ρ_ (𝟙 m)))).hom =
      (splitNat A f g m).hom := by
  have hin : (A.actComp g (𝟙 y') (𝟙 m) (𝟙 m)).hom ≫ (A.actHomIso (ρ_ g) (ρ_ (𝟙 m))).hom =
      A.actHom g (𝟙 m) ◁ (A.actIdIso y' m).hom ≫ (ρ_ _).hom :=
    core_mapComp_inv_unit_right A.act (g ×ₘ 𝟙 m : (y, m) ⟶ (y', m))
  have hout := core_mapComp_inv_right A.act
    (𝟙 x ×ₘ A.actHom g (𝟙 m) : (x, A.actObj y m) ⟶ (x, A.actObj y' m))
    (g := (f ×ₘ 𝟙 (A.actObj y' m) : (x, A.actObj y' m) ⟶ (x', A.actObj y' m)))
    (g' := f ×ₘ A.actHom (𝟙 y') (𝟙 m))
    (σ := (Iso.prod (Iso.refl f) (A.actIdIso y' m)).inv)
  simp only [splitNat, ActionData.actComp, ActionData.actHomIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv] at hin hout ⊢
  rw [reassoc_of% hout]
  refine congrArg (_ ≫ ·) ?_
  rw [← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
  refine congrArg A.act.map₂ (Prod.ext ?_ ?_)
  · change 𝟙 x ◁ 𝟙 f ≫ 𝟙 (𝟙 x ≫ f) ≫ (λ_ f).hom = (λ_ f).hom
    simp
  · change A.actHom g (𝟙 m) ◁ (A.actIdIso y' m).inv ≫ _ ≫ _ = (ρ_ _).hom
    erw [hin]
    rw [whiskerLeft_inv_hom_assoc]

/-- The constraint on the right, exchanged, merges as splitting. -/
theorem crossTwist_right :
    (A.actHomIso (Iso.refl g) (A.actIdIso x m)).hom ▷ A.actHom (𝟙 y') (A.actHom f (𝟙 m)) ≫
        ((actTrans A g).naturality (A.actHom f (𝟙 m))).inv ≫ (splitNat A g f m).hom =
      (A.actComp g (𝟙 y') (A.actHom (𝟙 x) (𝟙 m)) (A.actHom f (𝟙 m))).hom ≫
        (A.actHomIso (Iso.refl (g ≫ 𝟙 y')) (A.actComp (𝟙 x) f (𝟙 m) (𝟙 m))).hom ≫
        (A.actHomIso (ρ_ g) (A.actHomIso (λ_ f) (ρ_ (𝟙 m)))).hom := by
  have hin : (A.actComp (𝟙 x) f (𝟙 m) (𝟙 m)).hom ≫ (A.actHomIso (λ_ f) (ρ_ (𝟙 m))).hom =
      (A.actIdIso x m).hom ▷ A.actHom f (𝟙 m) ≫ (λ_ _).hom := by
    rw [show ρ_ (𝟙 m) = λ_ (𝟙 m) from Iso.ext unitors_equal.symm]
    exact core_mapComp_inv_unit_left A.act (f ×ₘ 𝟙 m : (x, m) ⟶ (x', m))
  have hout := core_mapComp_inv_left A.act
    (f := (g ×ₘ A.actHom (𝟙 x) (𝟙 m) : (y, A.actObj x m) ⟶ (y', A.actObj x m)))
    (f' := g ×ₘ 𝟙 (A.actObj x m))
    (σ := (Iso.prod (Iso.refl g) (A.actIdIso x m)).hom)
    (𝟙 y' ×ₘ A.actHom f (𝟙 m) : (y', A.actObj x m) ⟶ (y', A.actObj x' m))
  rw [actTrans_naturality]
  simp only [splitNat, ActionData.actNat, ActionData.actComp, ActionData.actHomIso, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Category.assoc] at hin hout ⊢
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hout]
  refine congrArg (_ ≫ ·) ?_
  simp only [← PrelaxFunctor.map₂_comp]
  refine congrArg A.act.map₂ (Prod.ext ?_ ?_)
  · change 𝟙 g ▷ 𝟙 y' ≫ (idNat g).symm.inv ≫ (λ_ g).hom = 𝟙 (g ≫ 𝟙 y') ≫ (ρ_ g).hom
    simp [idNat]
  · change (A.actIdIso x m).hom ▷ A.actHom f (𝟙 m) ≫ (idNat (A.actHom f (𝟙 m))).inv ≫
      (ρ_ _).hom = _ ≫ _
    erw [hin]
    simp [idNat]

/-- **Commuting past both separately is commuting past both at once.** -/
theorem crossTwist_eq :
    crossTwist A β f g m = (splitNat A f g m).hom ▷ twistApp A β x' y' m ≫
      (twistNat A β f g (𝟙 m)).hom ≫ twistApp A β x y m ◁ (splitNat A g f m).inv := by
  let u : ((x, y), m) ⟶ ((x, y'), m) := (𝟙 x ×ₘ g) ×ₘ 𝟙 m
  let v : ((x, y'), m) ⟶ ((x', y'), m) := (f ×ₘ 𝟙 y') ×ₘ 𝟙 m
  have e₁ : ((iterAct A).mapComp u v).inv =
      (A.actComp (𝟙 x) f (A.actHom g (𝟙 m)) (A.actHom (𝟙 y') (𝟙 m))).hom ≫
        (A.actHomIso (Iso.refl (𝟙 x ≫ f)) (A.actComp g (𝟙 y') (𝟙 m) (𝟙 m))).hom := by
    change (_ ≫ _) ≫ (((Pseudofunctor.id C).prod A.act).comp A.act).map₂
      (𝟙 (((Bicategory.Prod.reassoc C C M).map (u ≫ v)))) = _
    rw [PrelaxFunctor.map₂_id]
    exact Category.comp_id _
  have e₂ : ((swapFst.comp (iterAct A)).mapComp u v).inv =
      (A.actComp g (𝟙 y') (A.actHom (𝟙 x) (𝟙 m)) (A.actHom f (𝟙 m))).hom ≫
        (A.actHomIso (Iso.refl (g ≫ 𝟙 y')) (A.actComp (𝟙 x) f (𝟙 m) (𝟙 m))).hom := by
    change ((_ ≫ _) ≫ (((Pseudofunctor.id C).prod A.act).comp A.act).map₂
      (𝟙 (((Bicategory.Prod.reassoc C C M).map (swapFst.map (u ≫ v)))))) ≫
      (iterAct A).map₂ (𝟙 (swapFst.map (u ≫ v))) = _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact (Category.comp_id _).trans (Category.comp_id _)
  have h₀ := (trans A β).naturality_sqVPaste u v
  rw [e₁, e₂] at h₀
  have h := LegsComm.comp h₀ ((trans A β).naturality_naturality (splitUnits f g m))
  refine core_crossSquares (twistNat A β (𝟙 x) g (𝟙 m)) (twistNat A β f (𝟙 y') (𝟙 m))
    (twistNat A β f g (𝟙 m)) (A.actHomIso (Iso.refl f) (A.actIdIso y' m)).inv
    (A.actHomIso (Iso.refl g) (A.actIdIso x m)).hom
    ((actTrans A g).naturality (A.actHom f (𝟙 m))).inv h ?_ ?_
  · exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (crossTwist_left A f g m)
  · refine Eq.trans ?_ ((congrArg (· ≫ (splitNat A g f m).inv) (crossTwist_right A f g m)).trans
      (congrArg (· ≫ (splitNat A g f m).inv) (Category.assoc _ _ _).symm))
    exact ((Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
      ((whisker_eq _ (Iso.hom_inv_id _)).trans (Category.comp_id _))))).symm

end FarTopology.Fusion.Twist

end
