/-
Naturality of joining three along successive 1-morphisms.
-/
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Comparison
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.JoinNatural
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.JoinNatural

/-!
# Joining three along successive 1-morphisms

In the opposite tensor product of endofunctors a tensor of three 1-morphisms acts by one after
the other. Along such legs joining three is natural.

* `FarTopology.Fusion.splitAt`: one after the other is both at once.
* `FarTopology.Fusion.joinCell_squareComm_split`: the law.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {D : Type u₁} [Bicategory.{w₁, v₁} D]
  {a b : B}

/-- Two identity squares pasted along ends, against one. -/
theorem legsComm_idNat_leftUnitor (f : a ⟶ b) :
    LegsComm (sqVPaste (idNat (𝟙 a)) (idNat f)) (idNat f) (λ_ f).hom (λ_ f).hom := by
  simp only [LegsComm, sqVPaste, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- A square pasted with the square of an identity, against the square. -/
theorem legsComm_idNat_rightUnitor {a' b' : B} {v : a ⟶ b} {v' : a' ⟶ b'} {j : a ⟶ a'}
    {j' : b ⟶ b'} (τ : v ≫ j' ≅ j ≫ v') :
    LegsComm (sqVPaste τ (idNat j').symm) τ (ρ_ v).hom (ρ_ v').hom := by
  simp only [LegsComm, sqVPaste, idNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- Changing the right leg of a square along an isomorphism. -/
theorem legsComm_changeRight {a' b' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {u : a ⟶ a'} {v v₂ : b ⟶ b'}
    (m : u ≫ x' ≅ x ≫ v) (e : v ≅ v₂) :
    LegsComm (m ≪≫ whiskerLeftIso x e) m (𝟙 u) e.inv := by
  simp [LegsComm]

/-- Changing the left leg of a square along an isomorphism. -/
theorem legsComm_changeLeft {a' b' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {u₀ u u₂ : a ⟶ a'}
    {v v₂ : b ⟶ b'} {m : u ≫ x' ≅ x ≫ v} {m₂ : u₂ ≫ x' ≅ x ≫ v₂} (e : u₀ ≅ u) {s : u ⟶ u₂}
    (t : v ⟶ v₂) (h : LegsComm m m₂ s t) :
    LegsComm (whiskerRightIso e x' ≪≫ m) m₂ (e.hom ≫ s) t := by
  unfold LegsComm at h ⊢
  simp [h]

/-- The comparisons of three composable images, bracketed in the two ways. -/
theorem mapComp_inv_bracket (T : B ⥤ᵖ D) {c d : B} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) :
    T.map p ◁ (T.mapComp q r).inv ≫ (T.mapComp p (q ≫ r)).inv =
      (α_ _ _ _).inv ≫ (T.mapComp p q).inv ▷ T.map r ≫ (T.mapComp (p ≫ q) r).inv ≫
        T.map₂ (α_ p q r).hom := by
  simp [T.map₂_associator]

end Plain

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {a b c a' b' c' : C} {n n' : M}

/-- One after the other is both at once. -/
def splitAt (f : a ⟶ a') (w : n ⟶ n') :
    A.actHom (𝟙 a) w ≫ A.actHom f (𝟙 n') ≅ A.actHom f w :=
  A.actComp (𝟙 a) f w (𝟙 n') ≪≫ A.actHomIso (λ_ f) (ρ_ w)

/-- Three after one another are all at once. -/
def nestSplit (f : a ⟶ a') (g : b ⟶ b') (w : n ⟶ n') :
    A.actHom (𝟙 a) (A.actHom (𝟙 b) w) ≫
        (A.actHom (𝟙 a) (A.actHom g (𝟙 n')) ≫ A.actHom f (𝟙 (A.actObj b' n'))) ≅
      A.actHom f (A.actHom g w) :=
  whiskerLeftIso _ (splitAt A f (A.actHom g (𝟙 n'))) ≪≫ A.actComp (𝟙 a) f _ _ ≪≫
    A.actHomIso (λ_ f) (splitAt A g w)

/-- The other bracketing of the three. -/
theorem nestSplit_eq (f : a ⟶ a') (g : b ⟶ b') (w : n ⟶ n') :
    (α_ _ _ _).symm ≪≫
        whiskerRightIso (A.mergeRight a (A.actHom (𝟙 b) w) (A.actHom g (𝟙 n'))) _ ≪≫
        splitAt A f _ ≪≫ A.actHomIso (Iso.refl f) (splitAt A g w) =
      nestSplit A f g w := by
  let p : (a, A.actObj b n) ⟶ (a, A.actObj b n') := 𝟙 a ×ₘ A.actHom (𝟙 b) w
  let q : (a, A.actObj b n') ⟶ (a, A.actObj b' n') := 𝟙 a ×ₘ A.actHom g (𝟙 n')
  let r : (a, A.actObj b' n') ⟶ (a', A.actObj b' n') := f ×ₘ 𝟙 (A.actObj b' n')
  let φ : p ≫ q ⟶ 𝟙 a ×ₘ (p.2 ≫ q.2) := (λ_ (𝟙 a)).hom ×ₘ 𝟙 _
  let ψ : q ≫ r ⟶ f ×ₘ A.actHom g (𝟙 n') := (λ_ f).hom ×ₘ (ρ_ _).hom
  have h := mapComp_inv_bracket A.act p q r
  have hl := mapComp_inv_natural A.act (f := p) (f' := p) (𝟙 p) ψ
  have hr := mapComp_inv_natural A.act (g := r) (g' := r) φ (𝟙 r)
  simp only [PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp,
    Bicategory.whiskerLeft_id, Category.comp_id] at hl hr
  ext
  simp only [nestSplit, splitAt, ActionData.mergeRight, ActionData.actComp, ActionData.actHomIso,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Category.assoc]
  erw [reassoc_of% hr, reassoc_of% hl, reassoc_of% h]
  simp only [← PrelaxFunctor.map₂_comp]
  refine congrArg (fun z => _ ≫ _ ≫ _ ≫ z) (congrArg A.act.map₂ (Prod.ext ?_ ?_))
  · simp [φ, ψ, p, q, r]
    bicategory
  · simp [φ, ψ, p, q, r]

/-- Merging, tensoring and splitting on the joined side. -/
theorem splitAt_tensorHom (f : a ⟶ a') (g : b ⟶ b') (w : n ⟶ n') :
    (A.actHomIso (MC.tensorIdIso a b) (Iso.refl w)).inv ▷
        A.actHom (MC.tensorHom f g) (𝟙 n') ≫
      (A.actComp (MC.tensorHom (𝟙 a) (𝟙 b)) (MC.tensorHom f g) w (𝟙 n')).hom ≫
        A.act.map₂ (((MC.tensor.mapComp (𝟙 a ×ₘ 𝟙 b) (f ×ₘ g)).inv ≫
            MC.tensor.map₂ (f := (𝟙 a ≫ f) ×ₘ (𝟙 b ≫ g)) (g := f ×ₘ g)
              ((λ_ f).hom ×ₘ (λ_ g).hom)) ×ₘ (ρ_ w).hom) =
      (splitAt A (MC.tensorHom f g) w).hom := by
  let i : (𝟙 (MC.tensorObj a b) ×ₘ w : (MC.tensorObj a b, n) ⟶ (MC.tensorObj a b, n')) ⟶
      (MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ w) := (MC.tensorIdIso a b).inv ×ₘ 𝟙 w
  have hn := mapComp_inv_natural A.act
    (g := (MC.tensorHom f g ×ₘ 𝟙 n' : (MC.tensorObj a b, n') ⟶ (MC.tensorObj a' b', n')))
    (g' := (MC.tensorHom f g ×ₘ 𝟙 n' : (MC.tensorObj a b, n') ⟶ (MC.tensorObj a' b', n')))
    i (𝟙 _)
  simp only [PrelaxFunctor.map₂_id, Bicategory.whiskerLeft_id, Category.comp_id] at hn
  simp only [splitAt, ActionData.actComp, ActionData.actHomIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_inv]
  erw [reassoc_of% hn]
  simp only [← PrelaxFunctor.map₂_comp]
  congr 2
  refine Prod.ext ?_ ?_
  · simp [i, TensorAssociator.tensorIdIso]
    refine Eq.trans (congrArg (fun z => _ ≫ _ ≫ z) (MC.tensor.map₂_left_unitor (f ×ₘ g))) ?_
    erw [Iso.inv_hom_id_assoc]
    exact inv_hom_whiskerRight_assoc _ _ _
  · simp [i]

/-- The action next to an identity square respects 2-cells between legs. -/
theorem legsComm_actNat {f : a ⟶ a'} {o o' : M} {v v₂ : n ⟶ n'} {v' v₂' : o ⟶ o'} {j : n ⟶ o}
    {j' : n' ⟶ o'} {σ : v ≫ j' ≅ j ≫ v'} {σ₂ : v₂ ≫ j' ≅ j ≫ v₂'} {s : v ⟶ v₂} {t : v' ⟶ v₂'}
    (h : LegsComm σ σ₂ s t) {t' : A.actHom f v' ⟶ A.actHom f v₂'}
    (ht : A.act.map₂ (f := f ×ₘ v') (g := f ×ₘ v₂') (𝟙 f ×ₘ t) = t') :
    LegsComm (A.actNat (idNat f) σ) (A.actNat (idNat f) σ₂)
      (A.act.map₂ (f := f ×ₘ v) (g := f ×ₘ v₂) (𝟙 f ×ₘ s)) t' := by
  subst ht
  rw [actNat_eq_mapSquare, actNat_eq_mapSquare]
  exact A.act.mapSquare_legsComm (Prod.ext (LegsComm.refl (idNat f)) h)

/-- One after the other, then joining, is joining both at once. -/
theorem legsComm_joinNat (f : a ⟶ a') (g : b ⟶ b') (m : M) :
    LegsComm (joinNat A f g m) (actInvNat A f g (𝟙 m))
      (splitNat A f g m).hom (𝟙 _) := by
  exact ((congrArg (fun z => (joinNat A f g m).hom ≫ z) (Bicategory.whiskerLeft_id _ _)).trans
    (Category.comp_id _)).symm

/-- The square of the join at `w` above that at `f` and `g` is the square at all three. -/
theorem legsComm_joinAbove (f : a ⟶ a') (g : b ⟶ b') (w : n ⟶ n') :
    LegsComm (sqVPaste (assocInvIdNat A a b w) (joinNat A f g n')) (actInvNat A f g w)
      (nestSplit A f g w).hom (splitAt A (MC.tensorHom f g) w).hom := by
  let p : ((a, b), n) ⟶ ((a, b), n') := (𝟙 a ×ₘ 𝟙 b) ×ₘ w
  let q : ((a, b), n') ⟶ ((a', b'), n') := (f ×ₘ g) ×ₘ 𝟙 n'
  let r : ((a, b), n) ⟶ ((a', b'), n') := (f ×ₘ g) ×ₘ w
  let i : p ≫ q ⟶ r := ((λ_ f).hom ×ₘ (λ_ g).hom) ×ₘ (ρ_ w).hom
  have h₁ : LegsComm (sqVPaste (actInvNat A (𝟙 a) (𝟙 b) w) (actInvNat A f g (𝟙 n')))
      (actInvNat A f g w) _ _ :=
    LegsComm.comp (A.assoc.inv.naturality_sqVPaste p q) (A.assoc.inv.naturality_naturality i)
  have h₂ : LegsComm (assocInvIdNat A a b w) (actInvNat A (𝟙 a) (𝟙 b) w) (𝟙 _)
      (A.actHomIso (MC.tensorIdIso a b) (Iso.refl w)).inv := by
    exact legsComm_changeRight _ _
  have h := (h₂.sqVPaste (legsComm_joinNat A f g n')).comp h₁
  have es : (nestSplit A f g w).hom = (𝟙 _ ▷ _ ≫ _ ◁ (splitNat A f g n').hom) ≫
      ((Twist.iterAct A).mapComp p q).inv ≫ (Twist.iterAct A).map₂ i := by
    have e : ((Twist.iterAct A).mapComp p q).inv =
        (A.actComp (𝟙 a) f (A.actHom (𝟙 b) w) (A.actHom g (𝟙 n'))).hom ≫
          (A.actHomIso (Iso.refl (𝟙 a ≫ f)) (A.actComp (𝟙 b) g w (𝟙 n'))).hom := by
      change (_ ≫ _) ≫ (((Pseudofunctor.id C).prod A.act).comp A.act).map₂
        (𝟙 (((Bicategory.Prod.reassoc C C M).map (p ≫ q)))) = _
      rw [PrelaxFunctor.map₂_id]
      exact Category.comp_id _
    rw [e]
    refine Eq.trans ?_ (congrArg (fun z => z ≫ _)
      ((congrArg (fun z => z ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))).symm
    refine Eq.trans ?_ (congrArg (fun z => _ ≫ z) (Category.assoc _ _ _)).symm
    simp only [nestSplit, Iso.trans_hom, whiskerLeftIso_hom, ActionData.actHomIso,
      PrelaxFunctor.map₂Iso_hom]
    refine congrArg (fun z => _ ≫ _ ≫ z) ?_
    refine Eq.trans (congrArg A.act.map₂ ?_) (A.act.map₂_comp _ _)
    exact Prod.ext (Category.id_comp _).symm rfl
  have et : (splitAt A (MC.tensorHom f g) w).hom =
      ((A.actHomIso (MC.tensorIdIso a b) (Iso.refl w)).inv ▷ _ ≫ _ ◁ 𝟙 _) ≫
        ((Twist.pairAct A).mapComp p q).inv ≫ (Twist.pairAct A).map₂ i := by
    refine Eq.trans ?_ (congrArg (fun z => z ≫ _)
      ((congrArg (fun z => _ ≫ z) (Bicategory.whiskerLeft_id _ _)).trans
        (Category.comp_id _))).symm
    rw [← splitAt_tensorHom]
    refine congrArg (fun z => _ ≫ z) ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (fun z => _ ≫ z) ?_
    refine Eq.trans (congrArg A.act.map₂ ?_) (A.act.map₂_comp _ _)
    exact Prod.ext rfl (Category.id_comp _).symm
  rw [es, et]
  exact h

/-- A square under an object above a slide is the square under `f`. -/
theorem legsComm_actSlide (f : a ⟶ a') {o o' : M} {v : n ⟶ n'} {v' : o ⟶ o'} {j : n ⟶ o}
    {j' : n' ⟶ o'} (τ : v ≫ j' ≅ j ≫ v') :
    LegsComm (sqVPaste ((A.actBy a).mapSquare τ) ((actTrans A f).naturality j').symm)
      (A.actNat (idNat f) τ) (splitAt A f v).hom (splitAt A f v').hom := by
  let P : (𝟙 a ×ₘ v : (a, n) ⟶ (a, n')) ≫ (𝟙 a ×ₘ j') ≅ (𝟙 a ×ₘ j) ≫ (𝟙 a ×ₘ v') :=
    Iso.prod (idNat (𝟙 a)) τ
  let Q : (f ×ₘ 𝟙 n' : (a, n') ⟶ (a', n')) ≫ (𝟙 a' ×ₘ j') ≅ (𝟙 a ×ₘ j') ≫ (f ×ₘ 𝟙 o') :=
    Iso.prod (idNat f) (idNat j').symm
  let R : (f ×ₘ v : (a, n) ⟶ (a', n')) ≫ (𝟙 a' ×ₘ j') ≅ (𝟙 a ×ₘ j) ≫ (f ×ₘ v') :=
    Iso.prod (idNat f) τ
  have hPQ : LegsComm (sqVPaste P Q) R ((λ_ f).hom ×ₘ (ρ_ v).hom)
      ((λ_ f).hom ×ₘ (ρ_ v').hom) :=
    Prod.ext (legsComm_idNat_leftUnitor f) (legsComm_idNat_rightUnitor τ)
  have hs : ((actTrans A f).naturality j').symm = A.actNat (idNat f) (idNat j').symm :=
    (congrArg Iso.symm (actTrans_naturality A f j')).trans (A.actNat_symm _ _)
  rw [HigherFusion.ModuleTwoCategory.actBy_mapSquare, hs, actNat_eq_mapSquare,
    actNat_eq_mapSquare, actNat_eq_mapSquare]
  exact LegsComm.comp (A.act.mapSquare_sqVPaste P Q) (A.act.mapSquare_legsComm hPQ)

/-- A square of joins under `f`. -/
theorem legsComm_actJoinNat (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') (m : M) :
    LegsComm (A.actNat (idNat f) (joinNat A g h m))
      (A.actNat (idNat f) (actInvNat A g h (𝟙 m)))
      (A.actHomIso (Iso.refl f) (splitNat A g h m)).hom (𝟙 _) := by
  exact legsComm_actNat A (legsComm_joinNat A g h m) (A.act.map₂_id _)

variable (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') (m : M)

/-- **Joining three is natural along successive 1-morphisms.** -/
theorem joinCell_squareComm_split :
    SquareComm
      (pasteNat (sqVPaste (assocInvIdNat A a b (A.actHom h (𝟙 m)))
          (joinNat A f g (A.actObj c' m)))
        (pasteNat (joinNat A (MC.tensorHom f g) h m)
          (A.actNat (MC.assocNat f g h) (idNat (𝟙 m)))))
      (whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso ((A.actBy a).mapComp
            (A.actHom (𝟙 b) (A.actHom h (𝟙 m))) (A.actHom g (𝟙 (A.actObj c' m)))).symm _) _ ≪≫
        pasteNat
          (sqVPaste ((A.actBy a).mapSquare (joinNat A g h m))
            ((actTrans A f).naturality (actInvApp A b' c' m)).symm)
          (joinNat A f (MC.tensorHom g h) m))
      (joinCell A a b c m).hom (joinCell A a' b' c' m).hom := by
  let E := nestSplit A f g (A.actHom h (𝟙 m))
  have hs : LegsComm
      (pasteNat (sqVPaste (assocInvIdNat A a b (A.actHom h (𝟙 m)))
          (joinNat A f g (A.actObj c' m)))
        (pasteNat (joinNat A (MC.tensorHom f g) h m)
          (A.actNat (MC.assocNat f g h) (idNat (𝟙 m)))))
      (pasteNat (actInvNat A f g (A.actHom h (𝟙 m)))
        (pasteNat (actInvNat A (MC.tensorHom f g) h (𝟙 m))
          (A.actNat (MC.assocNat f g h) (idNat (𝟙 m)))))
      E.hom (𝟙 _) :=
    (legsComm_joinAbove A f g (A.actHom h (𝟙 m))).pasteNat
      ((legsComm_joinNat A (MC.tensorHom f g) h m).pasteNat (LegsComm.refl _))
  have ht := ((legsComm_actSlide A f (joinNat A g h m)).comp
      (legsComm_actJoinNat A f g h m)).pasteNat
    (LegsComm.of_eq (legsComm_joinNat A f (MC.tensorHom g h) m) (Category.comp_id _).symm rfl)
  have ht' : LegsComm
      (whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso ((A.actBy a).mapComp
            (A.actHom (𝟙 b) (A.actHom h (𝟙 m))) (A.actHom g (𝟙 (A.actObj c' m)))).symm _) _ ≪≫
        pasteNat
          (sqVPaste ((A.actBy a).mapSquare (joinNat A g h m))
            ((actTrans A f).naturality (actInvApp A b' c' m)).symm)
          (joinNat A f (MC.tensorHom g h) m))
      (nestedInvNat A f g h (𝟙 m)) E.hom (𝟙 _) :=
    LegsComm.of_eq (legsComm_changeLeft _ _ ht)
      ((Category.assoc _ _ _).trans (congrArg Iso.hom ((congrArg
        (fun e => (α_ _ _ _).symm ≪≫ whiskerRightIso e _ ≪≫ splitAt A f _ ≪≫ _)
        (A.actBy_mapComp a _ _)).trans (nestSplit_eq A f g (A.actHom h (𝟙 m)))))) rfl
  exact SquareComm.of_legsComm_iso E.symm (Iso.refl _)
    (LegsComm.inv E (Iso.refl _) hs) (LegsComm.inv E (Iso.refl _) ht')
    (joinCell_squareComm A f g h (𝟙 m))

end FarTopology.Fusion

end
