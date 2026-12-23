/-
Joining successive 1-morphisms against the comparison of two successive actions with one.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairNatural
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Cell
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.JoinSplit
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares

/-!
# The laws of joining two successive 1-morphisms

For `f : a ⟶ a'` and `g : b ⟶ b'` the cells that join `g` and then `f` are natural in the point
and commute with the comparisons of two successive actions with the action of `a ⊗ b`.

* `FarTopology.Fusion.squareComm_joinNat`: naturality in the point.
* `FarTopology.Fusion.legsComm_joinLaw`: the law against the comparisons.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {D : Type u} [Bicategory.{w, v} D]

/-- A cube read as a law between pastings along ends. -/
theorem core_joinLaw {o q₁ q₂ o' q₁' q₂' k₁ k₁' : D} {X : o ⟶ q₁} {j : q₁ ⟶ q₂}
    {X' : o' ⟶ q₁'} {j' : q₁' ⟶ q₂'} {k : o ⟶ k₁} {Y : k₁ ⟶ q₂} {k' : o' ⟶ k₁'}
    {Y' : k₁' ⟶ q₂'} {u : o ⟶ o'} {v : q₁ ⟶ q₁'} {v₂ : q₂ ⟶ q₂'} {u₂ : k₁ ⟶ k₁'}
    {T : u ≫ X' ≅ X ≫ v} {J : v ≫ j' ≅ j ≫ v₂} {S : u ≫ k' ≅ k ≫ u₂}
    {W : u₂ ≫ Y' ≅ Y ≫ v₂} {κ : X ≫ j ≅ k ≫ Y} {κ' : X' ≫ j' ≅ k' ≫ Y'}
    (h : SquareComm (pasteNat T J) (pasteNat S W) κ.hom κ'.hom) :
    LegsComm (sqVPaste T κ'.symm) (sqVPaste κ.symm W) S.hom J.hom := by
  unfold SquareComm at h
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    at h
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ u ◁ (κ'.inv ≫ κ'.hom) ⊗≫ S.hom ▷ Y' ⊗≫ k ◁ W.hom ⊗≫ κ.inv ▷ v₂ ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ κ'.inv ⊗≫
        (u ◁ κ'.hom ≫ (α_ u k' Y').inv ≫ S.hom ▷ Y' ≫ (α_ k u₂ Y').hom ≫ k ◁ W.hom ≫
          (α_ k Y v₂).inv) ⊗≫ κ.inv ▷ v₂ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ u ◁ κ'.inv ⊗≫ T.hom ▷ j' ⊗≫ X ◁ J.hom ⊗≫ (κ.hom ≫ κ.inv) ▷ v₂ ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- Changing the right leg of a square, read from the square. -/
theorem legsComm_toChangeRight {a b a' b' : D} {x : a ⟶ b} {x' : a' ⟶ b'} {u : a ⟶ a'}
    {v v₂ : b ⟶ b'} (m : u ≫ x' ≅ x ≫ v) (e : v ≅ v₂) :
    LegsComm m (m ≪≫ whiskerLeftIso x e) (𝟙 u) e.hom := by
  simp [LegsComm]

/-- The image of a cell whiskered on the right and followed by another. -/
theorem core_mapWhisker {E : Type u₁} [Bicategory.{w₁, v₁} E] (G : E ⥤ᵖ D) {a a₁ b c e : E}
    {p : a ⟶ a₁} {q : a₁ ⟶ b} {w : a ⟶ b} {j : b ⟶ c} {k : a ⟶ e} {h : e ⟶ c}
    (σ : p ≫ q ⟶ w) (n : w ≫ j ⟶ k ≫ h) :
    (G.mapComp p q).inv ▷ G.map j ≫ G.map₂ σ ▷ G.map j ≫ (G.mapComp w j).inv ≫ G.map₂ n ≫
        (G.mapComp k h).hom =
      (G.mapComp p q).inv ▷ G.map j ≫ (G.mapComp (p ≫ q) j).inv ≫ G.map₂ (σ ▷ j ≫ n) ≫
        (G.mapComp k h).hom := by
  simp [Pseudofunctor.map₂_whisker_right]

end Plain

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {a b a' b' : C} (f : a ⟶ a') (g : b ⟶ b') {y y' : M} (w : y ⟶ y')

/-- One after the other is both at once, naturally in the point. -/
theorem squareComm_splitNat :
    SquareComm
      (pasteNat ((A.actBy a).mapSquare ((actTrans A g).naturality w))
        ((actTrans A f).naturality (A.actHom (𝟙 b') w)))
      (A.actNat (idNat f).symm (A.actNat (idNat g).symm (idNat w)))
      (splitNat A f g y).hom (splitNat A f g y').hom := by
  have e₁ : (A.actBy a).mapSquare ((actTrans A g).naturality w) =
      A.actNat (idNat (𝟙 a)) (A.actNat (idNat g).symm (idNat w)) := by
    rw [actTrans_naturality]
    exact HigherFusion.ModuleTwoCategory.actBy_mapSquare A a _
  refine Eq.mpr (congrArg (fun n => SquareComm n _ _ _)
    (congrArg₂ pasteNat e₁ (actTrans_naturality A f (A.actHom (𝟙 b') w)))) ?_
  let W := A.actNat (idNat g).symm (idNat w)
  let P : (𝟙 a ×ₘ A.actHom (𝟙 b) w : (a, A.actObj b y) ⟶ (a, A.actObj b y')) ≫
      (𝟙 a ×ₘ A.actHom g (𝟙 y')) ≅
        (𝟙 a ×ₘ A.actHom g (𝟙 y)) ≫ (𝟙 a ×ₘ A.actHom (𝟙 b') w) :=
    Iso.prod (idNat (𝟙 a)) W
  let Q : (𝟙 a ×ₘ A.actHom (𝟙 b') w : (a, A.actObj b' y) ⟶ (a, A.actObj b' y')) ≫
      (f ×ₘ 𝟙 (A.actObj b' y')) ≅
        (f ×ₘ 𝟙 (A.actObj b' y)) ≫ (𝟙 a' ×ₘ A.actHom (𝟙 b') w) :=
    Iso.prod (idNat f).symm (idNat (A.actHom (𝟙 b') w))
  have h₁ : SquareComm (pasteNat (A.actNat (idNat (𝟙 a)) W)
        (A.actNat (idNat f).symm (idNat (A.actHom (𝟙 b') w))))
      (A.actNat (pasteNat (idNat (𝟙 a)) (idNat f).symm)
        (pasteNat W (idNat (A.actHom (𝟙 b') w))))
      (A.actComp (𝟙 a) f (A.actHom g (𝟙 y)) (𝟙 _)).hom
      (A.actComp (𝟙 a) f (A.actHom g (𝟙 y')) (𝟙 _)).hom := by
    rw [actNat_eq_mapSquare, actNat_eq_mapSquare, actNat_eq_mapSquare]
    exact SquareComm.inv (A.act.mapComp (𝟙 a ×ₘ A.actHom g (𝟙 y)) (f ×ₘ 𝟙 (A.actObj b' y)))
      (A.act.mapComp (𝟙 a ×ₘ A.actHom g (𝟙 y')) (f ×ₘ 𝟙 (A.actObj b' y')))
      (SquareComm.mapComp_hom A.act P Q)
  refine h₁.comp ?_
  rw [actNat_eq_mapSquare, actNat_eq_mapSquare]
  let P₂ : (𝟙 a ×ₘ A.actHom (𝟙 b) w : (a, A.actObj b y) ⟶ (a, A.actObj b y')) ≫
      ((𝟙 a ≫ f) ×ₘ (A.actHom g (𝟙 y') ≫ 𝟙 _)) ≅
        ((𝟙 a ≫ f) ×ₘ (A.actHom g (𝟙 y) ≫ 𝟙 _)) ≫ (𝟙 a' ×ₘ A.actHom (𝟙 b') w) :=
    Iso.prod (pasteNat (idNat (𝟙 a)) (idNat f).symm) (pasteNat W (idNat (A.actHom (𝟙 b') w)))
  let Q₂ : (𝟙 a ×ₘ A.actHom (𝟙 b) w : (a, A.actObj b y) ⟶ (a, A.actObj b y')) ≫
      (f ×ₘ A.actHom g (𝟙 y')) ≅
        (f ×ₘ A.actHom g (𝟙 y)) ≫ (𝟙 a' ×ₘ A.actHom (𝟙 b') w) :=
    Iso.prod (idNat f).symm W
  have h₂ : SquareComm P₂ Q₂ ((λ_ f).hom ×ₘ (ρ_ (A.actHom g (𝟙 y))).hom)
      ((λ_ f).hom ×ₘ (ρ_ (A.actHom g (𝟙 y'))).hom) :=
    Prod.ext (SquareComm.leftUnitor_hom (idNat f).symm) (SquareComm.rightUnitor_hom W)
  exact SquareComm.map A.act h₂

/-- The tensor product of the squares of two identities, along the unit constraints. -/
theorem legsComm_tensorNat_idLegs :
    LegsComm (MC.tensorNat (idNat f).symm (idNat g).symm) (idNat (MC.tensorHom f g)).symm
      (MC.tensorIdIso a b).hom (MC.tensorIdIso a' b').hom :=
  Twist.mapSquare_idLeg MC.tensor ((f ×ₘ g) : (a, b) ⟶ (a', b'))

/-- **Joining two successive 1-morphisms is natural in the point.** -/
theorem squareComm_joinNat :
    SquareComm
      (pasteNat
        (pasteNat ((A.actBy a).mapSquare ((actTrans A g).naturality w))
          ((actTrans A f).naturality (A.actHom (𝟙 b') w)))
        (assocInvIdNat A a' b' w))
      (pasteNat (assocInvIdNat A a b w) ((actTrans A (MC.tensorHom f g)).naturality w))
      (joinNat A f g y).hom (joinNat A f g y').hom := by
  rw [show (actTrans A (MC.tensorHom f g)).naturality w =
    A.actNat (idNat (MC.tensorHom f g)).symm (idNat w) from actTrans_naturality A _ w]
  let t := A.actHomIso (MC.tensorIdIso a' b') (Iso.refl w)
  have hA : LegsComm
      (A.actNat (MC.tensorNat (idNat f).symm (idNat g).symm) (idNat w))
      (A.actNat (idNat (MC.tensorHom f g)).symm (idNat w))
      (A.actHomIso (MC.tensorIdIso a b) (Iso.refl w)).hom t.hom := by
    rw [actNat_eq_mapSquare, actNat_eq_mapSquare]
    exact A.act.mapSquare_legsComm
      (Prod.ext (legsComm_tensorNat_idLegs f g) (LegsComm.refl (idNat w)))
  have h := SquareComm.of_legsComm_iso
    (n₁ := pasteNat (A.actNat (idNat f).symm (A.actNat (idNat g).symm (idNat w)))
      (actInvNat A (𝟙 a') (𝟙 b') w))
    (m₁ := pasteNat (A.actNat (idNat f).symm (A.actNat (idNat g).symm (idNat w)))
      (assocInvIdNat A a' b' w))
    (n₂ := pasteNat (actInvNat A (𝟙 a) (𝟙 b) w)
      (A.actNat (MC.tensorNat (idNat f).symm (idNat g).symm) (idNat w)))
    (m₂ := pasteNat (assocInvIdNat A a b w)
      (A.actNat (idNat (MC.tensorHom f g)).symm (idNat w)))
    (Iso.refl _) t
    ((LegsComm.refl _).pasteNat (legsComm_toChangeRight (actInvNat A (𝟙 a') (𝟙 b') w) t))
    ((legsComm_toChangeRight (actInvNat A (𝟙 a) (𝟙 b) w) _).pasteNat hA)
    (squareComm_actInvNat A (idNat f).symm (idNat g).symm (idNat w))
  exact ((squareComm_splitNat A f g w).whiskerRight (assocInvIdNat A a' b' w)).comp h

variable (β : Braiding MC.toTensorAssociator) (c : C) (m : M)

/-- The square of acting by `g` and commuting, as a leg of two successive commutations. -/
abbrev innerTwist :=
  pasteNat (Twist.twistNat A β (𝟙 c) (𝟙 a) (A.actHom g (𝟙 m)))
    ((A.actBy a).mapSquare (Twist.comparisonCell A β g c m).symm)

/-- The square of commuting and acting by `f`. -/
abbrev outerTwist (f : a ⟶ a') (b' : C) :=
  pasteNat (Twist.comparisonCell A β f c (A.actObj b' m)).symm
    ((actTrans A f).naturality (Twist.twistApp A β c b' m)).symm

/-- The merged left legs of two successive commutations. -/
abbrev leftSplit :=
  A.mergeRight c (A.actHom (𝟙 a) (A.actHom g (𝟙 m))) (A.actHom f (𝟙 (A.actObj b' m))) ≪≫
    A.actHomIso (Iso.refl (𝟙 c)) (splitNat A f g m)

/-- The right legs of two successive commutations. -/
abbrev rightSplit :=
  splitNat A f g (A.actObj c m) ≪≫
    A.actHomIso (Iso.refl f) (A.actHomIso (Iso.refl g) (A.actIdIso c m).symm)

/-- A unit constraint after the action at an identity is the right unitor. -/
theorem actComp_idIso {q z : M} (r : q ⟶ z) :
    A.actHom (𝟙 c) r ◁ (A.actIdIso c z).inv ≫ (A.actComp (𝟙 c) (𝟙 c) r (𝟙 z)).hom ≫
        (A.actHomIso (λ_ (𝟙 c)) (ρ_ r)).hom = (ρ_ (A.actHom (𝟙 c) r)).hom := by
  have h : (A.act.mapComp (𝟙 c ×ₘ r : (c, q) ⟶ (c, z)) (𝟙 c ×ₘ 𝟙 z)).inv ≫
      A.act.map₂ ((ρ_ (𝟙 c)).hom ×ₘ (ρ_ r).hom) =
        A.actHom (𝟙 c) r ◁ (A.act.mapId (c, z)).hom ≫ (ρ_ (A.actHom (𝟙 c) r)).hom :=
    (Iso.inv_comp_eq _).2 (A.act.map₂_right_unitor (𝟙 c ×ₘ r : (c, q) ⟶ (c, z)))
  rw [← cancel_epi (A.actHom (𝟙 c) r ◁ (A.act.mapId (c, z)).hom)]
  simp [ActionData.actIdIso, ActionData.actComp, ActionData.actHomIso,
    Bicategory.unitors_equal]
  exact h

/-- The commutation at a 1-morphism and an identity, read as the comparison. -/
theorem legsComm_twistNat_point {n n' : C} (h : n ⟶ n') (z : M) :
    LegsComm (Twist.twistNat A β (𝟙 c) h (𝟙 z)) (Twist.comparisonCell A β h c z).symm
      (Iso.refl _).hom (A.actHomIso (Iso.refl h) (A.actIdIso c z)).hom := by
  refine LegsComm.of_eq (twistNat_id_legsComm (B := A) β h c (Iso.refl (𝟙 z))) ?_ ?_
  · simp only [ActionData.actHomIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    erw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
  · refine congrArg Iso.hom (congrArg (A.actHomIso (Iso.refl h)) ?_)
    ext
    simp only [ActionData.actHomIso, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom]
    erw [PrelaxFunctor.map₂_id, Category.id_comp]

/-- The squares of the commutation at composites are the pastings. -/
theorem legsComm_twistNat_comp {a₁ a₂ a₃ b₁ b₂ b₃ : C} {n₁ n₂ n₃ : M} (p : a₁ ⟶ a₂)
    (p' : a₂ ⟶ a₃) (q : b₁ ⟶ b₂) (q' : b₂ ⟶ b₃) (r : n₁ ⟶ n₂) (r' : n₂ ⟶ n₃) :
    LegsComm (sqVPaste (Twist.twistNat A β p q r) (Twist.twistNat A β p' q' r'))
      (Twist.twistNat A β (p ≫ p') (q ≫ q') (r ≫ r'))
      (A.actComp p p' (A.actHom q r) (A.actHom q' r') ≪≫
        A.actHomIso (Iso.refl _) (A.actComp q q' r r')).hom
      (A.actComp q q' (A.actHom p r) (A.actHom p' r') ≪≫
        A.actHomIso (Iso.refl _) (A.actComp p p' r r')).hom := by
  let u : ((a₁, b₁), n₁) ⟶ ((a₂, b₂), n₂) := (p ×ₘ q) ×ₘ r
  let v : ((a₂, b₂), n₂) ⟶ ((a₃, b₃), n₃) := (p' ×ₘ q') ×ₘ r'
  refine LegsComm.of_eq ((Twist.trans A β).naturality_sqVPaste u v) ?_ ?_
  · change (_ ≫ _) ≫ (((Pseudofunctor.id C).prod A.act).comp A.act).map₂
      (𝟙 (((Bicategory.Prod.reassoc C C M).map (u ≫ v)))) = _
    rw [PrelaxFunctor.map₂_id]
    exact Category.comp_id _
  · change ((_ ≫ _) ≫ (((Pseudofunctor.id C).prod A.act).comp A.act).map₂
      (𝟙 (((Bicategory.Prod.reassoc C C M).map (Twist.swapFst.map (u ≫ v)))))) ≫
      (Twist.iterAct A).map₂ (𝟙 (Twist.swapFst.map (u ≫ v))) = _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact (Category.comp_id _).trans (Category.comp_id _)

/-- Two successive commutations are the two commutations at once. -/
theorem legsComm_twistTwice :
    LegsComm (sqVPaste (innerTwist A g β c m) (outerTwist A β c m f b'))
      (twistTwiceNat A (𝟙 c) f g (𝟙 m) β)
      (leftSplit A f g c m).hom (rightSplit A f g c m).hom := by
  refine Eq.mp (congrArg (fun n => LegsComm n _ _ _) (pasteNat_sqVPaste
    (Twist.twistNat A β (𝟙 c) (𝟙 a) (A.actHom g (𝟙 m)))
    ((A.actBy a).mapSquare (Twist.comparisonCell A β g c m).symm)
    (Twist.comparisonCell A β f c (A.actObj b' m)).symm
    ((actTrans A f).naturality (Twist.twistApp A β c b' m)).symm)) ?_
  let q := A.actHom g (𝟙 m)
  let z := A.actObj b' m
  have h₁ := ((LegsComm.refl (Twist.twistNat A β (𝟙 c) (𝟙 a) q)).sqVPaste
      (LegsComm.inv _ _ (legsComm_twistNat_point A β c f z))).comp
    ((legsComm_twistNat_comp A β (𝟙 c) (𝟙 c) (𝟙 a) f q (𝟙 z)).comp
      (Twist.twistNat_legsComm A β (λ_ (𝟙 c)).hom (λ_ f).hom (ρ_ q).hom))
  have h₂ := (legsComm_actSlide A f (Twist.comparisonCell A β g c m).symm).comp
    (legsComm_actNat A (LegsComm.inv _ _ (legsComm_twistNat_point A β c g m))
      (t' := (A.actHomIso (Iso.refl f)
        (A.actHomIso (Iso.refl g) (A.actIdIso c m).symm)).hom) rfl)
  refine LegsComm.pasteNat (LegsComm.of_eq h₁ ?_ ?_)
    (LegsComm.of_eq h₂ (?_ : _ = (splitAt A f (A.actHom (𝟙 c) q)).hom) rfl)
  · refine (congrArg (· ≫ _) ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
      ((Category.id_comp _).trans (Bicategory.whiskerLeft_id _ _)))).trans
      ((Category.id_comp _).trans ?_)
    simp only [leftSplit, ActionData.mergeRight, splitNat, ActionData.actHomIso,
      ActionData.actComp, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc,
      ← PrelaxFunctor.map₂_comp]
    refine congrArg (fun z => _ ≫ A.act.map₂ z) (Prod.ext ?_ ?_)
    · simp
    · simp [q, z]
  · have hn := mapComp_inv_natural A.act
      (f := (𝟙 a ×ₘ A.actHom (𝟙 c) q : (a, A.actObj c (A.actObj b m)) ⟶ (a, A.actObj c z)))
      (f' := (𝟙 a ×ₘ A.actHom (𝟙 c) q : (a, A.actObj c (A.actObj b m)) ⟶ (a, A.actObj c z)))
      (g := (f ×ₘ 𝟙 (A.actObj c z) : (a, A.actObj c z) ⟶ (a', A.actObj c z)))
      (g' := (f ×ₘ A.actHom (𝟙 c) (𝟙 z) : (a, A.actObj c z) ⟶ (a', A.actObj c z)))
      (𝟙 _) (𝟙 f ×ₘ (A.actIdIso c z).inv)
    simp only [PrelaxFunctor.map₂_id] at hn
    simp only [splitAt, ActionData.actHomIso, ActionData.actComp, Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
    erw [reassoc_of% hn]
    simp only [← PrelaxFunctor.map₂_comp]
    refine congrArg (fun z => _ ≫ A.act.map₂ z) (Prod.ext ?_ ?_)
    · simp
    · simpa [ActionData.actComp, ActionData.actHomIso, Bicategory.unitors_equal, z] using
        actComp_idIso A c q
  · exact (congrArg (_ ≫ ·) (A.act.map₂_id _)).trans (Category.comp_id _)

variable {β} (H : Hexagonators β)

/-- The legs of the law on the side of the comparisons. -/
abbrev joinLawLeg :=
  whiskerRightIso (A.mergeRight c (A.actHom (𝟙 a) (A.actHom g (𝟙 m)))
      (A.actHom f (𝟙 (A.actObj b' m)))) _ ≪≫
    A.mergeRight c _ (actInvApp A a' b' m) ≪≫
    A.actHomIso (Iso.refl (𝟙 c)) (joinNat A f g m) ≪≫
    (A.mergeRight c (actInvApp A a b m) (A.actHom (MC.tensorHom f g) (𝟙 m))).symm

/-- **Joining two successive 1-morphisms commutes with the comparisons.** -/
theorem legsComm_joinLaw :
    LegsComm
      (sqVPaste (sqVPaste (innerTwist A g β c m) (outerTwist A β c m f b'))
        (pairComparison A H c a' b' m).symm)
      (sqVPaste (pairComparison A H c a b m).symm
        (Twist.comparisonCell A β (MC.tensorHom f g) c m).symm)
      (joinLawLeg A f g c m).hom (joinNat A f g (A.actObj c m)).hom := by
  have h₁ := ((legsComm_twistTwice A f g β c m).sqVPaste
    (LegsComm.refl (pairComparison A H c a' b' m).symm)).comp
    (core_joinLaw (squareComm_pairComparison A H (𝟙 c) f g (𝟙 m)))
  have h₃ := h₁.comp ((LegsComm.refl (pairComparison A H c a b m).symm).sqVPaste
    (legsComm_twistNat_point A β c (MC.tensorHom f g) m))
  refine LegsComm.of_eq h₃ ?_ ?_
  · have hM : ∀ {p q r : M} (u : p ⟶ q) (v : q ⟶ r),
        A.mergeRight c u v = ((A.actBy c).mapComp u v).symm :=
      fun u v => (A.actBy_mapComp c u v).symm
    refine Eq.trans ?_ (Eq.trans (core_mapWhisker (A.actBy c) (splitNat A f g m).hom
      (actInvNat A f g (𝟙 m)).hom) ?_)
    · rw [← HigherFusion.ModuleTwoCategory.actBy_mapSquare A c (actInvNat A f g (𝟙 m))]
      simp only [leftSplit, hM, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
        Iso.refl_hom]
      erw [id_whiskerRight, Bicategory.whiskerLeft_id, Bicategory.whiskerLeft_id]
      refine ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).trans ?_
      erw [comp_whiskerRight]
      exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Category.assoc _ _ _)
    · simp only [joinLawLeg, joinNat, hM, Iso.trans_hom]
      rfl
  · let i := A.actIdIso c m
    let η : ((f ×ₘ g) ×ₘ 𝟙 (A.actObj c m) : ((a, b), A.actObj c m) ⟶ ((a', b'), A.actObj c m)) ⟶
        ((f ×ₘ g) ×ₘ A.actHom (𝟙 c) (𝟙 m)) := (𝟙 f ×ₘ 𝟙 g) ×ₘ i.inv
    have hn := A.assoc.inv.naturality_naturality η
    have hc : A.act.map₂ ((MC.tensor.map₂ (f := f ×ₘ g) (g := f ×ₘ g) (𝟙 f ×ₘ 𝟙 g)) ×ₘ i.inv) ≫
        (A.actHomIso (Iso.refl (MC.tensorHom f g)) (A.actIdIso c m)).hom =
          𝟙 (A.actHom (MC.tensorHom f g) (𝟙 (A.actObj c m))) := by
      refine (A.act.map₂_comp _ _).symm.trans ((congrArg A.act.map₂ (Prod.ext ?_ ?_)).trans
        (A.act.map₂_id _))
      · exact (Category.comp_id _).trans (MC.tensor.map₂_id _)
      · exact i.inv_hom_id
    simp only [rightSplit, joinNat, Iso.trans_hom]
    erw [id_whiskerRight, Bicategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
    refine (congrArg (· ≫ _) ((congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans
      (Category.assoc _ _ _))).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
    exact (congrArg (· ≫ _) hn).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((Bicategory.whiskerLeft_comp _ _ _).symm.trans
        ((congrArg _ hc).trans (Bicategory.whiskerLeft_id _ _)))).trans (Category.comp_id _)))

end FarTopology.Fusion

end
