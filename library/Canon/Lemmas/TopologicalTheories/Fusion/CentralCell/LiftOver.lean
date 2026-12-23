/-
The mate of the associativity cell of alpha induction over the second hexagonator.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.SecondRegular
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PairOver

/-!
# The lift cell of alpha induction over the second hexagonator

If the associativity cell of alpha induction at `d`, followed by two inverse associativities, is
`omegaPost`, then its mate lies over the hexagonator at `(a, b, d)` solved for the braiding at
`(a ⊗ b, d)`.

* `FarTopology.Fusion.liftBase`: the 2-cell of the acting bicategory.
* `FarTopology.Fusion.overCell_liftCell_base`: the mate lies over it.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : B ⥤ᵖ D}

/-- A comparison of composites lies over the identity. -/
theorem overCell_conjCore {z t w : D} {X W : B} {x : z ⟶ t} {y : t ⟶ F.obj X} {i : z ⟶ w}
    {l : w ⟶ F.obj W} {a : X ⟶ W} (κ : (x ≫ y) ≫ F.map a ≅ i ≫ l) :
    F.OverCell
      (F.compOver (F.compOver (frameOver F x y) (endOver F y)) (idNat (F.map a)))
      (F.compOver κ.symm (endOver F l)) κ.hom ((λ_ (𝟙 X)).hom ▷ a ≫ (λ_ a).hom ≫ (ρ_ a).inv) := by
  have h := (((Pseudofunctor.OverCell.inv (t := Iso.refl (x ≫ y)) (s := (λ_ (𝟙 X)).symm)
    (overCell_endOver_comp x y)).whiskerRight (idNat (F.map a))).comp
      (Pseudofunctor.OverCell.inv (t := κ.symm) (s := ρ_ a ≪≫ (λ_ a).symm)
        (overCell_square (F := F) κ.symm)))
  refine LegsComm.of_eq h ?_ (congrArg F.map₂ ?_)
  · simp
  · simp

/-- The core of the passage from the two pastings of the second hexagon law to the mate. -/
theorem core_liftOver {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ p₁ p₂ p₃ p₄ p₅ : D} {f₁ : o₀ ⟶ o₁}
    {f₂ : o₁ ⟶ o₂} {g₀ : o₂ ⟶ o₃} {hb : o₃ ⟶ o₄} {hc : o₄ ⟶ o₅} {f₃ : o₂ ⟶ o₆} {f₄ : o₆ ⟶ o₇}
    {f₅ : o₇ ⟶ o₅} {i₀ : o₀ ⟶ o₈} {i₁ : o₈ ⟶ o₃} {N₀ : o₈ ⟶ o₉} {i₅ : o₉ ⟶ o₄}
    {Tw : o₀ ⟶ p₁} {f₁' : p₁ ⟶ p₂} {om : o₁ ⟶ p₂} {f₂' : p₂ ⟶ o₆} {j : p₁ ⟶ p₃}
    {j' : p₃ ⟶ o₇} {oa : p₃ ⟶ p₄} {t₅ : p₄ ⟶ o₅} {n : p₁ ⟶ p₅} {t₄ : p₅ ⟶ p₄}
    {x : p₅ ⟶ o₉}
    (μ : N₀ ≫ i₅ ≅ i₁ ≫ hb) (κ₀ : (f₁ ≫ f₂) ≫ g₀ ≅ i₀ ≫ i₁)
    (X : g₀ ≫ hb ≫ hc ≅ f₃ ≫ f₄ ≫ f₅) (O₁ : om ≫ f₂' ≅ f₂ ≫ f₃)
    (U : Tw ≫ f₁' ≅ f₁ ≫ om) (κ₂ : (f₁' ≫ f₂') ≫ f₄ ≅ j ≫ j') (V : oa ≫ t₅ ≅ j' ≫ f₅)
    (W : n ≫ t₄ ≅ j ≫ oa) (κ₄ : (x ≫ i₅) ≫ hc ≅ t₄ ≫ t₅) (L : i₀ ≫ N₀ ≅ (Tw ≫ n) ≫ x)
    (h : 𝟙 (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ⊗≫ f₁ ◁ f₂ ◁ X.inv ⊗≫ κ₀.hom ▷ (hb ≫ hc) ⊗≫
        i₀ ◁ (μ.inv ▷ hc) ⊗≫ L.hom ▷ (i₅ ≫ hc) ⊗≫ (Tw ≫ n) ◁ κ₄.hom ⊗≫
        𝟙 (Tw ≫ n ≫ t₄ ≫ t₅) =
      𝟙 (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ⊗≫ (f₁ ◁ O₁.inv) ▷ (f₄ ≫ f₅) ⊗≫
        U.inv ▷ (f₂' ≫ f₄ ≫ f₅) ⊗≫ Tw ◁ (κ₂.hom ▷ f₅) ⊗≫ (Tw ≫ j) ◁ V.inv ⊗≫
        (Tw ◁ W.inv) ▷ t₅ ⊗≫ 𝟙 (Tw ≫ n ≫ t₄ ≫ t₅)) :
    ((α_ i₀ N₀ (i₅ ≫ hc)).hom ≫ i₀ ◁ ((α_ N₀ i₅ hc).inv ≫ μ.hom ▷ hc) ≫
      i₀ ◁ (α_ i₁ hb hc).hom ≫ (α_ i₀ i₁ (hb ≫ hc)).inv ≫ κ₀.inv ▷ (hb ≫ hc) ≫
      (α_ (f₁ ≫ f₂) g₀ (hb ≫ hc)).hom) ≫
    ((f₁ ≫ f₂) ◁ X.hom ≫ (α_ (f₁ ≫ f₂) f₃ (f₄ ≫ f₅)).inv ≫
      ((α_ f₁ f₂ f₃).hom ≫ f₁ ◁ O₁.inv ≫ (α_ f₁ om f₂').inv) ▷ (f₄ ≫ f₅) ≫
      (α_ (f₁ ≫ om) f₂' (f₄ ≫ f₅)).hom) ≫
    (U.inv ▷ (f₂' ≫ f₄ ≫ f₅) ≫ (α_ Tw f₁' (f₂' ≫ f₄ ≫ f₅)).hom ≫
      Tw ◁ ((α_ f₁' f₂' (f₄ ≫ f₅)).inv ≫ (α_ (f₁' ≫ f₂') f₄ f₅).inv ≫ κ₂.hom ▷ f₅ ≫
        (α_ j j' f₅).hom ≫ j ◁ V.inv)) ≫
    Tw ◁ ((α_ j oa t₅).inv ≫ W.inv ▷ t₅ ≫ (α_ n t₄ t₅).hom ≫
      n ◁ (κ₄.inv ≫ (α_ x i₅ hc).hom)) ≫
    (α_ Tw n (x ≫ i₅ ≫ hc)).inv ≫ (α_ (Tw ≫ n) x (i₅ ≫ hc)).inv = L.hom ▷ (i₅ ≫ hc) :=
  calc
    _ = 𝟙 _ ⊗≫ i₀ ◁ (μ.hom ▷ hc) ⊗≫ κ₀.inv ▷ (hb ≫ hc) ⊗≫ (f₁ ≫ f₂) ◁ X.hom ⊗≫
          (𝟙 (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅) ⊗≫ (f₁ ◁ O₁.inv) ▷ (f₄ ≫ f₅) ⊗≫
            U.inv ▷ (f₂' ≫ f₄ ≫ f₅) ⊗≫ Tw ◁ (κ₂.hom ▷ f₅) ⊗≫ (Tw ≫ j) ◁ V.inv ⊗≫
            (Tw ◁ W.inv) ▷ t₅ ⊗≫ 𝟙 (Tw ≫ n ≫ t₄ ≫ t₅)) ⊗≫
          (Tw ≫ n) ◁ κ₄.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ i₀ ◁ (μ.hom ▷ hc) ⊗≫ κ₀.inv ▷ (hb ≫ hc) ⊗≫
          (f₁ ≫ f₂) ◁ (X.hom ≫ X.inv) ⊗≫ κ₀.hom ▷ (hb ≫ hc) ⊗≫ i₀ ◁ (μ.inv ▷ hc) ⊗≫
          L.hom ▷ (i₅ ≫ hc) ⊗≫ (Tw ≫ n) ◁ (κ₄.hom ≫ κ₄.inv) ⊗≫ 𝟙 _ := by
      rw [← h]; bicategory
    _ = 𝟙 _ ⊗≫ i₀ ◁ (μ.hom ▷ hc) ⊗≫ (κ₀.inv ≫ κ₀.hom) ▷ (hb ≫ hc) ⊗≫
          i₀ ◁ (μ.inv ▷ hc) ⊗≫ L.hom ▷ (i₅ ≫ hc) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ i₀ ◁ ((μ.hom ≫ μ.inv) ▷ hc) ⊗≫ L.hom ▷ (i₅ ≫ hc) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

/-- The source square of the lift cell. -/
abbrev overLiftSource (β : Braiding MC.toTensorAssociator) (a b d : C) (m : M) :=
  (A.freePseudofunctor m).compOver (overJoin A a b d m) (overTwist A β (MC.tensorObj a b) d m)

/-- The target square of the lift cell. -/
abbrev overLiftTarget (β : Braiding MC.toTensorAssociator) (a b d : C) (m : M) :=
  (A.freePseudofunctor m).compOver
    ((A.freePseudofunctor m).compOver (overActBy a (overTwist A β b d m))
      (overTwistFirst A β a d b m))
    (overNested A d a b m)

/-- The hexagonator at `(a, b, d)` solved for the braiding at `(a ⊗ b, d)`. -/
def liftBase (a b d : C) :
    MC.assocInvApp a b d ≫ β.bApp (MC.tensorObj a b) d ⟶
      (MC.tensorHom (𝟙 a) (β.bApp b d) ≫
        ((MC.assocInvApp a d b ≫ MC.tensorHom (β.bApp a d) (𝟙 b)) ≫ MC.assocApp d a b)) ≫
          𝟙 (MC.tensorObj d (MC.tensorObj a b)) :=
  𝟙 _ ⊗≫ (MC.assocInvApp a b d ≫ β.bApp (MC.tensorObj a b) d) ◁
    (MC.assocCounitIso d a b).inv ⊗≫ (H.hexS a b d).hom ▷ MC.assocApp d a b ⊗≫ 𝟙 _

/-- **The mate lies over the hexagonator.** -/
theorem overCell_liftCell_base (a b d : C) (m : M)
    (ω : moduleActApp A β d (MC.tensorObj a b) m ≫ A.actHom (𝟙 d) (A.assocApp a b m) ≅
      A.assocApp a b (A.actObj d m) ≫
        A.actHom (𝟙 a) (moduleActApp A β d b m) ≫ moduleActApp A β d a (A.actObj b m))
    (hω : whiskerRightIso ω
        (actInvApp A d a (A.actObj b m) ≫ actInvApp A (MC.tensorObj d a) b m) =
      omegaPost A H d a b m) :
    (A.freePseudofunctor m).OverCell (overLiftSource A β a b d m) (overLiftTarget A β a b d m)
      (mateSquare (actByUnit A d a b m).symm (actCounit A a b (A.actObj d m)) ω.symm).hom
      (liftBase H a b d) := by
  have hX : Bicategory.IsEquivalence
      (𝟙 (MC.tensorObj d (MC.tensorObj a b)) ≫ MC.assocInvApp d a b) :=
    ⟨MC.assocApp d a b, ⟨(MC.assocCounitIso d a b).symm ≪≫ whiskerRightIso (λ_ _).symm _⟩,
      ⟨whiskerLeftIso _ (λ_ _) ≪≫ (MC.assocUnitIso d a b).symm⟩⟩
  let P := A.freePseudofunctor m
  let I {X Y : C} (g : X ⟶ Y) := idNat (P.map g)
  let TA := overActBy (A := A) a (overTwist A β b d m)
  let T := overTwistFirst A β a d b m
  let OM := actInvMidNat A a (β.bApp b d) m
  let OA := overActHom A (β.bApp a d) b m
  let Gc := I (MC.assocInvApp d a b)
  let g₅ := I (MC.tensorHom (β.bApp a d) (𝟙 b))
  let αab := I (MC.assocInvApp a b d)
  let αdb := I (MC.assocInvApp a d b)
  let g₃ := I (MC.tensorHom (𝟙 a) (β.bApp b d))
  let Gb := I (β.bApp (MC.tensorObj a b) d)
  let E₀ := endOver P (actInvApp A (MC.tensorObj a b) d m)
  let E₁ := endOver P (actInvApp A a (MC.tensorObj b d) m)
  let E₂ := endOver P (actInvApp A a (MC.tensorObj d b) m)
  let E₃ := endOver P (actInvApp A (MC.tensorObj a d) b m)
  let E₄ := endOver P (actInvApp A (MC.tensorObj d a) b m)
  let E₅ := endOver P (actInvApp A d (MC.tensorObj a b) m)
  let J₀ := overJoin A a b d m
  let J₃ := overJoin A a d b m
  let J₄ := overJoin A d a b m
  let N₀ := overNested A a b d m
  let N₂ := overNested A a d b m
  let N₄ := overNested A d a b m
  -- the commutation past `a ⊗ b` and the join of three
  have k₁ : P.OverCell
      (P.compOver (overLiftSource A β a b d m) (P.compOver E₅ Gc))
      (P.compOver (P.compOver N₀ E₁) (P.compOver αab (P.compOver Gb Gc))) _ _ :=
    (Pseudofunctor.OverCell.associator_hom (F := P) J₀ (overTwist A β (MC.tensorObj a b) d m)
      (P.compOver E₅ Gc)).comp <|
    (((Pseudofunctor.OverCell.associator_inv (F := P) (overTwist A β (MC.tensorObj a b) d m)
      E₅ Gc).comp
      ((overCell_commuteJoin_base (β := β) A (MC.tensorObj a b) d m).whiskerRight
        Gc)).whiskerLeft (F := P) J₀).comp <|
    ((Pseudofunctor.OverCell.associator_hom (F := P) E₀ Gb Gc).whiskerLeft (F := P) J₀).comp <|
    (Pseudofunctor.OverCell.associator_inv (F := P) J₀ E₀ (P.compOver Gb Gc)).comp <|
    ((Pseudofunctor.OverCell.inv (t := actConj A a b d m)
        (s := whiskerRightIso (λ_ _) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm)
        (overCell_conjCore (F := P) (actConj A a b d m))).whiskerRight
      (P.compOver Gb Gc)).comp
    (Pseudofunctor.OverCell.associator_hom (F := P) (P.compOver N₀ E₁) αab (P.compOver Gb Gc))
  -- the hexagonator
  have k₂ : P.OverCell
      (P.compOver (P.compOver N₀ E₁) (P.compOver αab (P.compOver Gb Gc)))
      (P.compOver (P.compOver N₀ OM) (P.compOver E₂ (P.compOver αdb g₅))) _ _ :=
    ((overCell_mapIso3_base (F := P) (H.hexS a b d)).whiskerLeft
      (F := P) (P.compOver N₀ E₁)).comp <|
    (Pseudofunctor.OverCell.associator_inv (F := P) (P.compOver N₀ E₁) g₃
      (P.compOver αdb g₅)).comp <|
    (((Pseudofunctor.OverCell.associator_hom (F := P) N₀ E₁ g₃).comp
      (((Pseudofunctor.OverCell.inv (t := actInvMidNat A a (β.bApp b d) m)
        (s := ρ_ _ ≪≫ (λ_ _).symm)
        (overCell_square (F := P) OM)).whiskerLeft (F := P) N₀).comp
      (Pseudofunctor.OverCell.associator_inv (F := P) N₀ OM E₂))).whiskerRight
        (P.compOver αdb g₅)).comp
    (Pseudofunctor.OverCell.associator_hom (F := P) (P.compOver N₀ OM) E₂ (P.compOver αdb g₅))
  -- the commutation under `a` and the join
  have k₃ : P.OverCell
      (P.compOver (P.compOver N₀ OM) (P.compOver E₂ (P.compOver αdb g₅)))
      (P.compOver TA (P.compOver J₃ (P.compOver OA E₄))) _ _ :=
    ((Pseudofunctor.OverCell.inv (t := actCommuteJoin A β a b d m)
        (s := ρ_ _ ≪≫ (λ_ _).symm)
        (overCell_actCommuteJoin_base A b a d m)).whiskerRight
      (P.compOver E₂ (P.compOver αdb g₅))).comp <|
    (Pseudofunctor.OverCell.associator_hom (F := P) TA N₂
      (P.compOver E₂ (P.compOver αdb g₅))).comp <|
    (((Pseudofunctor.OverCell.associator_inv (F := P) N₂ E₂ (P.compOver αdb g₅)).comp <|
      (Pseudofunctor.OverCell.associator_inv (F := P) (P.compOver N₂ E₂) αdb g₅).comp <|
      ((overCell_conjCore (F := P) (actConj A a d b m)).whiskerRight g₅).comp <|
      (Pseudofunctor.OverCell.associator_hom (F := P) J₃ E₃ g₅).comp
      ((Pseudofunctor.OverCell.inv (t := actInvIdNat A (β.bApp a d) b m)
        (s := ρ_ _ ≪≫ (λ_ _).symm)
        (overCell_square (F := P) OA)).whiskerLeft (F := P) J₃)).whiskerLeft
          (F := P) TA)
  -- the commutation of the outer two and the last join
  have k₄ : P.OverCell
      (P.compOver TA (P.compOver J₃ (P.compOver OA E₄)))
      (P.compOver (overLiftTarget A β a b d m) (P.compOver E₅ Gc)) _ _ :=
    (((Pseudofunctor.OverCell.associator_inv (F := P) J₃ OA E₄).comp <|
      ((Pseudofunctor.OverCell.inv (t := commuteJoin A β a d (A.actObj b m))
        (s := α_ _ _ _ ≪≫ whiskerLeftIso _ (MC.assocUnitIso d a b).symm ≪≫ ρ_ _)
        (overCell_commuteJoin_first A a d b m)).whiskerRight E₄).comp <|
      (Pseudofunctor.OverCell.associator_hom (F := P) T J₄ E₄).comp
      (((Pseudofunctor.OverCell.inv (t := actConj A d a b m)
        (s := whiskerRightIso (λ_ _) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm)
        (overCell_conjCore (F := P) (actConj A d a b m))).comp
          (Pseudofunctor.OverCell.associator_hom (F := P) N₄ E₅ Gc)).whiskerLeft
            (F := P) T)).whiskerLeft
            (F := P) TA).comp <|
    (Pseudofunctor.OverCell.associator_inv (F := P) TA T (P.compOver N₄ (P.compOver E₅ Gc))).comp
    (Pseudofunctor.OverCell.associator_inv (F := P) (P.compOver TA T) N₄ (P.compOver E₅ Gc))
  refine Pseudofunctor.OverCell.of_whiskerRight (F := P) (nx' := P.compOver E₅ Gc) hX ?_
  refine LegsComm.of_eq (k₁.comp (k₂.comp (k₃.comp k₄))) ?_ (congrArg P.map₂ ?_)
  · exact core_liftOver (commuteJoin A β (MC.tensorObj a b) d m) (actConj A a b d m)
      (actHexS A H a b d m) (actInvMidNat A a (β.bApp b d) m) (actCommuteJoin A β a b d m)
      (actConj A a d b m) (actInvIdNat A (β.bApp a d) b m) (commuteJoin A β a d (A.actObj b m))
      (actConj A d a b m)
      (mateSquare (actByUnit A d a b m).symm (actCounit A a b (A.actObj d m)) ω.symm)
      (mateSquare_hexagon A H a b d m ω hω)
  · simp only [liftBase, Iso.symm_inv, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Category.assoc]
    symm
    calc
      _ = 𝟙 _ ⊗≫ ((MC.assocInvApp a b d ≫ β.bApp (MC.tensorObj a b) d) ◁
              (MC.assocCounitIso d a b).inv ≫
            (𝟙 _ ⊗≫ (H.hexS a b d).hom ▷ MC.assocApp d a b ⊗≫
              𝟙 (MC.tensorHom (𝟙 a) (β.bApp b d) ≫ MC.assocInvApp a d b ≫
                MC.tensorHom (β.bApp a d) (𝟙 b) ≫ MC.assocApp d a b))) ▷
            MC.assocInvApp d a b ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (MC.assocInvApp a b d ≫ β.bApp (MC.tensorObj a b) d) ◁
            ((MC.assocCounitIso d a b).inv ▷ MC.assocInvApp d a b) ⊗≫
            ((H.hexS a b d).hom ▷ (MC.assocApp d a b ≫ MC.assocInvApp d a b) ≫
              (MC.tensorHom (𝟙 a) (β.bApp b d) ≫ MC.assocInvApp a d b ≫
                MC.tensorHom (β.bApp a d) (𝟙 b)) ◁ ((MC.assocUnitIso d a b).inv ≫
                  (MC.assocUnitIso d a b).hom)) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ (MC.assocInvApp a b d ≫ β.bApp (MC.tensorObj a b) d) ◁
            ((MC.assocCounitIso d a b).inv ▷ MC.assocInvApp d a b ⊗≫
              MC.assocInvApp d a b ◁ (MC.assocUnitIso d a b).inv) ⊗≫
            (H.hexS a b d).hom ⊗≫
            (MC.tensorHom (𝟙 a) (β.bApp b d) ≫ MC.assocInvApp a d b ≫
              MC.tensorHom (β.bApp a d) (𝟙 b)) ◁ (MC.assocUnitIso d a b).hom ⊗≫ 𝟙 _ := by
        rw [whiskerLeft_comp, ← Category.assoc, ← whisker_exchange]; bicategory
      _ = _ := by
        rw [show (MC.assocCounitIso d a b).inv ▷ MC.assocInvApp d a b ⊗≫
            MC.assocInvApp d a b ◁ (MC.assocUnitIso d a b).inv =
              𝟙 (𝟙 _ ≫ MC.assocInvApp d a b) ⊗≫ 𝟙 (MC.assocInvApp d a b ≫ 𝟙 _) from ?_]
        · bicategory
        · refine Eq.trans ?_ ((MC.assocInvAdjunction d a b).left_triangle.trans ?_)
          · rfl
          · bicategory

end FarTopology.Fusion

end
