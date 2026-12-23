/-
The hypotheses of the equation of two successive braidings with one, at associators.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairBraidComparison
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairPostOpen
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairShuffle

/-!
# The cells of the equation of two successive braidings with one

* `FarTopology.Fusion.core_mapSplit`: the image of a split cell.
* `FarTopology.Fusion.pairSplit_image`: the action on the split braiding.
* `FarTopology.Fusion.pairMate_cancel`, `FarTopology.Fusion.pairJoinMate`,
  `FarTopology.Fusion.pairJoinSquare`: the left mate, the join and the inverse join at four
  objects.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

section Plain

variable {C D : Type*} [Bicategory C] [Bicategory D]

/-- The image of a split cell, with the cells of the split inverted before it. -/
theorem core_mapSplit (G : C ⥤ᵖ D) {o o' n₁ n₂ p q : C} {P : o ⟶ o'} {A : o' ⟶ o} {g : o' ⟶ n₁}
    {a : n₁ ⟶ n₂} {h : n₂ ⟶ p} {b : o ⟶ q} {J : q ⟶ p} {Pc : p ⟶ q} (κ : P ≫ A ≅ 𝟙 o)
    (u : 𝟙 q ≅ J ≫ Pc) (R : A ≫ b ≫ J ≅ g ≫ a ≫ h) (e : b ≅ ((P ≫ g ≫ a) ≫ h) ≫ Pc)
    (he : e.inv = 𝟙 (((P ≫ g ≫ a) ≫ h) ≫ Pc) ⊗≫ (P ◁ R.inv) ▷ Pc ⊗≫
      P ◁ A ◁ b ◁ u.inv ⊗≫ κ.hom ▷ b ⊗≫ 𝟙 b) :
    𝟙 ((G.map P ≫ G.map g ≫ G.map a ≫ G.map h) ≫ G.map Pc) ⊗≫
        (G.map P ◁ (mapIso3 G R).inv) ▷ G.map Pc ⊗≫
        (G.map P ≫ G.map A ≫ G.map b) ◁ (G.mapUnitIso u).inv ⊗≫
        (G.mapCounitIso κ).hom ▷ G.map b ⊗≫ G.map₂ e.hom =
      𝟙 ((G.map P ≫ G.map g ≫ G.map a ≫ G.map h) ≫ G.map Pc) ⊗≫
        ((G.mapComp₃ P g a).inv ▷ G.map h ≫ (G.mapComp (P ≫ g ≫ a) h).inv) ▷ G.map Pc ⊗≫
        (G.mapComp ((P ≫ g ≫ a) ≫ h) Pc).inv := by
  have hinv : 𝟙 ((G.map P ≫ G.map g ≫ G.map a ≫ G.map h) ≫ G.map Pc) ⊗≫
        ((G.mapComp₃ P g a).inv ▷ G.map h ≫ (G.mapComp (P ≫ g ≫ a) h).inv) ▷ G.map Pc ⊗≫
        (G.mapComp ((P ≫ g ≫ a) ≫ h) Pc).inv ≫ G.map₂ e.inv =
      𝟙 ((G.map P ≫ G.map g ≫ G.map a ≫ G.map h) ≫ G.map Pc) ⊗≫
        (G.map P ◁ (mapIso3 G R).inv) ▷ G.map Pc ⊗≫
        (G.map P ≫ G.map A ≫ G.map b) ◁ (G.mapUnitIso u).inv ⊗≫
        (G.mapCounitIso κ).hom ▷ G.map b ⊗≫ 𝟙 (G.map b) := by
    rw [he]
    simp [bicategoricalComp, mapIso3, Pseudofunctor.mapUnitIso, Pseudofunctor.mapCounitIso,
      Pseudofunctor.mapComp₃, Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
      Pseudofunctor.map₂_associator, Pseudofunctor.map₂_left_unitor,
      Pseudofunctor.map₂_right_unitor, SymBicatComp.core_map₂_associator_inv]
    rw [← whisker_exchange_assoc]
    simp
    rw [← Bicategory.whiskerLeft_comp_assoc (G.map P) ((G.mapComp A b).inv ▷ G.map (𝟙 q)),
      ← whisker_exchange]
    simp
    bicategory
  calc
    _ = (𝟙 ((G.map P ≫ G.map g ≫ G.map a ≫ G.map h) ≫ G.map Pc) ⊗≫
        (G.map P ◁ (mapIso3 G R).inv) ▷ G.map Pc ⊗≫
        (G.map P ≫ G.map A ≫ G.map b) ◁ (G.mapUnitIso u).inv ⊗≫
        (G.mapCounitIso κ).hom ▷ G.map b ⊗≫ 𝟙 (G.map b)) ⊗≫ G.map₂ e.hom := by bicategory
    _ = 𝟙 _ ⊗≫ ((G.mapComp₃ P g a).inv ▷ G.map h ≫ (G.mapComp (P ≫ g ≫ a) h).inv) ▷
          G.map Pc ⊗≫ (G.mapComp ((P ≫ g ≫ a) ≫ h) Pc).inv ≫ G.map₂ (e.inv ≫ e.hom) := by
      rw [← hinv, PrelaxFunctor.map₂_comp]; bicategory
    _ = _ := by rw [Iso.inv_hom_id, PrelaxFunctor.map₂_id]; bicategory

/-- The image of an adjunction is given by the images of its unit and counit. -/
theorem core_appendLeg_map (G : C ⥤ᵖ D) {a b c d a' e : C} {p : a ⟶ b} {f : b ⟶ c} {q : c ⟶ d}
    {l : d ⟶ c} {t : a ⟶ a'} {u₁ : a' ⟶ e} {u₂ : e ⟶ d} (η : 𝟙 d ≅ l ≫ q) (ε : q ≫ l ≅ 𝟙 c)
    (adj : Bicategory.Adjunction l q) (hu : adj.unit = η.hom) (hc : adj.counit = ε.hom)
    (h : p ≫ f ≫ q ≅ t ≫ u₁ ≫ u₂) :
    (appendLeg (G.mapCounitIso ε) (mapIso3 G h)).hom ▷ G.map q ⊗≫
        (G.map t ≫ G.map u₁ ≫ G.map u₂) ◁ (G.mapUnitIso η).inv ⊗≫
        𝟙 (G.map t ≫ G.map u₁ ≫ G.map u₂) =
      𝟙 ((G.map p ≫ G.map f) ≫ G.map q) ⊗≫ (mapIso3 G h).hom :=
  appendLeg_whiskerRight (G.mapUnitIso η) (G.mapCounitIso ε) (G.mapAdjunction adj)
    (by simp [Pseudofunctor.mapAdjunction, Pseudofunctor.mapUnitIso, hu])
    (by simp [Pseudofunctor.mapAdjunction, Pseudofunctor.mapCounitIso, hc]) (mapIso3 G h)

/-- The inverse image of an inverted counit is the image of the counit. -/
theorem core_mapCounit_symm (G : C ⥤ᵖ D) {a b : C} {l : a ⟶ b} {r : b ⟶ a} (ε : r ≫ l ≅ 𝟙 b) :
    (G.mapUnitIso ε.symm).inv = (G.mapCounitIso ε).hom := by
  exact Category.assoc _ _ _

end Plain

section Module

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  (A : ModuleTwoCategory MC M) {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

/-- The comparison of two successive actions after an equivalence, in open cells. -/
theorem pairComparison_opened (c x y : C) (m : M) :
    let ic := actInvApp A c x (A.actObj y m)
    let bx := A.actHom (β.bApp c x) (𝟙 (A.actObj y m))
    let ax := A.assocApp x c (A.actObj y m)
    let Gy := A.actHom (𝟙 x) (moduleActApp A β y c m)
    let Qc := A.actHom (𝟙 x) (actInvApp A c y m)
    let g₅ := A.actHom (𝟙 x) (A.actHom (β.bApp c y) (𝟙 m))
    let ay := A.actHom (𝟙 x) (A.assocApp y c m)
    let j' := actInvApp A x y (A.actObj c m)
    let jP := actInvApp A (MC.tensorObj x y) c m
    let aP := A.actHom (MC.assocApp x y c) (𝟙 m)
    let r₉ := actInvApp A x (MC.tensorObj y c) m
    let F₄ := A.actHom (MC.assocApp x c y) (𝟙 m)
    let F₅ := A.actHom (MC.tensorHom (𝟙 x) (β.bApp c y)) (𝟙 m)
    let a₀ := A.actHom (MC.assocApp c x y) (𝟙 m)
    let bG := A.actHom (β.bApp c (MC.tensorObj x y)) (𝟙 m)
    let Pc := A.actHom (𝟙 c) (actInvApp A x y m)
    let ru := actInvApp A c (MC.tensorObj x y) m
    let aT := A.assocApp (MC.tensorObj x y) c m
    let i₆ := actInvApp A (MC.tensorObj x c) y m
    let i₇ := actInvApp A (MC.tensorObj c x) y m
    let cmp : ((ic ≫ bx ≫ ax) ≫ Gy) ≫ j' ⟶ Pc ≫ ru ≫ bG ≫ aT :=
      (pairComparison A H c x y m).hom
    cmp ▷ (jP ≫ aP) =
      𝟙 ((((ic ≫ bx ≫ ax) ≫ Gy) ≫ j') ≫ jP ≫ aP) ⊗≫
        ((ic ≫ bx ≫ ax) ◁ (actBySplit A β x y c m).hom) ▷ (j' ≫ jP ≫ aP) ⊗≫
        (ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ◁ (joinCell A x y c m).hom ⊗≫
        ((ic ≫ bx ≫ ax ≫ Qc ≫ g₅) ◁ (actByUnit A x y c m).hom) ▷ r₉ ⊗≫
        (ic ≫ bx ≫ ax ≫ Qc) ◁ (actInvMidNat A x (β.bApp c y) m).hom ⊗≫
        ((ic ≫ bx ≫ ax) ◁ (joinCell A x c y m).inv) ▷ F₅ ⊗≫
        ((ic ≫ bx) ◁ (actCancel A x c (A.actObj y m)).hom) ▷ (i₆ ≫ F₄ ≫ F₅) ⊗≫
        (ic ◁ (actInvIdNat A (β.bApp c x) y m).hom) ▷ (F₄ ≫ F₅) ⊗≫
        (ic ≫ i₇) ◁ (actHexR A H c x y m).inv ⊗≫
        (actConj A c x y m).inv ▷ (a₀ ≫ bG ≫ aP) ⊗≫
        ((Pc ≫ ru) ◁ (actCancelMapInv A c x y m).hom) ▷ (bG ≫ aP) ⊗≫
        ((Pc ≫ ru ≫ bG) ◁ (actCancel A (MC.tensorObj x y) c m).inv) ▷ aP ⊗≫
        𝟙 ((Pc ≫ ru ≫ bG ≫ aT) ≫ jP ≫ aP) := by
  intro ic bx ax Gy Qc g₅ ay j' jP aP r₉ F₄ F₅ a₀ bG Pc ru aT i₆ i₇ cmp
  refine (congrArg Iso.hom (pairComparison_whiskerRight A H c x y m)).trans ?_
  refine (pairPost_opened A H c x y m).trans ?_
  simp only [openApp, Iso.refl_hom, Iso.refl_inv, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  dsimp only [ic, bx, ax, Gy, Qc, g₅, ay, j', jP, aP, r₉, F₄, F₅, a₀, bG, Pc, ru, aT, i₆, i₇,
    moduleActApp]
  bicategory

end Module

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  {β : Braiding MB.toTensorAssociator} (H : Hexagonators β) (c m x y : B)

/-- The braiding with `x ⊗ y` split, with its cells inverted. -/
theorem braidSplit_inv :
    (braidSplit H x y m).inv =
      𝟙 (((MB.assocInvApp m x y ≫ MB.tensorHom (β.bApp m x) (𝟙 y) ≫ MB.assocApp x m y) ≫
          MB.tensorHom (𝟙 x) (β.bApp m y)) ≫ MB.assocInvApp x y m) ⊗≫
        (MB.assocInvApp m x y ◁ (H.hexR m x y).inv) ▷ MB.assocInvApp x y m ⊗≫
        MB.assocInvApp m x y ◁ MB.assocApp m x y ◁ β.bApp m (MB.tensorObj x y) ◁
          (MB.assocUnitIso x y m).inv ⊗≫
        (MB.assocCounitIso m x y).hom ▷ β.bApp m (MB.tensorObj x y) ⊗≫
        𝟙 (β.bApp m (MB.tensorObj x y)) := by
  simp only [braidSplit, hexSplit, pairBraidApp, actApp, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- **The action on the split braiding.** -/
theorem pairSplit_image :
    let P := MB.tensorHom (𝟙 c) (MB.assocInvApp m x y)
    let g := MB.tensorHom (𝟙 c) (MB.tensorHom (β.bApp m x) (𝟙 y))
    let a₆ := MB.tensorHom (𝟙 c) (MB.assocApp x m y)
    let g' := MB.tensorHom (𝟙 c) (MB.tensorHom (𝟙 x) (β.bApp m y))
    let A₆ := MB.tensorHom (𝟙 c) (MB.assocApp m x y)
    let Bm := MB.tensorHom (𝟙 c) (β.bApp m (MB.tensorObj x y))
    let Pc := MB.tensorHom (𝟙 c) (MB.assocInvApp x y m)
    let d : Bm ⟶ MB.tensorHom (𝟙 c) (pairBraidApp β x y m ≫ MB.assocInvApp x y m) :=
      ((regular MB).actHomIso (Iso.refl (𝟙 c)) (braidSplit H x y m)).hom
    let mg : MB.tensorHom (𝟙 c) (pairBraidApp β x y m) ≫ Pc ⟶
        MB.tensorHom (𝟙 c) (pairBraidApp β x y m ≫ MB.assocInvApp x y m) :=
      ((regular MB).mergeRight c (pairBraidApp β x y m) (MB.assocInvApp x y m)).hom
    let J₂ := MB.tensorHom (𝟙 c) (MB.assocApp x y m)
    let Ri : g ≫ a₆ ≫ g' ⟶ A₆ ≫ Bm ≫ J₂ :=
      (mapIso3 ((regular MB).actBy c) (H.hexR m x y)).inv
    let τ : (P ≫ g ≫ a₆) ≫ g' ⟶ MB.tensorHom (𝟙 c) (pairBraidApp β x y m) :=
      pairBraidMerge β c m x y
    𝟙 ((P ≫ g ≫ a₆ ≫ g') ≫ Pc) ⊗≫ (P ◁ Ri) ▷ Pc ⊗≫
        (P ≫ A₆ ≫ Bm) ◁ (MB.whiskerTensorLeft c (MB.assocUnitIso x y m)).inv ⊗≫
        (MB.whiskerTensorLeft c (MB.assocCounitIso m x y).symm).inv ▷ Bm ⊗≫ d =
      𝟙 ((P ≫ g ≫ a₆ ≫ g') ≫ Pc) ⊗≫ τ ▷ Pc ⊗≫ mg := by
  intro P g a₆ g' A₆ Bm Pc d mg J₂ Ri τ
  let G := (regular MB).actBy c
  have h := core_mapSplit G (MB.assocCounitIso m x y) (MB.assocUnitIso x y m) (H.hexR m x y)
    (b := β.bApp m (MB.tensorObj x y)) (P := MB.assocInvApp m x y)
    (g := MB.tensorHom (β.bApp m x) (𝟙 y)) (a := MB.assocApp x m y)
    (h := MB.tensorHom (𝟙 x) (β.bApp m y)) (braidSplit H x y m) (braidSplit_inv H m x y)
  have hε : (MB.whiskerTensorLeft c (MB.assocCounitIso m x y).symm).inv =
      (G.mapCounitIso (MB.assocCounitIso m x y)).hom := by
    rw [whiskerTensorLeft_eq]
    exact core_mapCounit_symm G _
  have hm₁ : ∀ {p q r : B} (f : p ⟶ q) (f' : q ⟶ r),
      ((regular MB).mergeRight c f f').hom = (G.mapComp f f').inv := fun f f' =>
    congrArg Iso.hom ((regular MB).actBy_mapComp c f f') |>.symm
  rw [hε, whiskerTensorLeft_eq]
  dsimp only [τ, mg, pairBraidMerge]
  rw [hm₁, hm₁]
  exact h

/-- **The left mate after the conjugate is a cancellation.** -/
theorem pairMate_cancel :
    let i := MB.assocInvApp c m (MB.tensorObj x y)
    let i₁ := MB.assocInvApp (MB.tensorObj c m) x y
    let a₁ := MB.assocApp (MB.tensorObj c m) x y
    let P := MB.tensorHom (𝟙 c) (MB.assocInvApp m x y)
    let r := MB.assocInvApp c (MB.tensorObj m x) y
    let A₆ := MB.tensorHom (𝟙 c) (MB.assocApp m x y)
    𝟙 ((i ≫ i₁) ≫ a₁) ⊗≫ (MB.pentagonator.conjApp c m x y).inv ▷ a₁ ⊗≫
        (P ≫ r) ◁ MB.pentagonator.leftMate c m x y ⊗≫
        (P ◁ (MB.assocCounitIso c (MB.tensorObj m x) y).hom) ▷ (A₆ ≫ i) ⊗≫
        (MB.whiskerTensorLeft c (MB.assocCounitIso m x y).symm).inv ▷ i ⊗≫ 𝟙 i =
      𝟙 ((i ≫ i₁) ≫ a₁) ⊗≫ i ◁ (MB.assocCounitIso (MB.tensorObj c m) x y).hom ⊗≫ 𝟙 i := by
  intro i i₁ a₁ P r A₆
  have h := leftMate_conjApp MB.pentagonator c m x y
  let C₁ := MB.pentagonator.conjApp c m x y
  let K := (MB.assocCounitIso (MB.tensorObj c m) x y).hom
  calc
    _ = 𝟙 _ ⊗≫ C₁.inv ▷ a₁ ⊗≫
        (𝟙 _ ⊗≫ (P ≫ r) ◁ MB.pentagonator.leftMate c m x y ⊗≫
          (P ◁ (MB.assocCounitIso c (MB.tensorObj m x) y).hom) ▷ (A₆ ≫ i) ⊗≫
          (MB.whiskerTensorLeft c (MB.assocCounitIso m x y).symm).inv ▷ i ⊗≫ 𝟙 i) ⊗≫ 𝟙 _ := by
      dsimp only [C₁]; bicategory
    _ = 𝟙 _ ⊗≫ C₁.inv ▷ a₁ ⊗≫ (C₁.hom ▷ a₁ ⊗≫ i ◁ K ⊗≫ 𝟙 i) ⊗≫ 𝟙 _ :=
      congrArg (fun z => 𝟙 _ ⊗≫ C₁.inv ▷ a₁ ⊗≫ z ⊗≫ 𝟙 _) h.symm
    _ = 𝟙 _ ⊗≫ (C₁.inv ≫ C₁.hom) ▷ a₁ ⊗≫ i ◁ K ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- **A unit followed by the join is the right mate.** -/
theorem pairJoinMate :
    let a₂ := MB.assocApp x y (MB.tensorObj c m)
    let j' := MB.assocInvApp x y (MB.tensorObj c m)
    let jP := MB.assocInvApp (MB.tensorObj x y) c m
    let aP := MB.tensorHom (MB.assocApp x y c) (𝟙 m)
    let r₉ := MB.assocInvApp x (MB.tensorObj y c) m
    let J : j' ≫ jP ≫ aP ≅ MB.tensorHom (𝟙 x) (MB.assocInvApp y c m) ≫ r₉ :=
      joinCell (regular MB) x y c m
    𝟙 (a₂ ≫ j' ≫ jP ≫ aP) ⊗≫ a₂ ◁ J.hom ⊗≫
        MB.pentagonator.rightMate x y c m ▷ r₉ ⊗≫
        (jP ≫ aP) ◁ (MB.assocUnitIso x (MB.tensorObj y c) m).inv ⊗≫ 𝟙 (jP ≫ aP) =
      𝟙 (a₂ ≫ j' ≫ jP ≫ aP) ⊗≫
        (MB.assocUnitIso x y (MB.tensorObj c m)).inv ▷ (jP ≫ aP) ⊗≫ 𝟙 (jP ≫ aP) := by
  intro a₂ j' jP aP r₉ J
  let Rx := MB.tensorHom (𝟙 x) (MB.assocInvApp y c m)
  let a₉ := MB.assocApp x (MB.tensorObj y c) m
  let RM : a₂ ≫ Rx ⟶ jP ≫ aP ≫ a₉ := MB.pentagonator.rightMate x y c m
  let η₉ := MB.assocUnitIso x (MB.tensorObj y c) m
  let K := MB.assocCounitIso x y (MB.tensorObj c m)
  let Z : (a₂ ≫ Rx) ≫ r₉ ⟶ jP ≫ aP := RM ▷ r₉ ⊗≫ (jP ≫ aP) ◁ η₉.inv ⊗≫ 𝟙 (jP ≫ aP)
  have hJ : J.inv = 𝟙 (Rx ≫ r₉) ⊗≫ K.inv ▷ (Rx ≫ r₉) ⊗≫ j' ◁ Z ⊗≫ 𝟙 (j' ≫ jP ≫ aP) := by
    refine (joinCell_inv (MB := MB) x y c m).trans ?_
    dsimp only [Z, RM, η₉, K, Rx, a₂, j', jP, aP, r₉, a₉]
    bicategory
  have h := core_joinMate (MB.assocUnitIso x y (MB.tensorObj c m)) K
    (MB.assocAdjunction x y (MB.tensorObj c m)).left_triangle J Z hJ
  refine Eq.trans ?_ (h.trans ?_) <;> dsimp only [Z, RM, η₉, K, J, Rx, a₂, j', jP, aP, r₉, a₉] <;>
    bicategory

/-- The counit inverted after an inverse associator is the unit. -/
theorem pairEnd_triangle :
    (MB.assocCounitIso x y m).inv ▷ MB.assocInvApp x y m ⊗≫
        𝟙 (MB.assocInvApp x y m ≫ MB.assocApp x y m ≫ MB.assocInvApp x y m) =
      𝟙 (𝟙 _ ≫ MB.assocInvApp x y m) ⊗≫
        MB.assocInvApp x y m ◁ (MB.assocUnitIso x y m).hom ⊗≫
        𝟙 (MB.assocInvApp x y m ≫ MB.assocApp x y m ≫ MB.assocInvApp x y m) := by
  let k := MB.assocCounitIso x y m
  let u := MB.assocUnitIso x y m
  let j := MB.assocInvApp x y m
  have h : j ◁ u.hom ⊗≫ k.hom ▷ j = (ρ_ j).hom ≫ (λ_ j).inv :=
    (MB.assocAdjunction x y m).right_triangle
  calc
    _ = 𝟙 _ ⊗≫ ((ρ_ j).hom ≫ (λ_ j).inv) ⊗≫ k.inv ▷ j ⊗≫ 𝟙 _ := by
      dsimp only [k, j]; bicategory
    _ = 𝟙 _ ⊗≫ (j ◁ u.hom ⊗≫ k.hom ▷ j) ⊗≫ k.inv ▷ j ⊗≫ 𝟙 _ := by rw [← h]
    _ = 𝟙 _ ⊗≫ j ◁ u.hom ⊗≫ (k.hom ≫ k.inv) ▷ j ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; dsimp only [k, u, j]; bicategory

/-- **The inverse join after an associator is the right mate with the square.** -/
theorem pairJoinSquare :
    let ax := MB.assocApp x c (MB.tensorObj y m)
    let Qc := MB.tensorHom (𝟙 x) (MB.assocInvApp c y m)
    let g₅ := MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 m))
    let r₉ := MB.assocInvApp x (MB.tensorObj y c) m
    let i₆ := MB.assocInvApp (MB.tensorObj x c) y m
    let F₄ := MB.tensorHom (MB.assocApp x c y) (𝟙 m)
    let F₅ := MB.tensorHom (MB.tensorHom (𝟙 x) (β.bApp c y)) (𝟙 m)
    let Z : g₅ ≫ r₉ ⟶ MB.assocInvApp x (MB.tensorObj c y) m ≫ F₅ :=
      (actInvMidNat (regular MB) x (β.bApp c y) m).hom
    let Ji : Qc ≫ MB.assocInvApp x (MB.tensorObj c y) m ⟶
        MB.assocInvApp x c (MB.tensorObj y m) ≫ i₆ ≫ F₄ :=
      (joinCell (regular MB) x c y m).inv
    let εx : ax ≫ MB.assocInvApp x c (MB.tensorObj y m) ⟶ 𝟙 _ :=
      (actCancel (regular MB) x c (MB.tensorObj y m)).hom
    𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ (ax ≫ Qc) ◁ Z ⊗≫ ax ◁ Ji ▷ F₅ ⊗≫
        εx ▷ (i₆ ≫ F₄ ≫ F₅) ⊗≫ 𝟙 (i₆ ≫ F₄ ≫ F₅) =
      𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ MB.pentagonator.rightMate x c y m ▷ (g₅ ≫ r₉) ⊗≫
        (i₆ ≫ F₄) ◁ (MB.assocNat (𝟙 x) (β.bApp c y) (𝟙 m)).inv ▷ r₉ ⊗≫
        (i₆ ≫ F₄ ≫ F₅) ◁ (MB.assocUnitIso x (MB.tensorObj y c) m).inv ⊗≫
        𝟙 (i₆ ≫ F₄ ≫ F₅) := by
  intro ax Qc g₅ r₉ i₆ F₄ F₅ Z Ji εx
  let Z' : g₅ ≫ r₉ ≅ MB.assocInvApp x (MB.tensorObj c y) m ≫ F₅ :=
    actInvMidNat (regular MB) x (β.bApp c y) m
  have h₉ := squareUnit_braidMiddle (β := β) x c y m
  have hJi : Ji = _ := joinCell_inv (MB := MB) x c y m
  have h := core_joinSplit (g₅ := g₅) (r₉ := r₉) (i₆ := i₆) (F₄ := F₄)
    (MB.assocUnitIso x c (MB.tensorObj y m)) (MB.assocCounitIso x c (MB.tensorObj y m))
    (MB.assocAdjunction x c (MB.tensorObj y m)).left_triangle
    (MB.assocUnitIso x (MB.tensorObj c y) m) (MB.assocUnitIso x (MB.tensorObj y c) m)
    (MB.assocNat (𝟙 x) (β.bApp c y) (𝟙 m)) Z' h₉ (MB.pentagonator.rightMate x c y m)
  rw [hJi]
  exact h

end FarTopology.Fusion

end
