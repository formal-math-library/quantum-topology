/-
The mate of the associativity cell of alpha induction as part of the shuffle.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.EvalShuffle
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairCells
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.SecondRegular
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaClosed
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Assoc

/-!
# The mate of the associativity cell as part of the shuffle

On the regular module the mate of the associativity cell of alpha induction at `x`, read through
the three factors of the commutation, is the first part of the shuffle equation at
`(c, m, x, y)`.

* `FarTopology.Fusion.mate_eq_evalShuffle`: the equation.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

/-- A mate read through the factors of its ends is fixed by the equation of the mate. -/
theorem core_mate_unique {B : Type*} [Bicategory B] {o o₁ p q v w w' : B} {i : o ⟶ o₁}
    {N₁ N₁' : o₁ ⟶ p} {Nh S : o ⟶ v} {N N' : v ⟶ q} {Px : q ⟶ p} {j : p ⟶ w'} {Gi : w' ⟶ w}
    {W : q ⟶ w} {F : o ⟶ w} {X : v ⟶ w} {k' : w ⟶ p} (η : 𝟙 p ≅ (j ≫ Gi) ≫ k')
    (ε : k' ≫ j ≫ Gi ≅ 𝟙 w)
    (o₁' : N₁ ≅ N₁') (spl : Nh ≅ S) (o₂ : N ≅ N') (m : i ≫ N₁ ⟶ (Nh ≫ N) ≫ Px)
    (μ : i ≫ N₁' ⟶ (S ≫ N') ≫ Px) (head : F ≅ (i ≫ N₁') ≫ j ≫ Gi)
    (c₄ : (Px ≫ j) ≫ Gi ≅ W) (U : F ⟶ S ≫ X) (K : X ⟶ N' ≫ W)
    (h : 𝟙 F ⊗≫ head.hom ⊗≫ (i ◁ o₁'.inv ≫ m) ▷ (j ≫ Gi) ⊗≫ (Nh ≫ N) ◁ c₄.hom ⊗≫
        𝟙 ((Nh ≫ N) ≫ W) =
      𝟙 F ⊗≫ U ⊗≫ spl.inv ▷ X ⊗≫ Nh ◁ (K ⊗≫ o₂.inv ▷ W) ⊗≫ 𝟙 ((Nh ≫ N) ≫ W))
    (hμ : 𝟙 F ⊗≫ head.hom ⊗≫ μ ▷ (j ≫ Gi) ⊗≫ (S ≫ N') ◁ c₄.hom ⊗≫ 𝟙 ((S ≫ N') ≫ W) =
      𝟙 F ⊗≫ U ⊗≫ S ◁ K ⊗≫ 𝟙 ((S ≫ N') ≫ W)) :
    (i ◁ o₁'.inv ≫ m ≫ (spl.hom ▷ N ≫ S ◁ o₂.hom) ▷ Px) = μ := by
  let τ : Nh ≫ N ⟶ S ≫ N' := spl.hom ▷ N ≫ S ◁ o₂.hom
  refine core_evalShuffle_unique η ε head.hom
    ((α_ _ _ _).hom ≫ _ ◁ (α_ Px j Gi).inv ≫ (S ≫ N') ◁ c₄.hom) ?_
  calc
    _ = 𝟙 F ⊗≫ head.hom ⊗≫ (i ◁ o₁'.inv ≫ m) ▷ (j ≫ Gi) ⊗≫
          (τ ▷ ((Px ≫ j) ≫ Gi) ≫ (S ≫ N') ◁ c₄.hom) ⊗≫ 𝟙 ((S ≫ N') ≫ W) := by
      dsimp only [τ]; bicategory
    _ = (𝟙 F ⊗≫ head.hom ⊗≫ (i ◁ o₁'.inv ≫ m) ▷ (j ≫ Gi) ⊗≫ (Nh ≫ N) ◁ c₄.hom ⊗≫
          𝟙 ((Nh ≫ N) ≫ W)) ⊗≫ τ ▷ W ⊗≫ 𝟙 ((S ≫ N') ≫ W) := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 F ⊗≫ U ⊗≫ spl.inv ▷ X ⊗≫
          (Nh ◁ (K ⊗≫ o₂.inv ▷ W ⊗≫ 𝟙 (N ≫ W)) ≫ spl.hom ▷ (N ≫ W)) ⊗≫
          S ◁ (o₂.hom ▷ W) ⊗≫ 𝟙 ((S ≫ N') ≫ W) := by
      rw [h]; dsimp only [τ]; bicategory
    _ = 𝟙 F ⊗≫ U ⊗≫ (spl.inv ≫ spl.hom) ▷ X ⊗≫
          S ◁ (K ⊗≫ (o₂.inv ≫ o₂.hom) ▷ W) ⊗≫ 𝟙 ((S ≫ N') ≫ W) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 F ⊗≫ U ⊗≫ S ◁ K ⊗≫ 𝟙 ((S ≫ N') ≫ W) := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = _ := by rw [← hμ]; bicategory

section Core

variable {B : Type*} [Bicategory B]
  {o o₁ n n₂ p n₃ o₂ t s q s₂ q₂ s₃ o₃ n₄ : B}
  {i : o ⟶ o₁} {i₁ : o₁ ⟶ n} {bA : n ⟶ n₂} {a : n₂ ⟶ p} {j : p ⟶ n₂} {P : o ⟶ s} {r : s ⟶ q}
  {e : q ⟶ n} {g : s ⟶ s₂} {G : q ⟶ q₂} {r₂ : s₂ ⟶ q₂} {a₆ : s₂ ⟶ s₃} {P₂ : s₃ ⟶ s₂}
  {e₂ : q₂ ⟶ n₄} {i₂ : s₃ ⟶ o₃} {i₃ : o₃ ⟶ n₄} {bB : n₄ ⟶ n₃} {bC : o₃ ⟶ o₂} {i₄ : o₂ ⟶ n₃}
  {Gi : n₂ ⟶ n₃} {Q₁ : n₃ ⟶ n₂} {a₇ : o₂ ⟶ t} {j₇ : t ⟶ o₂} {Px : t ⟶ p} {N₁ : o₁ ⟶ p}
  {Nh : o ⟶ s₃} {N : s₃ ⟶ t}

/-- A mate between opened braidings is the cell fixed by the equation of the shuffle. -/
theorem core_evalMate_unique (hS : e ≫ bA ≫ Gi ≅ G ≫ e₂ ≫ bB) (c₁ : (P ≫ r) ≫ e ≅ i ≫ i₁)
    (c₂ : (P₂ ≫ r₂) ≫ e₂ ⟶ i₂ ≫ i₃) (c₄ : (Px ≫ j) ≫ Gi ≅ j₇ ≫ i₄) (nM : g ≫ r₂ ≅ r ≫ G)
    (nI : bC ≫ i₄ ≅ i₃ ≫ bB) (ηa : 𝟙 n₂ ≅ a ≫ j) (εa : j ≫ a ≅ 𝟙 p) (κ : Gi ≫ Q₁ ≅ 𝟙 n₂)
    (ζ : 𝟙 n₃ ≅ Q₁ ≫ Gi) (ηL : 𝟙 s₂ ≅ a₆ ≫ P₂) (η₇ : 𝟙 o₂ ≅ a₇ ≫ j₇)
    (o₁' : N₁ ≅ i₁ ≫ bA ≫ a) (spl : Nh ≅ P ≫ g ≫ a₆) (o₂' : N ≅ i₂ ≫ bC ≫ a₇)
    (m : i ≫ N₁ ⟶ (Nh ≫ N) ≫ Px)
    (μ : i ≫ i₁ ≫ bA ≫ a ⟶ ((P ≫ g ≫ a₆) ≫ i₂ ≫ bC ≫ a₇) ≫ Px)
    (h : 𝟙 (P ≫ r ≫ G ≫ e₂ ≫ bB) ⊗≫ P ◁ r ◁ hS.inv ⊗≫ c₁.hom ▷ (bA ≫ Gi) ⊗≫
        ((i ≫ i₁ ≫ bA) ◁ ηa.hom) ▷ Gi ⊗≫ (i ◁ o₁'.inv ≫ m) ▷ (j ≫ Gi) ⊗≫
        (Nh ≫ N) ◁ c₄.hom ⊗≫ 𝟙 ((Nh ≫ N) ≫ j₇ ≫ i₄) =
      𝟙 (P ≫ r ≫ G ≫ e₂ ≫ bB) ⊗≫ (P ◁ nM.inv) ▷ (e₂ ≫ bB) ⊗≫
        ((P ≫ g) ◁ ηL.hom) ▷ (r₂ ≫ e₂ ≫ bB) ⊗≫
        spl.inv ▷ (P₂ ≫ r₂ ≫ e₂ ≫ bB) ⊗≫ Nh ◁ c₂ ▷ bB ⊗≫ (Nh ≫ i₂) ◁ nI.inv ⊗≫
        ((Nh ≫ i₂ ≫ bC) ◁ η₇.hom) ▷ i₄ ⊗≫ (Nh ◁ o₂'.inv) ▷ (j₇ ≫ i₄) ⊗≫
        𝟙 ((Nh ≫ N) ≫ j₇ ≫ i₄))
    (hE : 𝟙 (P ≫ r ≫ G ≫ e₂ ≫ bB) ⊗≫ (P ≫ r) ◁ hS.inv ⊗≫ c₁.hom ▷ (bA ≫ Gi) ⊗≫
        ((i ≫ i₁ ≫ bA) ◁ ηa.hom) ▷ Gi ⊗≫ μ ▷ (j ≫ Gi) ⊗≫
        ((P ≫ g ≫ a₆) ≫ i₂ ≫ bC ≫ a₇) ◁ c₄.hom ⊗≫
        𝟙 (P ≫ g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ j₇ ≫ i₄) =
      𝟙 (P ≫ r ≫ G ≫ e₂ ≫ bB) ⊗≫ (P ◁ nM.inv) ▷ (e₂ ≫ bB) ⊗≫
        ((P ≫ g) ◁ ηL.hom) ▷ (r₂ ≫ e₂ ≫ bB) ⊗≫ ((P ≫ g ≫ a₆) ◁ c₂) ▷ bB ⊗≫
        (P ≫ g ≫ a₆ ≫ i₂) ◁ nI.inv ⊗≫ ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC) ◁ η₇.hom) ▷ i₄ ⊗≫
        𝟙 (P ≫ g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ j₇ ≫ i₄)) :
    i ◁ o₁'.inv ≫ m ≫ (spl.hom ▷ N ≫ (P ≫ g ≫ a₆) ◁ o₂'.hom) ▷ Px = μ := by
  refine core_mate_unique
    (Iso.refl _ ≪⊗≫ εa.symm ≪⊗≫ whiskerRightIso (whiskerLeftIso j κ.symm) a ≪⊗≫
      Iso.refl ((j ≫ Gi) ≫ Q₁ ≫ a))
    (Iso.refl ((Q₁ ≫ a) ≫ j ≫ Gi) ≪⊗≫ whiskerRightIso (whiskerLeftIso Q₁ ηa.symm) Gi ≪⊗≫
      ζ.symm) o₁' spl o₂' m μ
    (Iso.refl _ ≪⊗≫ whiskerLeftIso (P ≫ r) hS.symm ≪⊗≫ whiskerRightIso c₁ (bA ≫ Gi) ≪⊗≫
      whiskerRightIso (whiskerLeftIso (i ≫ i₁ ≫ bA) ηa) Gi ≪⊗≫
      Iso.refl ((i ≫ i₁ ≫ bA ≫ a) ≫ j ≫ Gi))
    c₄
    (𝟙 (P ≫ r ≫ G ≫ e₂ ≫ bB) ⊗≫ (P ◁ nM.inv) ▷ (e₂ ≫ bB) ⊗≫ ((P ≫ g) ◁ ηL.hom) ▷ (r₂ ≫ e₂ ≫ bB) ⊗≫
      𝟙 ((P ≫ g ≫ a₆) ≫ P₂ ≫ r₂ ≫ e₂ ≫ bB))
    (𝟙 (P₂ ≫ r₂ ≫ e₂ ≫ bB) ⊗≫ c₂ ▷ bB ⊗≫ i₂ ◁ nI.inv ⊗≫ ((i₂ ≫ bC) ◁ η₇.hom) ▷ i₄ ⊗≫
      𝟙 ((i₂ ≫ bC ≫ a₇) ≫ j₇ ≫ i₄)) ?_ ?_ <;>
    simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.symm_hom]
  · refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) h).trans ?_) <;> bicategory
  · refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) hE).trans ?_) <;> bicategory

end Core

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  {β : Braiding MB.toTensorAssociator} (H : Hexagonators β) (c m x y : B)

/-- The square of the associator at a braiding on the outer two of three. -/
theorem squareUnit_braidLeft :
    𝟙 (MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 m)) (𝟙 y)) ⊗≫
        MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 m)) (𝟙 y) ◁
          (MB.assocUnitIso (MB.tensorObj x c) m y).hom ⊗≫
        (MB.assocNat (β.bApp c x) (𝟙 m) (𝟙 y) ≪≫ whiskerLeftIso _
          (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso m y))).hom ▷
          MB.assocInvApp (MB.tensorObj x c) m y ⊗≫
        𝟙 (MB.assocApp (MB.tensorObj c x) m y ≫
          MB.tensorHom (β.bApp c x) (𝟙 (MB.tensorObj m y)) ≫
          MB.assocInvApp (MB.tensorObj x c) m y) =
      𝟙 (MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 m)) (𝟙 y)) ⊗≫
        (MB.assocUnitIso (MB.tensorObj c x) m y).hom ▷
          MB.tensorHom (MB.tensorHom (β.bApp c x) (𝟙 m)) (𝟙 y) ⊗≫
        MB.assocApp (MB.tensorObj c x) m y ◁
          (whiskerRightIso (MB.tensorHomIso (Iso.refl (β.bApp c x)) (MB.tensorIdIso m y).symm) _ ≪≫
            MB.assocInvNat (β.bApp c x) (𝟙 m) (𝟙 y)).inv ⊗≫
        𝟙 (MB.assocApp (MB.tensorObj c x) m y ≫
          MB.tensorHom (β.bApp c x) (𝟙 (MB.tensorObj m y)) ≫
          MB.assocInvApp (MB.tensorObj x c) m y) := by
  have h := IsInverseSquare.changeLeg
    ((regular MB).isInverseSquare_assocNat (β.bApp c x) (𝟙 m) (𝟙 y))
    ((regular MB).actHomIso (Iso.refl (β.bApp c x)) ((regular MB).actIdIso m y))
  exact core_square_unit (MB.assocUnitIso (MB.tensorObj c x) m y)
    (MB.assocUnitIso (MB.tensorObj x c) m y)
    (MB.assocNat (β.bApp c x) (𝟙 m) (𝟙 y) ≪≫ whiskerLeftIso _
      (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso m y)))
    (actInvIdNat (regular MB) (β.bApp c x) m y) h

/-- The square of the associator at a braiding on the middle two of three. -/
theorem squareUnit_braidMiddle :
    𝟙 (MB.tensorHom (MB.tensorHom (𝟙 c) (β.bApp m x)) (𝟙 y)) ⊗≫
        MB.tensorHom (MB.tensorHom (𝟙 c) (β.bApp m x)) (𝟙 y) ◁
          (MB.assocUnitIso c (MB.tensorObj x m) y).hom ⊗≫
        (MB.assocNat (𝟙 c) (β.bApp m x) (𝟙 y)).hom ▷ MB.assocInvApp c (MB.tensorObj x m) y ⊗≫
        𝟙 (MB.assocApp c (MB.tensorObj m x) y ≫
          MB.tensorHom (𝟙 c) (MB.tensorHom (β.bApp m x) (𝟙 y)) ≫
          MB.assocInvApp c (MB.tensorObj x m) y) =
      𝟙 (MB.tensorHom (MB.tensorHom (𝟙 c) (β.bApp m x)) (𝟙 y)) ⊗≫
        (MB.assocUnitIso c (MB.tensorObj m x) y).hom ▷
          MB.tensorHom (MB.tensorHom (𝟙 c) (β.bApp m x)) (𝟙 y) ⊗≫
        MB.assocApp c (MB.tensorObj m x) y ◁
          (MB.assocInvNat (𝟙 c) (β.bApp m x) (𝟙 y)).inv ⊗≫
        𝟙 (MB.assocApp c (MB.tensorObj m x) y ≫
          MB.tensorHom (𝟙 c) (MB.tensorHom (β.bApp m x) (𝟙 y)) ≫
          MB.assocInvApp c (MB.tensorObj x m) y) :=
  core_square_unit (MB.assocUnitIso c (MB.tensorObj m x) y)
    (MB.assocUnitIso c (MB.tensorObj x m) y) (MB.assocNat (𝟙 c) (β.bApp m x) (𝟙 y))
    (actInvMidNat (regular MB) c (β.bApp m x) y)
    ((regular MB).isInverseSquare_assocNat (𝟙 c) (β.bApp m x) (𝟙 y))

/-- The mate of the associativity cell of alpha induction at `x`. -/
abbrev evalMate :=
  mateSquare (actByUnit (regular MB) x c m y).symm
    (actCounit (regular MB) c m (MB.tensorObj x y)) ((regularAct x H).ω c m y).symm

/-- **The mate is the first part of the shuffle.** -/
theorem mate_eq_evalShuffle (hsh : H.ShuffleThreeOne MB.pentagonator) :
    (evalMate H c m x y).hom ≫ (actBySplit (regular MB) β c x m y).hom ▷
        actApp β x c (MB.tensorObj m y) ▷ MB.tensorHom (𝟙 x) (MB.assocInvApp c m y) =
      evalShuffle (i := MB.assocInvApp c m (MB.tensorObj x y))
        (bA := MB.tensorHom (β.bApp (MB.tensorObj c m) x) (𝟙 y))
        (MB.pentagonator.conjApp c m x y)
        (mapIso3 ((regular MB).freePseudofunctor y) (H.hexS c m x))
        (MB.whiskerTensorRight (MB.assocCounitIso x c m).symm y).symm
        (MB.whiskerTensorLeft x (MB.assocUnitIso c m y))
        (MB.pentagonator.app x c m y)
        (MB.assocNat (β.bApp c x) (𝟙 m) (𝟙 y) ≪≫ whiskerLeftIso _
          (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso m y)))
        (MB.pentagonator.leftMate c x m y)
        (MB.assocNat (𝟙 c) (β.bApp m x) (𝟙 y))
        (MB.assocCounitIso c (MB.tensorObj m x) y).hom := by
  let s := MB.whiskerTensorRight (MB.assocUnitIso x c m) y
  have hκ : MB.tensorHom (MB.assocInvApp x c m) (𝟙 y) ◁ s.hom ⊗≫
      (MB.whiskerTensorRight (MB.assocCounitIso x c m).symm y).symm.hom ▷
        MB.tensorHom (MB.assocInvApp x c m) (𝟙 y) = (ρ_ _).hom ≫ (λ_ _).inv := by
    let adjR := MB.tensorAdjunction (MB.assocAdjunction x c m) (Bicategory.Adjunction.id y)
    have hR := adjR.right_triangle
    have huR : adjR.unit = s.hom := tensorAdjunction_id_right_unit y _ _ rfl
    have heR : adjR.counit = (MB.whiskerTensorRight (MB.assocCounitIso x c m).symm y).inv :=
      tensorAdjunction_id_right_counit y _ _ rfl
    simp only [Bicategory.rightZigzag, huR, heR] at hR
    exact hR
  let i := actInvApp (regular MB) c m ((regular MB).actObj x y)
  let i₁ := actInvApp (regular MB) (MB.tensorObj c m) x y
  let bA := (regular MB).actHom (β.bApp (MB.tensorObj c m) x) (𝟙 y)
  let a := (regular MB).assocApp x (MB.tensorObj c m) y
  let j := actInvApp (regular MB) x (MB.tensorObj c m) y
  let Gi := (regular MB).actHom (MB.assocInvApp x c m) (𝟙 y)
  let Q₁ := (regular MB).actHom (MB.assocApp x c m) (𝟙 y)
  let P := (regular MB).actHom (𝟙 c) (actInvApp (regular MB) m x y)
  let r := actInvApp (regular MB) c (MB.tensorObj m x) y
  let G := (regular MB).actHom (MB.tensorHom (𝟙 c) (β.bApp m x)) (𝟙 y)
  let e := (regular MB).actHom (MB.assocInvApp c m x) (𝟙 y)
  let e₂ := (regular MB).actHom (MB.assocInvApp c x m) (𝟙 y)
  let bB := (regular MB).actHom (MB.tensorHom (β.bApp c x) (𝟙 m)) (𝟙 y)
  let g := (regular MB).actHom (𝟙 c) ((regular MB).actHom (β.bApp m x) (𝟙 y))
  let a₆ := (regular MB).actHom (𝟙 c) ((regular MB).assocApp x m y)
  let P₂ := (regular MB).actHom (𝟙 c) (actInvApp (regular MB) x m y)
  let r₂ := actInvApp (regular MB) c (MB.tensorObj x m) y
  let i₂ := actInvApp (regular MB) c x ((regular MB).actObj m y)
  let i₃ := actInvApp (regular MB) (MB.tensorObj c x) m y
  let bC := (regular MB).actHom (β.bApp c x) (𝟙 ((regular MB).actObj m y))
  let a₇ := (regular MB).assocApp x c ((regular MB).actObj m y)
  let j₇ := actInvApp (regular MB) x c ((regular MB).actObj m y)
  let i₄ := actInvApp (regular MB) (MB.tensorObj x c) m y
  let Px := (regular MB).actHom (𝟙 x) (actInvApp (regular MB) c m y)
  let hS : e ≫ bA ≫ Gi ≅ G ≫ e₂ ≫ bB :=
    actHexS (regular MB) H c m x y
  let c₁ : (P ≫ r) ≫ e ≅ i ≫ i₁ := actConj (regular MB) c m x y
  let c₄ : (Px ≫ j) ≫ Gi ≅ j₇ ≫ i₄ := actConj (regular MB) x c m y
  let c₂ : (P₂ ≫ r₂) ≫ e₂ ≅ i₂ ≫ i₃ := actConj (regular MB) c x m y
  let nM : g ≫ r₂ ≅ r ≫ G := actInvMidNat (regular MB) c (β.bApp m x) y
  let nI : bC ≫ i₄ ≅ i₃ ≫ bB :=
    actInvIdNat (regular MB) (β.bApp c x) m y
  let ηa : 𝟙 _ ≅ a ≫ j := (actCancel (regular MB) x (MB.tensorObj c m) y).symm
  let εa : j ≫ a ≅ 𝟙 _ := MB.assocCounitIso x (MB.tensorObj c m) y
  let κ : Gi ≫ Q₁ ≅ 𝟙 _ := (MB.whiskerTensorRight (MB.assocCounitIso x c m).symm y).symm
  let ζ : 𝟙 _ ≅ Q₁ ≫ Gi := s
  let ηL : 𝟙 _ ≅ a₆ ≫ P₂ := (actByUnit (regular MB) c x m y).symm
  let η₇ : 𝟙 _ ≅ a₇ ≫ j₇ := (actCancel (regular MB) x c ((regular MB).actObj m y)).symm
  let spl : (regular MB).actHom (𝟙 c) (moduleActApp (regular MB) β x m y) ≅ P ≫ g ≫ a₆ :=
    actBySplit (regular MB) β c x m y
  let o₁ : moduleActApp (regular MB) β x (MB.tensorObj c m) y ≅ i₁ ≫ bA ≫ a :=
    openApp (regular MB) β x (MB.tensorObj c m) y
  let o₂ : moduleActApp (regular MB) β x c ((regular MB).actObj m y) ≅ i₂ ≫ bC ≫ a₇ :=
    openApp (regular MB) β x c ((regular MB).actObj m y)
  let μ₀ : i ≫ moduleActApp (regular MB) β x (MB.tensorObj c m) y ⟶
      ((regular MB).actHom (𝟙 c) (moduleActApp (regular MB) β x m y) ≫
        moduleActApp (regular MB) β x c ((regular MB).actObj m y)) ≫ Px :=
    (evalMate H c m x y).hom
  let Qx := (regular MB).actHom (𝟙 x) ((regular MB).assocApp c m y)
  let a₄ := (regular MB).assocApp (MB.tensorObj x c) m y
  let a₃ := (regular MB).assocApp (MB.tensorObj c x) m y
  let a₅ := (regular MB).assocApp c (MB.tensorObj x m) y
  let a₅' := (regular MB).assocApp c (MB.tensorObj m x) y
  let η₃ : 𝟙 _ ≅ Qx ≫ Px := MB.whiskerTensorLeft x (MB.assocUnitIso c m y)
  let π : Q₁ ≫ a ≫ Qx ≅ a₄ ≫ a₇ := MB.pentagonator.app x c m y
  let n₇ : bB ≫ a₄ ≅ a₃ ≫ bC := MB.assocNat (β.bApp c x) (𝟙 m) (𝟙 y) ≪≫
    whiskerLeftIso _ (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso m y))
  let LM : e₂ ≫ a₃ ⟶ a₅ ≫ a₆ ≫ i₂ := MB.pentagonator.leftMate c x m y
  let n₅ : G ≫ a₅ ≅ a₅' ≫ g := MB.assocNat (𝟙 c) (β.bApp m x) (𝟙 y)
  let εM : r ≫ a₅' ⟶ 𝟙 _ := (MB.assocCounitIso c (MB.tensorObj m x) y).hom
  let μ : i ≫ i₁ ≫ bA ≫ a ⟶ ((P ≫ g ≫ a₆) ≫ i₂ ≫ bC ≫ a₇) ≫ Px :=
    evalShuffle c₁ hS κ η₃ π n₇ LM n₅ εM
  have hηL : ηL = MB.whiskerTensorLeft c (MB.assocUnitIso x m y) :=
    (whiskerTensorLeft_eq c _).symm
  have hE := core_evalShuffle c₁ hS κ η₃ π n₇ LM n₅ εM ζ ηa hκ c₄.hom
    (MB.assocUnitIso (MB.tensorObj x c) m y).hom η₇ (unit_conjApp x c m y)
    (MB.assocUnitIso (MB.tensorObj c x) m y).hom nI (squareUnit_braidLeft c m x y)
    (MB.assocUnitIso c (MB.tensorObj x m) y).hom ηL c₂.hom
    (by rw [hηL]; exact mate_unit_conjApp c x m y)
    (MB.assocUnitIso c (MB.tensorObj m x) y).hom nM (squareUnit_braidMiddle c m x y)
    (MB.assocAdjunction c (MB.tensorObj m x) y).right_triangle
  have hM := mateSquare_hexagon (regular MB) H c m x y ((regularAct x H).ω c m y)
    (Iso.ext (regularAct_ω_eq H hsh x c m y))
  simp only [actCommuteJoin_eq_actBySplit, commuteJoin_eq_openApp, bicategoricalIsoComp,
    Iso.trans_inv, Iso.refl_inv, whiskerLeftIso_inv, whiskerRightIso_inv] at hM
  let Nh := (regular MB).actHom (𝟙 c) (moduleActApp (regular MB) β x m y)
  let N := moduleActApp (regular MB) β x c ((regular MB).actObj m y)
  have hM' : 𝟙 (P ≫ r ≫ G ≫ e₂ ≫ bB) ⊗≫ P ◁ r ◁ hS.inv ⊗≫ c₁.hom ▷ (bA ≫ Gi) ⊗≫
        ((i ≫ i₁ ≫ bA) ◁ ηa.hom) ▷ Gi ⊗≫ (i ◁ o₁.inv ≫ μ₀) ▷ (j ≫ Gi) ⊗≫
        (Nh ≫ N) ◁ c₄.hom ⊗≫ 𝟙 ((Nh ≫ N) ≫ j₇ ≫ i₄) =
      𝟙 (P ≫ r ≫ G ≫ e₂ ≫ bB) ⊗≫ (P ◁ nM.inv) ▷ (e₂ ≫ bB) ⊗≫
        ((P ≫ g) ◁ ηL.hom) ▷ (r₂ ≫ e₂ ≫ bB) ⊗≫
        spl.inv ▷ (P₂ ≫ r₂ ≫ e₂ ≫ bB) ⊗≫ Nh ◁ c₂.hom ▷ bB ⊗≫ (Nh ≫ i₂) ◁ nI.inv ⊗≫
        ((Nh ≫ i₂ ≫ bC) ◁ η₇.hom) ▷ i₄ ⊗≫ (Nh ◁ o₂.inv) ▷ (j₇ ≫ i₄) ⊗≫
        𝟙 ((Nh ≫ N) ≫ j₇ ≫ i₄) := by
    dsimp only [P, r, G, e, e₂, bB, hS, c₁, bA, Gi, i, i₁, ηa, a, o₁, μ₀, j, Nh, N, c₄, j₇, i₄,
      nM, g, ηL, r₂, spl, P₂, c₂, nI, i₂, i₃, bC, η₇, a₇, a₆, o₂, evalMate, Iso.symm_hom,
      Px]
    refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) hM).trans ?_) <;> bicategory
  refine Eq.trans ?_ (core_evalMate_unique hS c₁ c₂.hom c₄ nM nI ηa εa κ ζ ηL η₇ o₁ spl o₂ μ₀ μ
    hM' hE)
  simp only [o₁, o₂, openApp, Iso.refl_inv, Iso.refl_hom]
  erw [whiskerLeft_id, Category.id_comp, whiskerLeft_id, Category.comp_id]
  rfl

end FarTopology.Fusion

end
