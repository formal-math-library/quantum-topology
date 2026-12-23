/-
The cell over the comparison of two successive actions, in open cells.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairComparison
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.SecondRegular

/-!
# The cell over the comparison of two actions

* `FarTopology.Fusion.pairPost_opened`: `pairPost` with the composites opened and the joins
  written by conjugate pentagons.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)
  {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

/-- **`pairPost` in open cells.** -/
theorem pairPost_opened (c x y : C) (m : M) :
    let ic := actInvApp A c x (A.actObj y m)
    let bx := A.actHom (β.bApp c x) (𝟙 (A.actObj y m))
    let ax := A.assocApp x c (A.actObj y m)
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
    let i₇ := actInvApp A (MC.tensorObj c x) y m
    (pairPost A H c x y m).hom =
      𝟙 (((moduleActApp A β x c (A.actObj y m) ≫ A.actHom (𝟙 x) (moduleActApp A β y c m)) ≫ j') ≫
          jP ≫ aP) ⊗≫
        (openApp A β x c (A.actObj y m)).hom ▷
          (A.actHom (𝟙 x) (moduleActApp A β y c m) ≫ j' ≫ jP ≫ aP) ⊗≫
        ((ic ≫ bx ≫ ax) ◁ (actBySplit A β x y c m).hom) ▷ (j' ≫ jP ≫ aP) ⊗≫
        (ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ◁ (joinCell A x y c m).hom ⊗≫
        ((ic ≫ bx ≫ ax ≫ Qc ≫ g₅) ◁ (actByUnit A x y c m).hom) ▷ r₉ ⊗≫
        (ic ≫ bx ≫ ax ≫ Qc) ◁ (actInvMidNat A x (β.bApp c y) m).hom ⊗≫
        ((ic ≫ bx ≫ ax) ◁ (joinCell A x c y m).inv) ▷ F₅ ⊗≫
        ((ic ≫ bx) ◁ (actCancel A x c (A.actObj y m)).hom) ▷
          (actInvApp A (MC.tensorObj x c) y m ≫ F₄ ≫ F₅) ⊗≫
        (ic ◁ (actInvIdNat A (β.bApp c x) y m).hom) ▷ (F₄ ≫ F₅) ⊗≫
        (ic ≫ i₇) ◁ (actHexR A H c x y m).inv ⊗≫
        (actConj A c x y m).inv ▷ (a₀ ≫ bG ≫ aP) ⊗≫
        ((Pc ≫ ru) ◁ (actCancelMapInv A c x y m).hom) ▷ (bG ≫ aP) ⊗≫
        ((Pc ≫ ru ≫ bG) ◁ (actCancel A (MC.tensorObj x y) c m).inv) ▷ aP ⊗≫
        (Pc ◁ (openApp A β (MC.tensorObj x y) c m).inv) ▷ (jP ≫ aP) ⊗≫
        𝟙 ((Pc ≫ moduleActApp A β (MC.tensorObj x y) c m) ≫ jP ≫ aP) := by
  intro ic bx ax Qc g₅ ay j' jP aP r₉ F₄ F₅ a₀ bG Pc ru i₇
  have hc : joinCell A c x y m = (α_ _ _ _).symm ≪≫
      whiskerRightIso (actConj A c x y m).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (actCancelMapInv A c x y m) ≪≫
      ρ_ _ := rfl
  simp only [pairPost, hexagonSplit, hexagonJoined, hc, actCommuteJoin_eq_actBySplit,
    commuteJoin_eq_openApp, bicategoricalIsoComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  let K := A.actHom (𝟙 x) (moduleActApp A β y c m)
  let spl := (actBySplit A β x y c m).hom
  let J := (joinCell A x y c m).hom
  let N₀ := moduleActApp A β x c (A.actObj y m)
  calc
    _ = 𝟙 _ ⊗≫ (N₀ ≫ K) ◁ J ⊗≫ (N₀ ◁ spl) ▷ (A.actHom (𝟙 x) (actInvApp A y c m) ≫ r₉) ⊗≫
          ((N₀ ≫ Qc ≫ g₅) ◁ (actByUnit A x y c m).hom) ▷ r₉ ⊗≫
          (N₀ ≫ Qc) ◁ (actInvMidNat A x (β.bApp c y) m).hom ⊗≫
          (N₀ ◁ (joinCell A x c y m).inv) ▷ F₅ ⊗≫
          (openApp A β x c (A.actObj y m)).hom ▷
            (actInvApp A x c (A.actObj y m) ≫ actInvApp A (MC.tensorObj x c) y m ≫ F₄ ≫ F₅) ⊗≫
          ((ic ≫ bx) ◁ (actCancel A x c (A.actObj y m)).hom) ▷
            (actInvApp A (MC.tensorObj x c) y m ≫ F₄ ≫ F₅) ⊗≫
          (ic ◁ (actInvIdNat A (β.bApp c x) y m).hom) ▷ (F₄ ≫ F₅) ⊗≫
          (ic ≫ i₇) ◁ (actHexR A H c x y m).inv ⊗≫
          (actConj A c x y m).inv ▷ (a₀ ≫ bG ≫ aP) ⊗≫
          ((Pc ≫ ru) ◁ (actCancelMapInv A c x y m).hom) ▷ (bG ≫ aP) ⊗≫
          ((Pc ≫ ru ≫ bG) ◁ (actCancel A (MC.tensorObj x y) c m).inv) ▷ aP ⊗≫
          (Pc ◁ (openApp A β (MC.tensorObj x y) c m).inv) ▷ (jP ≫ aP) ⊗≫ 𝟙 _ := by
      dsimp only [K, spl, J, N₀, ic, bx, ax, Qc, g₅, ay, j', jP, aP, r₉, F₄, F₅, a₀, bG, Pc, ru,
        i₇]
      bicategory
    _ = _ := by
      let o := (openApp A β x c (A.actObj y m)).hom
      let E : K ≫ j' ≫ jP ≫ aP ⟶
          actInvApp A x c (A.actObj y m) ≫ actInvApp A (MC.tensorObj x c) y m ≫ F₄ ≫ F₅ :=
        𝟙 _ ⊗≫ spl ▷ (j' ≫ jP ≫ aP) ⊗≫ (Qc ≫ g₅ ≫ ay) ◁ J ⊗≫
          ((Qc ≫ g₅) ◁ (actByUnit A x y c m).hom) ▷ r₉ ⊗≫
          Qc ◁ (actInvMidNat A x (β.bApp c y) m).hom ⊗≫
          (joinCell A x c y m).inv ▷ F₅ ⊗≫ 𝟙 _
      have hE : 𝟙 _ ⊗≫ K ◁ J ⊗≫ spl ▷ (A.actHom (𝟙 x) (actInvApp A y c m) ≫ r₉) ⊗≫
          ((Qc ≫ g₅) ◁ (actByUnit A x y c m).hom) ▷ r₉ ⊗≫
          Qc ◁ (actInvMidNat A x (β.bApp c y) m).hom ⊗≫
          (joinCell A x c y m).inv ▷ F₅ ⊗≫ 𝟙 _ = E := by
        calc
          _ = 𝟙 _ ⊗≫ (K ◁ J ≫ spl ▷ (A.actHom (𝟙 x) (actInvApp A y c m) ≫ r₉)) ⊗≫
              ((Qc ≫ g₅) ◁ (actByUnit A x y c m).hom) ▷ r₉ ⊗≫
              Qc ◁ (actInvMidNat A x (β.bApp c y) m).hom ⊗≫
              (joinCell A x c y m).inv ▷ F₅ ⊗≫ 𝟙 _ := by bicategory
          _ = E := by rw [whisker_exchange]; dsimp only [E, K]; bicategory
      let rest : (ic ≫ bx ≫ ax) ≫
          actInvApp A x c (A.actObj y m) ≫ actInvApp A (MC.tensorObj x c) y m ≫ F₄ ≫ F₅ ⟶
            (Pc ≫ moduleActApp A β (MC.tensorObj x y) c m) ≫ jP ≫ aP :=
        𝟙 _ ⊗≫ ((ic ≫ bx) ◁ (actCancel A x c (A.actObj y m)).hom) ▷
            (actInvApp A (MC.tensorObj x c) y m ≫ F₄ ≫ F₅) ⊗≫
          (ic ◁ (actInvIdNat A (β.bApp c x) y m).hom) ▷ (F₄ ≫ F₅) ⊗≫
          (ic ≫ i₇) ◁ (actHexR A H c x y m).inv ⊗≫
          (actConj A c x y m).inv ▷ (a₀ ≫ bG ≫ aP) ⊗≫
          ((Pc ≫ ru) ◁ (actCancelMapInv A c x y m).hom) ▷ (bG ≫ aP) ⊗≫
          ((Pc ≫ ru ≫ bG) ◁ (actCancel A (MC.tensorObj x y) c m).inv) ▷ aP ⊗≫
          (Pc ◁ (openApp A β (MC.tensorObj x y) c m).inv) ▷ (jP ≫ aP) ⊗≫ 𝟙 _
      calc
        _ = 𝟙 _ ⊗≫ (N₀ ◁ E ≫ o ▷ (actInvApp A x c (A.actObj y m) ≫
              actInvApp A (MC.tensorObj x c) y m ≫ F₄ ≫ F₅)) ⊗≫ rest := by
          rw [← hE]
          dsimp only [rest, o, spl, K, J, N₀, ic, bx, ax, Qc, g₅, ay, j', jP, aP, r₉, F₄, F₅,
            a₀, bG, Pc, ru, i₇]
          bicategory
        _ = _ := by
          rw [whisker_exchange]
          dsimp only [rest, E, o, spl, K, J, N₀, ic, bx, ax, Qc, g₅, ay, j', jP, aP, r₉, F₄, F₅,
            a₀, bG, Pc, ru, i₇]
          bicategory

end FarTopology.Fusion

end
