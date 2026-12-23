/-
Two successive braidings compared with one, on the regular module.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairEquationCells
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairEquationCore
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairPostOpen
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairShuffleEq
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.AppNatSplit
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.CancelTransformation

/-!
# Two successive braidings compared with one

* `FarTopology.Fusion.pairBraid_pairComparison`: the comparison of `pairBraid` pasted with
  `pairComparison` is the comparison of the braiding with `x ⊗ y`, moved along the splitting.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  {β : Braiding MB.toTensorAssociator} (H : Hexagonators β) (c m x y : B)

/-- The first braiding's comparison after the mate of its associativity cell, as a shuffle. -/
theorem pairBraid_shuffled (hsh31 : H.ShuffleThreeOne MB.pentagonator) :
    let b₀ := MB.tensorHom (𝟙 x) (β.bApp (MB.tensorObj c m) y)
    let P := MB.tensorHom (𝟙 c) (MB.assocInvApp m x y)
    let g := MB.tensorHom (𝟙 c) (MB.tensorHom (β.bApp m x) (𝟙 y))
    let a₆ := MB.tensorHom (𝟙 c) (MB.assocApp x m y)
    let g' := MB.tensorHom (𝟙 c) (MB.tensorHom (𝟙 x) (β.bApp m y))
    let i := MB.assocInvApp c m (MB.tensorObj x y)
    let i₁ := MB.assocInvApp (MB.tensorObj c m) x y
    let bA := MB.tensorHom (β.bApp (MB.tensorObj c m) x) (𝟙 y)
    let a := MB.assocApp x (MB.tensorObj c m) y
    let i₂ := MB.assocInvApp c x (MB.tensorObj m y)
    let bC := MB.tensorHom (β.bApp c x) (𝟙 (MB.tensorObj m y))
    let a₇ := MB.assocApp x c (MB.tensorObj m y)
    let Px := MB.tensorHom (𝟙 x) (MB.assocInvApp c m y)
    let gt := MB.tensorHom (𝟙 x) (MB.tensorHom (𝟙 c) (β.bApp m y))
    let Qc := MB.tensorHom (𝟙 x) (MB.assocInvApp c y m)
    let g₅ := MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 m))
    let ay := MB.tensorHom (𝟙 x) (MB.assocApp y c m)
    let ic := MB.assocInvApp c x (MB.tensorObj y m)
    let bx := MB.tensorHom (β.bApp c x) (𝟙 (MB.tensorObj y m))
    let ax := MB.assocApp x c (MB.tensorObj y m)
    let Gy := MB.tensorHom (𝟙 x) (actApp β y c m)
    let Θ := MB.tensorHom (𝟙 c) (pairBraidApp β x y m)
    let θ : (i ≫ i₁ ≫ bA ≫ a) ≫ b₀ ⟶ Θ ≫ (ic ≫ bx ≫ ax) ≫ Gy := pairBraidCell H c m x y
    let splQ : Gy ⟶ Qc ≫ g₅ ≫ ay := (splitActApp β x y c m).hom
    let φ : Px ≫ b₀ ⟶ gt ≫ Qc ≫ g₅ ≫ ay := actHexTail H c m x y
    let nat : (i₂ ≫ bC ≫ a₇) ≫ gt ⟶ g' ≫ ic ≫ bx ≫ ax :=
      (actAppNat β x (𝟙 c) (β.bApp m y)).inv
    let τ : (P ≫ g ≫ a₆) ≫ g' ⟶ Θ := pairBraidMerge β c m x y
    let head : i ≫ i₁ ≫ bA ≫ a ⟶ ((P ≫ g ≫ a₆) ≫ i₂ ≫ bC ≫ a₇) ≫ Px :=
      evalShuffle (MB.pentagonator.conjApp c m x y)
        (mapIso3 ((regular MB).freePseudofunctor y) (H.hexS c m x))
        (MB.whiskerTensorRight (MB.assocCounitIso x c m).symm y).symm
        (MB.whiskerTensorLeft x (MB.assocUnitIso c m y))
        (MB.pentagonator.app x c m y)
        (MB.assocNat (β.bApp c x) (𝟙 m) (𝟙 y) ≪≫ whiskerLeftIso _
          (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso m y)))
        (MB.pentagonator.leftMate c x m y)
        (MB.assocNat (𝟙 c) (β.bApp m x) (𝟙 y))
        (MB.assocCounitIso c (MB.tensorObj m x) y).hom
    θ ⊗≫ (Θ ≫ ic ≫ bx ≫ ax) ◁ splQ ⊗≫ 𝟙 (Θ ≫ (ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) =
      𝟙 ((i ≫ i₁ ≫ bA ≫ a) ≫ b₀) ⊗≫ head ▷ b₀ ⊗≫
        ((P ≫ g ≫ a₆) ≫ i₂ ≫ bC ≫ a₇) ◁ φ ⊗≫ (P ≫ g ≫ a₆) ◁ nat ▷ (Qc ≫ g₅ ≫ ay) ⊗≫
        τ ▷ ((ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) ⊗≫
        𝟙 (Θ ≫ (ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) := by
  intro b₀ P g a₆ g' i i₁ bA a i₂ bC a₇ Px gt Qc g₅ ay ic bx ax Gy Θ θ splQ φ nat τ head
  have h := pairBraid_comparison H c m x y
  have e : openMate H c m x y = head := mate_eq_evalShuffle H c m x y hsh31
  rw [e] at h
  clear e
  clear_value head
  dsimp only [θ, φ, τ]
  generalize pairBraidCell H c m x y = w at h ⊢
  generalize pairBraidMerge β c m x y = t at h ⊢
  generalize actHexTail H c m x y = u at h ⊢
  refine Eq.trans ?_ (h.trans ?_) <;>
    simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
      Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] <;>
    dsimp only [splQ, nat, b₀, P, g, a₆, g', i, i₁, bA, a, i₂, bC, a₇, Px, gt, Qc, g₅,
      ay, ic, bx, ax, Gy, Θ, actApp]
  bicategory

/-- The comparison pasted, after an equivalence, over the comparison of one braiding. -/
theorem pairBraid_pairComparison_aux (hsh31 : H.ShuffleThreeOne MB.pentagonator)
    (hsh22 : H.ShuffleTwoTwo MB.pentagonator) :
    let i := MB.assocInvApp c m (MB.tensorObj x y)
    let i₁ := MB.assocInvApp (MB.tensorObj c m) x y
    let bA := MB.tensorHom (β.bApp (MB.tensorObj c m) x) (𝟙 y)
    let a := MB.assocApp x (MB.tensorObj c m) y
    let b₀ := MB.tensorHom (𝟙 x) (β.bApp (MB.tensorObj c m) y)
    let j' := MB.assocInvApp x y (MB.tensorObj c m)
    let bb := β.bApp (MB.tensorObj c m) (MB.tensorObj x y)
    let jP := MB.assocInvApp (MB.tensorObj x y) c m
    let aP := MB.tensorHom (MB.assocApp x y c) (𝟙 m)
    let ru := MB.assocInvApp c (MB.tensorObj x y) m
    let bG := MB.tensorHom (β.bApp c (MB.tensorObj x y)) (𝟙 m)
    let aT := MB.assocApp (MB.tensorObj x y) c m
    let ic := MB.assocInvApp c x (MB.tensorObj y m)
    let bx := MB.tensorHom (β.bApp c x) (𝟙 (MB.tensorObj y m))
    let ax := MB.assocApp x c (MB.tensorObj y m)
    let Gy := MB.tensorHom (𝟙 x) (actApp β y c m)
    let Θ := MB.tensorHom (𝟙 c) (pairBraidApp β x y m)
    let Pc := MB.tensorHom (𝟙 c) (MB.assocInvApp x y m)
    let Bm := MB.tensorHom (𝟙 c) (β.bApp m (MB.tensorObj x y))
    let W := MB.tensorHom (𝟙 c) (pairBraidApp β x y m ≫ MB.assocInvApp x y m)
    let E : ((i₁ ≫ bA ≫ a) ≫ b₀) ≫ j' ⟶ bb := (braidSplit H x y (MB.tensorObj c m)).inv
    let Φc : i ≫ bb ⟶ Bm ≫ ru ≫ bG ≫ aT := (hexComparison (MB.tensorObj x y) H c m).hom
    let d : Bm ⟶ W := ((regular MB).actHomIso (Iso.refl (𝟙 c)) (braidSplit H x y m)).hom
    let θ : (i ≫ i₁ ≫ bA ≫ a) ≫ b₀ ⟶ Θ ≫ (ic ≫ bx ≫ ax) ≫ Gy := pairBraidCell H c m x y
    let cmp : ((ic ≫ bx ≫ ax) ≫ Gy) ≫ j' ⟶ Pc ≫ ru ≫ bG ≫ aT :=
      (pairComparison (regular MB) H c x y m).hom
    let mg : Θ ≫ Pc ⟶ W :=
      ((regular MB).mergeRight c (pairBraidApp β x y m) (MB.assocInvApp x y m)).hom
    (i ◁ E ≫ Φc ≫ d ▷ (ru ≫ bG ≫ aT)) ▷ (jP ≫ aP) =
      (𝟙 (i ≫ ((i₁ ≫ bA ≫ a) ≫ b₀) ≫ j') ⊗≫ θ ▷ j' ⊗≫ Θ ◁ cmp ⊗≫ mg ▷ (ru ≫ bG ≫ aT) ⊗≫
        𝟙 (W ≫ ru ≫ bG ≫ aT)) ▷ (jP ≫ aP) := by
  intro i i₁ bA a b₀ j' bb jP aP ru bG aT ic bx ax Gy Θ Pc Bm W E Φc d θ cmp mg
  let P := MB.tensorHom (𝟙 c) (MB.assocInvApp m x y)
  let g := MB.tensorHom (𝟙 c) (MB.tensorHom (β.bApp m x) (𝟙 y))
  let a₆ := MB.tensorHom (𝟙 c) (MB.assocApp x m y)
  let g' := MB.tensorHom (𝟙 c) (MB.tensorHom (𝟙 x) (β.bApp m y))
  let a₁ := MB.assocApp (MB.tensorObj c m) x y
  let a₂ := MB.assocApp x y (MB.tensorObj c m)
  let i₂ := MB.assocInvApp c x (MB.tensorObj m y)
  let bC := MB.tensorHom (β.bApp c x) (𝟙 (MB.tensorObj m y))
  let a₇ := MB.assocApp x c (MB.tensorObj m y)
  let Px := MB.tensorHom (𝟙 x) (MB.assocInvApp c m y)
  let Rx := MB.tensorHom (𝟙 x) (MB.assocInvApp y c m)
  let gt := MB.tensorHom (𝟙 x) (MB.tensorHom (𝟙 c) (β.bApp m y))
  let Qc := MB.tensorHom (𝟙 x) (MB.assocInvApp c y m)
  let g₅ := MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 m))
  let ay := MB.tensorHom (𝟙 x) (MB.assocApp y c m)
  let r₈ := MB.assocInvApp x (MB.tensorObj c y) m
  let r₉ := MB.assocInvApp x (MB.tensorObj y c) m
  let jx := MB.assocInvApp x c (MB.tensorObj y m)
  let i₆ := MB.assocInvApp (MB.tensorObj x c) y m
  let F₄ := MB.tensorHom (MB.assocApp x c y) (𝟙 m)
  let F₅ := MB.tensorHom (MB.tensorHom (𝟙 x) (β.bApp c y)) (𝟙 m)
  let J₀ : j' ≫ jP ≫ aP ≅ Rx ≫ r₉ := joinCell (regular MB) x y c m
  let ηy : 𝟙 _ ≅ ay ≫ Rx := (actByUnit (regular MB) x y c m).symm
  let uP : 𝟙 _ ≅ aT ≫ jP := MB.assocUnitIso (MB.tensorObj x y) c m
  let splQ : Gy ⟶ Qc ≫ g₅ ≫ ay := (splitActApp β x y c m).hom
  let φ : Px ≫ b₀ ⟶ gt ≫ Qc ≫ g₅ ≫ ay := actHexTail H c m x y
  let nat : (i₂ ≫ bC ≫ a₇) ≫ gt ⟶ g' ≫ ic ≫ bx ≫ ax :=
    (actAppNat β x (𝟙 c) (β.bApp m y)).inv
  let τ : (P ≫ g ≫ a₆) ≫ g' ⟶ Θ := pairBraidMerge β c m x y
  let Z : g₅ ≫ r₉ ⟶ r₈ ≫ F₅ := (actInvMidNat (regular MB) x (β.bApp c y) m).hom
  let Ji : Qc ≫ r₈ ⟶ jx ≫ i₆ ≫ F₄ := (joinCell (regular MB) x c y m).inv
  let εx : ax ≫ jx ⟶ 𝟙 _ := (actCancel (regular MB) x c (MB.tensorObj y m)).hom
  refine core_pairEquation
    (H.hexR (MB.tensorObj c m) x y) (MB.pentagonator.leftMate c m x y)
    (MB.pentagonator.rightMate x y c m) (H.hexS c m (MB.tensorObj x y))
    (mapIso3 ((regular MB).freePseudofunctor y) (H.hexS c m x))
    (MB.whiskerTensorRight (MB.assocCounitIso x c m).symm y).symm
    (MB.whiskerTensorLeft x (MB.assocUnitIso c m y))
    (MB.pentagonator.app x c m y)
    (mapIso3 ((regular MB).actBy x) (H.hexS c m y))
    (whiskerRightIso (MB.tensorHomIso (MB.tensorIdIso x c).symm (Iso.refl _)) _ ≪≫
      MB.assocNat (𝟙 x) (𝟙 c) (β.bApp m y)).inv
    (MB.assocNat (β.bApp c x) (𝟙 m) (𝟙 y) ≪≫ whiskerLeftIso _
      (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso m y)))
    (MB.tensorInterchange (β.bApp c x) (β.bApp m y)).hom
    (MB.pentagonator.leftMate c x m y)
    (MB.assocInvNat (𝟙 c) (𝟙 x) (β.bApp m y) ≪≫
      whiskerLeftIso _ (MB.tensorHomIso (MB.tensorIdIso c x) (Iso.refl _))).inv
    (MB.assocNat (𝟙 c) (β.bApp m x) (𝟙 y))
    (MB.pentagonator.rightMate x c y m) (MB.assocNat (𝟙 x) (β.bApp c y) (𝟙 m))
    (whiskerRightIso (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso y m).symm) _ ≪≫
      MB.assocInvNat (β.bApp c x) (𝟙 y) (𝟙 m)).hom
    (MB.pentagonator.conjApp c x y m).inv
    (mapIso3 ((regular MB).freePseudofunctor m) (H.hexR c x y)).inv
    (MB.whiskerTensorRight (MB.assocCounitIso c x y).symm m).inv
    (mapIso3 ((regular MB).actBy c) (H.hexR m x y)).inv
    (MB.whiskerTensorLeft c (MB.assocUnitIso x y m))
    (shuffleSides_eq H hsh22 c m x y)
    (MB.pentagonator.conjApp c m x y) J₀ (MB.assocCounitIso (MB.tensorObj c m) x y).hom
    (MB.assocCounitIso c (MB.tensorObj m x) y).hom
    (MB.whiskerTensorLeft c (MB.assocCounitIso m x y).symm).inv
    (MB.assocUnitIso x y (MB.tensorObj c m)) uP (MB.assocCounitIso (MB.tensorObj x y) c m)
    (MB.assocUnitIso x (MB.tensorObj y c) m) d
    (pairMate_cancel c m x y) (pairJoinMate c m x y)
    (pairEnd_triangle m (MB.tensorObj x y) c)
    φ ηy ?_ τ mg (pairSplit_image H c m x y) Z Ji εx (pairJoinSquare c m x y)
    nat ?_ E ?_ Φc ?_ splQ θ (pairBraid_shuffled H c m x y hsh31) cmp ?_
  · exact core_appendLeg_map ((regular MB).actBy x) (MB.assocUnitIso y c m)
      (MB.assocCounitIso y c m) (MB.assocAdjunction y c m) rfl rfl (H.hexS c m y)
  · exact actAppNat_id_inv β x c (β.bApp m y)
  · refine (braidSplit_inv H (MB.tensorObj c m) x y).trans ?_
    dsimp only [i₁, bA, a, b₀, j', bb]
    bicategory
  · dsimp only [Φc, hexComparison, actApp, i, bb, ru, bG, aT, Bm]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  · rw [whiskerTensorRight_eq]
    exact pairComparison_opened (regular MB) H c x y m

/-- **The comparison of two successive braidings, pasted with the comparison of the actions.** -/
theorem pairBraid_pairComparison (hsh31 : H.ShuffleThreeOne MB.pentagonator)
    (hsh22 : H.ShuffleTwoTwo MB.pentagonator) :
    (ModuleTwoFunctor.transportComparison (braidModuleTrans (MB.tensorObj x y) H)
        (braidSplitIso H x y) c m).hom =
      (pasteNat ((pairBraid H x y).comparison c m)
          (pairComparison (regular MB) H c x y m)).hom ≫
        ((regular MB).mergeRight c ((pairBraid H x y).trans.app m)
          ((pairTrans (regular MB) x y).app m)).hom ▷
          (regularAct (MB.tensorObj x y) H).χApp c m := by
  let i := MB.assocInvApp c m (MB.tensorObj x y)
  let T := MB.assocInvApp (MB.tensorObj c m) x y ≫
    MB.tensorHom (β.bApp (MB.tensorObj c m) x) (𝟙 y) ≫ MB.assocApp x (MB.tensorObj c m) y
  let b₀ := MB.tensorHom (𝟙 x) (β.bApp (MB.tensorObj c m) y)
  let j' := MB.assocInvApp x y (MB.tensorObj c m)
  let N := (MB.assocInvApp c x (MB.tensorObj y m) ≫
    MB.tensorHom (β.bApp c x) (𝟙 (MB.tensorObj y m)) ≫ MB.assocApp x c (MB.tensorObj y m)) ≫
      MB.tensorHom (𝟙 x) (actApp β y c m)
  let U := MB.assocInvApp c (MB.tensorObj x y) m ≫
    MB.tensorHom (β.bApp c (MB.tensorObj x y)) (𝟙 m) ≫ MB.assocApp (MB.tensorObj x y) c m
  let jP := actInvApp (regular MB) (MB.tensorObj x y) c m
  let aP := (regular MB).actHom (MB.assocApp x y c) (𝟙 m)
  let Pc := MB.tensorHom (𝟙 c) (MB.assocInvApp x y m)
  let Θ := MB.tensorHom (𝟙 c) (pairBraidApp β x y m)
  let W := MB.tensorHom (𝟙 c) (pairBraidApp β x y m ≫ MB.assocInvApp x y m)
  let θ' : i ≫ T ≫ b₀ ≅ Θ ≫ N := (pairBraid H x y).comparison c m
  let cmp : N ≫ j' ≅ Pc ≫ U := pairComparison (regular MB) H c x y m
  let mg : Θ ≫ Pc ⟶ W :=
    ((regular MB).mergeRight c (pairBraidApp β x y m) (MB.assocInvApp x y m)).hom
  let θc : i ≫ (T ≫ b₀) ≫ j' ⟶ W ≫ U := (pasteNat θ' cmp).hom ≫ mg ▷ U
  let L : i ≫ (T ≫ b₀) ≫ j' ⟶ W ≫ U :=
    (ModuleTwoFunctor.transportComparison (braidModuleTrans (MB.tensorObj x y) H)
      (braidSplitIso H x y) c m).hom
  have h : L ▷ (jP ≫ aP) = θc ▷ (jP ≫ aP) := by
    refine (pairBraid_pairComparison_aux H c m x y hsh31 hsh22).trans ?_
    refine congrArg (fun z => z ▷ (jP ≫ aP)) ?_
    dsimp only [θc, θ', cmp, mg, pairBraidCell]
    simp only [pasteNat, Iso.trans_hom, Iso.symm_hom]
    erw [whiskerLeftIso_hom, whiskerRightIso_hom]
    dsimp only [i, b₀, j', T, U, N, Θ, Pc, W, actApp]
    bicategory
  have h' : L = θc := (postcompEquivalenceOfIso (pairEndUnit (regular MB) x y c m)
    (pairEndCounit (regular MB) x y c m) _).functor.map_injective h
  exact h'

end FarTopology.Fusion

end
