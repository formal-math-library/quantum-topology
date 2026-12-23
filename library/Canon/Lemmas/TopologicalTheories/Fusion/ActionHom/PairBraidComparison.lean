/-
The comparison of two successive braidings in open cells.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaHexagon
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.EvalComparison
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairDescent

/-!
# The comparison of two successive braidings

* `FarTopology.Fusion.pairBraid_comparison`: the comparison of `pairBraid` with the composites
  opened: the first part of the shuffle, the hexagonator under the action, and the square of the
  first commutation at the second braiding.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

section Plain

variable {D : Type*} [Bicategory D] {o t p k s₃ s₄ v t₅ : D} {i : o ⟶ p} {b₀ : p ⟶ k}
  {Nh S : o ⟶ s₃} {N : s₃ ⟶ t} {Px : t ⟶ p} {gt : t ⟶ t₅} {g' : s₃ ⟶ s₄} {N' : s₄ ⟶ t₅}
  {Gy Q : t₅ ⟶ k} {Θ : o ⟶ s₄}

/-- The comparison of a composite, with its factors opened. -/
theorem core_pairBraid_expand (m : i ⟶ (Nh ≫ N) ≫ Px) (spl : Nh ≅ S)
    (μ : i ⟶ (S ≫ N) ≫ Px) (hm : m ≫ spl.hom ▷ N ▷ Px = μ) (I : Px ≫ b₀ ⟶ gt ≫ Gy)
    (splQ : Gy ⟶ Q) (φ : Px ≫ b₀ ⟶ gt ≫ Q) (hφ : I ≫ gt ◁ splQ = φ)
    (n : N ≫ gt ⟶ g' ≫ N') (mg : Nh ≫ g' ⟶ Θ) :
    (𝟙 (i ≫ b₀) ⊗≫ m ▷ b₀ ⊗≫ (Nh ≫ N) ◁ I ⊗≫ Nh ◁ n ▷ Gy ⊗≫ mg ▷ (N' ≫ Gy) ⊗≫
          𝟙 (Θ ≫ N' ≫ Gy)) ⊗≫ (Θ ≫ N') ◁ splQ ⊗≫ 𝟙 (Θ ≫ N' ≫ Q) =
      𝟙 (i ≫ b₀) ⊗≫ μ ▷ b₀ ⊗≫ (S ≫ N) ◁ φ ⊗≫ S ◁ n ▷ Q ⊗≫
        (spl.inv ▷ g' ≫ mg) ▷ (N' ≫ Q) ⊗≫ 𝟙 (Θ ≫ N' ≫ Q) := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ (m ≫ spl.hom ▷ N ▷ Px) ▷ b₀ ⊗≫ (S ≫ N) ◁ φ ⊗≫
          (S ◁ (n ▷ Q) ≫ spl.inv ▷ ((g' ≫ N') ≫ Q)) ⊗≫ mg ▷ (N' ≫ Q) ⊗≫ 𝟙 _ := by
      rw [hm]; bicategory
    _ = 𝟙 _ ⊗≫ m ▷ b₀ ⊗≫ (spl.hom ▷ N ▷ Px) ▷ b₀ ⊗≫
          ((S ◁ (N ◁ φ)) ≫ spl.inv ▷ (N ≫ gt ≫ Q)) ⊗≫ Nh ◁ n ▷ Q ⊗≫
          mg ▷ (N' ≫ Q) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ m ▷ b₀ ⊗≫ (spl.hom ≫ spl.inv) ▷ (N ≫ Px ≫ b₀) ⊗≫
          Nh ◁ (N ◁ φ) ⊗≫ Nh ◁ n ▷ Q ⊗≫ mg ▷ (N' ≫ Q) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ m ▷ b₀ ⊗≫ Nh ◁ N ◁ I ⊗≫
          Nh ◁ ((N ≫ gt) ◁ splQ ≫ n ▷ Q) ⊗≫ mg ▷ (N' ≫ Q) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, ← hφ]; bicategory
    _ = 𝟙 _ ⊗≫ m ▷ b₀ ⊗≫ Nh ◁ N ◁ I ⊗≫ Nh ◁ n ▷ Gy ⊗≫
          ((Nh ≫ g') ◁ (N' ◁ splQ) ≫ mg ▷ (N' ≫ Q)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The pasting of a comparison after an evaluation with the image of a comparison. -/
theorem core_compExpand {e : D} {l : o ⟶ e} {r : e ⟶ p} (E : l ≫ r ≅ (Nh ≫ N) ≫ Px)
    (J : Px ≫ b₀ ≅ gt ≫ Gy)
    (n : g' ≫ N' ≅ N ≫ gt) (mg : Nh ≫ g' ⟶ Θ) :
    (α_ l r b₀).hom ≫ (pasteNat (E ≪≫ α_ Nh N Px)
        (α_ N Px b₀ ≪≫ whiskerLeftIso N J ≪≫ (α_ N gt Gy).symm ≪≫
          whiskerRightIso n.symm Gy ≪≫ α_ g' N' Gy)).hom ≫ mg ▷ (N' ≫ Gy) =
      𝟙 ((l ≫ r) ≫ b₀) ⊗≫ E.hom ▷ b₀ ⊗≫ (Nh ≫ N) ◁ J.hom ⊗≫ Nh ◁ n.inv ▷ Gy ⊗≫
        mg ▷ (N' ≫ Gy) ⊗≫ 𝟙 (Θ ≫ N' ≫ Gy) := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end Plain

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  {β : Braiding MB.toTensorAssociator} (H : Hexagonators β) (c m x y : B)

/-- The action of an object on a commutation as three factors. -/
abbrev splitActApp (β : Braiding MB.toTensorAssociator) (a b d e : B) :
    MB.tensorHom (𝟙 a) (actApp β b d e) ≅
      MB.tensorHom (𝟙 a) (MB.assocInvApp d b e) ≫
        MB.tensorHom (𝟙 a) (MB.tensorHom (β.bApp d b) (𝟙 e)) ≫
          MB.tensorHom (𝟙 a) (MB.assocApp b d e) :=
  actBySplit (regular MB) β a b d e

/-- The composite of the actions at `c` of the two braidings. -/
abbrev pairBraidMerge (β : Braiding MB.toTensorAssociator) (c m x y : B) :
    (MB.tensorHom (𝟙 c) (MB.assocInvApp m x y) ≫
        MB.tensorHom (𝟙 c) (MB.tensorHom (β.bApp m x) (𝟙 y)) ≫
          MB.tensorHom (𝟙 c) (MB.assocApp x m y)) ≫
        MB.tensorHom (𝟙 c) (MB.tensorHom (𝟙 x) (β.bApp m y)) ⟶
      MB.tensorHom (𝟙 c) (pairBraidApp β x y m) :=
  (splitActApp β c x m y).inv ▷ _ ≫
    ((regular MB).mergeRight c (actApp β x m y) (MB.tensorHom (𝟙 x) (β.bApp m y))).hom

/-- The hexagonator at `(c, m, y)` under the action of `x`, with an associator appended. -/
abbrev actHexTail :
    MB.tensorHom (𝟙 x) (MB.assocInvApp c m y) ≫
        MB.tensorHom (𝟙 x) (β.bApp (MB.tensorObj c m) y) ⟶
      MB.tensorHom (𝟙 x) (MB.tensorHom (𝟙 c) (β.bApp m y)) ≫
        MB.tensorHom (𝟙 x) (MB.assocInvApp c y m) ≫
        MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 m)) ≫
        MB.tensorHom (𝟙 x) (MB.assocApp y c m) :=
  (appendLeg (((regular MB).actBy x).mapCounitIso (MB.assocCounitIso y c m))
    (mapIso3 ((regular MB).actBy x) (H.hexS c m y))).hom

/-- The comparison of two successive braidings, with the composites named. -/
abbrev pairBraidCell :
    (MB.assocInvApp c m (MB.tensorObj x y) ≫ actApp β x (MB.tensorObj c m) y) ≫
        MB.tensorHom (𝟙 x) (β.bApp (MB.tensorObj c m) y) ⟶
      MB.tensorHom (𝟙 c) (pairBraidApp β x y m) ≫ actApp β x c (MB.tensorObj y m) ≫
        MB.tensorHom (𝟙 x) (actApp β y c m) :=
  (α_ _ _ _).hom ≫ ((pairBraid H x y).comparison c m).hom

/-- The mate of the associativity cell at `x`, with the action at `c` opened. -/
abbrev openMate :
    MB.assocInvApp c m (MB.tensorObj x y) ≫ actApp β x (MB.tensorObj c m) y ⟶
      ((MB.tensorHom (𝟙 c) (MB.assocInvApp m x y) ≫
        MB.tensorHom (𝟙 c) (MB.tensorHom (β.bApp m x) (𝟙 y)) ≫
          MB.tensorHom (𝟙 c) (MB.assocApp x m y)) ≫
          actApp β x c (MB.tensorObj m y)) ≫ MB.tensorHom (𝟙 x) (MB.assocInvApp c m y) :=
  (evalMate H c m x y).hom ≫ (splitActApp β c x m y).hom ▷
    actApp β x c (MB.tensorObj m y) ▷ MB.tensorHom (𝟙 x) (MB.assocInvApp c m y)

/-- The comparison of two successive braidings. -/
theorem pairBraid_comparison :
    pairBraidCell H c m x y ⊗≫
        (MB.tensorHom (𝟙 c) (pairBraidApp β x y m) ≫ actApp β x c (MB.tensorObj y m)) ◁
          (splitActApp β x y c m).hom ⊗≫
        𝟙 (MB.tensorHom (𝟙 c) (pairBraidApp β x y m) ≫ actApp β x c (MB.tensorObj y m) ≫
          MB.tensorHom (𝟙 x) (MB.assocInvApp c y m) ≫
          MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 m)) ≫
          MB.tensorHom (𝟙 x) (MB.assocApp y c m)) =
      𝟙 ((MB.assocInvApp c m (MB.tensorObj x y) ≫ actApp β x (MB.tensorObj c m) y) ≫
          MB.tensorHom (𝟙 x) (β.bApp (MB.tensorObj c m) y)) ⊗≫
        openMate H c m x y ▷ MB.tensorHom (𝟙 x) (β.bApp (MB.tensorObj c m) y) ⊗≫
        ((MB.tensorHom (𝟙 c) (MB.assocInvApp m x y) ≫
        MB.tensorHom (𝟙 c) (MB.tensorHom (β.bApp m x) (𝟙 y)) ≫
          MB.tensorHom (𝟙 c) (MB.assocApp x m y)) ≫ actApp β x c (MB.tensorObj m y))
            ◁ actHexTail H c m x y ⊗≫
        (MB.tensorHom (𝟙 c) (MB.assocInvApp m x y) ≫
        MB.tensorHom (𝟙 c) (MB.tensorHom (β.bApp m x) (𝟙 y)) ≫
          MB.tensorHom (𝟙 c) (MB.assocApp x m y)) ◁ (actAppNat β x (𝟙 c) (β.bApp m y)).inv ▷
          (MB.tensorHom (𝟙 x) (MB.assocInvApp c y m) ≫
            MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 m)) ≫
            MB.tensorHom (𝟙 x) (MB.assocApp y c m)) ⊗≫
        pairBraidMerge β c m x y ▷ (actApp β x c (MB.tensorObj y m) ≫
          MB.tensorHom (𝟙 x) (MB.assocInvApp c y m) ≫
          MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 m)) ≫
          MB.tensorHom (𝟙 x) (MB.assocApp y c m)) ⊗≫
        𝟙 (MB.tensorHom (𝟙 c) (pairBraidApp β x y m) ≫ actApp β x c (MB.tensorObj y m) ≫
          MB.tensorHom (𝟙 x) (MB.assocInvApp c y m) ≫
          MB.tensorHom (𝟙 x) (MB.tensorHom (β.bApp c y) (𝟙 m)) ≫
          MB.tensorHom (𝟙 x) (MB.assocApp y c m)) := by
  let b₀ := MB.tensorHom (𝟙 x) (β.bApp (MB.tensorObj c m) y)
  let Px := MB.tensorHom (𝟙 x) (MB.assocInvApp c m y)
  let gt := MB.tensorHom (𝟙 x) (MB.tensorHom (𝟙 c) (β.bApp m y))
  let Gy := MB.tensorHom (𝟙 x) (actApp β y c m)
  let N' := actApp β x c (MB.tensorObj y m)
  let A := regular MB
  let I : Px ≫ b₀ ⟶ gt ≫ Gy :=
    ((A.actBy x).mapComp (MB.assocInvApp c m y) (β.bApp (MB.tensorObj c m) y)).inv ≫
      (A.actBy x).map₂ (hexComparison y H c m).hom ≫
        ((A.actBy x).mapComp (MB.tensorHom (𝟙 c) (β.bApp m y)) (actApp β y c m)).hom
  have hφ : I ≫ gt ◁ (splitActApp β x y c m).hom = actHexTail H c m x y := by
    refine Eq.trans ?_ (map_appendLeg (A.actBy x) (MB.assocCounitIso y c m) (H.hexS c m y))
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  let ev : MB.assocInvApp c m (MB.tensorObj x y) ≫ actApp β x (MB.tensorObj c m) y ⟶
      (MB.tensorHom (𝟙 c) (actApp β x m y) ≫ actApp β x c (MB.tensorObj m y)) ≫ Px :=
    (evalMate H c m x y).hom
  let Mg : MB.tensorHom (𝟙 c) (actApp β x m y) ≫
      MB.tensorHom (𝟙 c) (MB.tensorHom (𝟙 x) (β.bApp m y)) ⟶
        MB.tensorHom (𝟙 c) (pairBraidApp β x y m) :=
    ((regular MB).mergeRight c (actApp β x m y) (MB.tensorHom (𝟙 x) (β.bApp m y))).hom
  have h := core_pairBraid_expand (b₀ := b₀) ev (splitActApp β c x m y) (openMate H c m x y) rfl
    I (splitActApp β x y c m).hom (actHexTail H c m x y) hφ
    (actAppNat β x (𝟙 c) (β.bApp m y)).inv Mg
  have e : pairBraidCell H c m x y =
      𝟙 _ ⊗≫ ev ▷ b₀ ⊗≫
        (MB.tensorHom (𝟙 c) (actApp β x m y) ≫ actApp β x c (MB.tensorObj m y)) ◁ I ⊗≫
        MB.tensorHom (𝟙 c) (actApp β x m y) ◁ (actAppNat β x (𝟙 c) (β.bApp m y)).inv ▷ Gy ⊗≫
        Mg ▷ (N' ≫ Gy) ⊗≫
        𝟙 (MB.tensorHom (𝟙 c) (pairBraidApp β x y m) ≫ N' ≫ Gy) := by
    unfold pairBraidCell
    rw [show ((pairBraid H x y).comparison c m).hom = _ from
      ModuleTwoFunctor.Transformation.compComparison_hom ((regularAct x H).evalHom y)
        (ModuleTwoFunctor.Transformation.postWhisker (braidModuleTrans y H) (regularAct x H)) c m]
    rw [show ((regularAct x H).evalHom y).comparison c m = _ from
      evalComparison_regularAct H c m x y]
    exact core_compExpand (evalMate H c m x y)
      (((A.actBy x).mapComp (MB.assocInvApp c m y) (β.bApp (MB.tensorObj c m) y)).symm ≪≫
        (A.actBy x).map₂Iso ((braidModuleTrans y H).comparison c m) ≪≫
        (A.actBy x).mapComp (MB.tensorHom (𝟙 c) (β.bApp m y)) (actApp β y c m))
      (actAppNat β x (𝟙 c) (β.bApp m y)) Mg
  rw [e]
  refine Eq.trans ?_ (h.trans ?_) <;> bicategory

end FarTopology.Fusion

end
