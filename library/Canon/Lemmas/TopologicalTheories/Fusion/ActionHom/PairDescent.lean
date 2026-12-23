/-
Two successive alpha inductions are reached from a free module endofunctor.
-/
import Canon.Lemmas.Bicategory.OmegaStarNaturality
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Evaluation
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.Regular
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.HigherFusion.FusionTwo.ModuleWhiskering

/-!
# Two successive actions out of a free module endofunctor

For objects `x`, `y` of a braided monoidal bicategory the comparison of `x ⊗ -` at `(m, y)`
followed by `x ⊗ β` is a module transformation from the free module endofunctor at `x ⊗ y` to the
composite of alpha induction at `y` and at `x`. Followed by the joins it is, by the hexagonator,
the braiding with `x ⊗ y`.

* `FarTopology.Fusion.pairBraid`: the module transformation.
* `FarTopology.Fusion.braidSplitIso`: the modification.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.ModuleTwoFunctor
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  {β : Braiding MB.toTensorAssociator} (H : Hexagonators β) (x y : B)

/-- **Two successive alpha inductions from the free module endofunctor at `x ⊗ y`.** -/
def pairBraid : (ModuleTwoCategory.regular MB).freeFunctor (MB.tensorObj x y) ⟶
    (regularAct y H).comp (regularAct x H) :=
  (regularAct x H).evalHom y ≫
    Transformation.postWhisker (braidModuleTrans y H) (regularAct x H)

/-- The component of `pairBraid`. -/
abbrev pairBraidApp (β : Braiding MB.toTensorAssociator) (x y m : B) :
    MB.tensorObj m (MB.tensorObj x y) ⟶ MB.tensorObj x (MB.tensorObj y m) :=
  actApp β x m y ≫ MB.tensorHom (𝟙 x) (β.bApp m y)

/-- The components are equivalences. -/
theorem isEquivalence_pairBraid_app (m : B) :
    Bicategory.IsEquivalence ((pairBraid H x y).trans.app m) :=
  (isEquivalence_actApp β x m y).comp (SymBicatGeneral.isEquivalence_pseudofunctor_map
    ((ModuleTwoCategory.regular MB).actBy x) (isEquivalence_bApp β m y))

/-- The hexagonator after an associator, with a cancelling pair inserted. -/
def hexSplit (m : B) :
    MB.assocApp m x y ≫ β.bApp m (MB.tensorObj x y) ≅
      (MB.tensorHom (β.bApp m x) (𝟙 y) ≫ MB.assocApp x m y ≫
        MB.tensorHom (𝟙 x) (β.bApp m y)) ≫ MB.assocInvApp x y m :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (MB.assocUnitIso x y m) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (α_ _ _ _ ≪≫ H.hexR m x y) (MB.assocInvApp x y m)

/-- The braiding with `x ⊗ y` split by the hexagonator. -/
def braidSplit (m : B) :
    β.bApp m (MB.tensorObj x y) ≅ pairBraidApp β x y m ≫ MB.assocInvApp x y m :=
  (λ_ _).symm ≪≫ whiskerRightIso (MB.assocCounitIso m x y).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (hexSplit H x y m) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm)
      (MB.assocInvApp x y m)

/-- The legs of a pasting change on the outside only. -/
theorem legsComm_pasteNat {D : Type*} [Bicategory D] {a b c a' b' c' : D} {u u₂ : a ⟶ a'}
    {v v₂ : b ⟶ b'} {w w₂ : c ⟶ c'} {p : a ⟶ b} {p' : a' ⟶ b'} {q : b ⟶ c} {q' : b' ⟶ c'}
    {n : u ≫ p' ≅ p ≫ v} {n₂ : u₂ ≫ p' ≅ p ≫ v₂} {m : v ≫ q' ≅ q ≫ w}
    {m₂ : v₂ ≫ q' ≅ q ≫ w₂} {r : u ⟶ u₂} {s : v ⟶ v₂} {t : w ⟶ w₂}
    (h₁ : LegsComm n n₂ r s) (h₂ : LegsComm m m₂ s t) :
    LegsComm (pasteNat n m) (pasteNat n₂ m₂) r t := by
  unfold LegsComm at *
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (r ▷ p' ≫ n₂.hom) ▷ q' ⊗≫ p ◁ m₂.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ q' ⊗≫ p ◁ (s ▷ q' ≫ m₂.hom) ⊗≫ 𝟙 _ := by rw [h₁]; bicategory
    _ = _ := by rw [h₂]; bicategory

/-- The splitting is natural. -/
theorem braidSplit_naturality {m m' : B} (g : m ⟶ m') :
    SquareComm (β.bNat g (𝟙 (MB.tensorObj x y)))
      (pasteNat (pasteNat
          ((ModuleTwoFunctor.evalTrans (regularAct x H) y).naturality g)
          (((ModuleTwoCategory.regular MB).actBy x).mapSquare (β.bNat g (𝟙 y))))
        (assocInvIdNat (ModuleTwoCategory.regular MB) x y g))
      (braidSplit H x y m).hom (braidSplit H x y m').hom := by
  have hR : SquareComm _ _ (H.hexR m x y).hom (H.hexR m' x y).hom :=
    H.hexR_naturality g (𝟙 x) (𝟙 y)
  have hu := TensorAssociator.assocUnitIso_squareComm MB.toTensorAssociator (𝟙 x) (𝟙 y) g
  have hc := TensorAssociator.assocCounitIso_squareComm MB.toTensorAssociator g (𝟙 x) (𝟙 y)
  have hq : SquareComm _ _ (hexSplit H x y m).hom (hexSplit H x y m').hom :=
    ((SquareComm.inv _ _ (SquareComm.rightUnitor_hom _)).comp
      ((hu.whiskerLeft _).comp ((SquareComm.associator_inv _ _ _).comp
        (((SquareComm.associator_hom _ _ _).comp hR).whiskerRight _))))
  have h₀ : SquareComm _ _ (braidSplit H x y m).hom (braidSplit H x y m').hom :=
    (SquareComm.leftUnitor_inv _).comp <| ((SquareComm.inv _ _ hc).whiskerRight _).comp <|
    (SquareComm.associator_hom _ _ _).comp <| (hq.whiskerLeft _).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    (((SquareComm.associator_inv _ _ _).whiskerLeft _).comp
      (SquareComm.associator_inv _ _ _)).whiskerRight _
  let r : MB.tensorHom g (MB.tensorHom (𝟙 x) (𝟙 y)) ≅ MB.tensorHom g (𝟙 (MB.tensorObj x y)) :=
    MB.tensorHomIso (Iso.refl g) (MB.tensorIdIso x y)
  let t : MB.tensorHom (MB.tensorHom (𝟙 x) (𝟙 y)) g ≅ MB.tensorHom (𝟙 (MB.tensorObj x y)) g :=
    MB.tensorHomIso (MB.tensorIdIso x y) (Iso.refl g)
  refine SquareComm.of_legsComm_iso r t ?_ ?_ h₀
  · exact β.hom.naturality_naturality (f := g ×ₘ MB.tensorHom (𝟙 x) (𝟙 y))
      (g := g ×ₘ 𝟙 (MB.tensorObj x y)) (𝟙 g ×ₘ (MB.tensorIdIso x y).hom)
  · refine legsComm_pasteNat (legsComm_pasteNat (s := 𝟙 _) ?_ ?_) ?_ (s := 𝟙 _)
    · unfold LegsComm
      have hr : r.hom ≫ (ModuleTwoFunctor.evalLeg (regularAct x H) y g).hom = 𝟙 _ := by
        change MB.tensor.map₂ (f := g ×ₘ MB.tensorHom (𝟙 x) (𝟙 y))
            (g := g ×ₘ 𝟙 (MB.tensorObj x y)) (𝟙 g ×ₘ (MB.tensorIdIso x y).hom) ≫
          MB.tensor.map₂ (f := g ×ₘ 𝟙 (MB.tensorObj x y))
            (g := g ×ₘ MB.tensorHom (𝟙 x) (𝟙 y))
            (𝟙 g ×ₘ (((ModuleTwoCategory.regular MB).actBy x).mapId y).inv) = _
        rw [show (((ModuleTwoCategory.regular MB).actBy x).mapId y).inv =
          (MB.tensorIdIso x y).inv from congrArg Iso.inv
            (Iso.ext (actBy_mapId (ModuleTwoCategory.regular MB) x y) :
              ((ModuleTwoCategory.regular MB).actBy x).mapId y = MB.tensorIdIso x y),
          ← PrelaxFunctor.map₂_comp]
        refine Eq.trans (congrArg MB.tensor.map₂ ?_) (MB.tensor.map₂_id _)
        exact Prod.ext (Category.id_comp _) (MB.tensorIdIso x y).hom_inv_id
      change r.hom ▷ _ ≫ ((ModuleTwoFunctor.evalLeg (regularAct x H) y g).hom ▷ _ ≫
        (actAppNat β x g (𝟙 y)).hom) = _
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (fun z => z ≫ _) ((comp_whiskerRight _ _ _).symm.trans
        ((congrArg (fun z => z ▷ _) hr).trans (id_whiskerRight _ _)))).trans ?_
      rw [Bicategory.whiskerLeft_id, Category.comp_id]
      exact Category.id_comp _
    · erw [(ModuleTwoCategory.regular MB).actBy_mapSquare]
      unfold LegsComm
      rw [id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id]
      rfl
    · unfold LegsComm
      rw [id_whiskerRight, Category.id_comp]
      rfl

/-- **The braiding with `x ⊗ y` is two successive braidings and a join.** -/
def braidSplitIso : (braidModuleTrans (MB.tensorObj x y) H).trans ≅
    (pairBraid H x y).trans ≫ pairTrans (ModuleTwoCategory.regular MB) x y :=
  Pseudofunctor.StrongTrans.isoMk (fun m => braidSplit H x y m) fun {m m'} g => by
    have e₁ : ((pairBraid H x y).trans ≫
          pairTrans (ModuleTwoCategory.regular MB) x y).naturality g =
        pasteNat (pasteNat ((ModuleTwoFunctor.evalTrans (regularAct x H) y).naturality g)
            (((ModuleTwoCategory.regular MB).actBy x).mapSquare (β.bNat g (𝟙 y))))
          (assocInvIdNat (ModuleTwoCategory.regular MB) x y g) :=
      (naturality_comp_eq_pasteNat (pairBraid H x y).trans
        (pairTrans (ModuleTwoCategory.regular MB) x y) g).trans
        (congrArg (fun n => pasteNat n _) (naturality_comp_eq_pasteNat
          ((regularAct x H).evalHom y).trans
          (Transformation.postWhisker (braidModuleTrans y H) (regularAct x H)).trans g))
    exact (congrArg (fun n => _ ≫ Iso.hom n) e₁).trans (braidSplit_naturality H x y g)

end FarTopology.Fusion

end
