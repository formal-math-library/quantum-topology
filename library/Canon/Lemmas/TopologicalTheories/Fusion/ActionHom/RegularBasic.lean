/-
The hexagonator is natural in all three variables.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.Regular
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Comparison

/-!
# The hexagonator comparisons in three variables

The comparisons of the braiding with a varying object are natural, and read along a 1-morphism
this is the compatibility of the braiding with the two actions of a 1-morphism.

* `FarTopology.Fusion.hexComparison_naturality₃`: naturality in three variables.
* `FarTopology.Fusion.core_braidComparison`: the compatibility over plain cells.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Plain

variable {B : Type u} [Bicategory.{w, v} B]

/-- The comparison of two composites out of the naturality cube of the hexagonator. -/
theorem core_braidComparison {a₀ s t q a₀' s' t' q' : B} {A : a₀ ⟶ s} {Bt : s ⟶ t} {Q : a₀ ⟶ q}
    {W : q ⟶ t} {A' : a₀' ⟶ s'} {Bt' : s' ⟶ t'} {Q' : a₀' ⟶ q'} {W' : q' ⟶ t'} {u : a₀ ⟶ a₀'}
    {w w₀ : s ⟶ s'} {v v₀ : t ⟶ t'} {r : q ⟶ q'} {Z Z' : a₀ ⟶ q'}
    (nA : u ≫ A' ≅ A ≫ w) (nB : w ≫ Bt' ≅ Bt ≫ v) (nB₀ : w₀ ≫ Bt' ≅ Bt ≫ v₀)
    (nQ : u ≫ Q' ≅ Q ≫ r) (nW : r ≫ W' ≅ W ≫ v) (hx : A ≫ Bt ≅ Q ≫ W)
    (hx' : A' ≫ Bt' ≅ Q' ≫ W') (lw : w ≅ w₀) (lv : v₀ ≅ v) (mr : Q ≫ r ≅ Z)
    (mu : u ≫ Q' ≅ Z') (E : Z' ≅ Z)
    (hK : SquareComm (pasteNat nA nB) (pasteNat nQ nW) hx.hom hx'.hom)
    (ha : LegsComm nB₀ nB lw.inv lv.hom) (hb : nQ.hom ≫ mr.hom = mu.hom ≫ E.hom) :
    A ◁ nB₀.inv ≫ (pasteNat (nA ≪≫ whiskerLeftIso A lw).symm hx').hom ≫ mu.hom ▷ W' ≫
        E.hom ▷ W' =
      (pasteNat hx (whiskerLeftIso W lv ≪≫ nW.symm)).hom ≫ mr.hom ▷ W' := by
  unfold SquareComm at hK
  unfold LegsComm at ha
  have h₁ : nB₀.inv ≫ lw.inv ▷ Bt' = Bt ◁ lv.hom ≫ nB.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← ha, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [← comp_whiskerRight, ← hb]
  simp only [pasteNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv] at hK ⊢
  calc
    _ = 𝟙 (A ≫ Bt ≫ v₀) ⊗≫ A ◁ (nB₀.inv ≫ lw.inv ▷ Bt') ⊗≫ nA.inv ▷ Bt' ⊗≫ u ◁ hx'.hom ⊗≫
          nQ.hom ▷ W' ⊗≫ mr.hom ▷ W' := by bicategory
    _ = 𝟙 (A ≫ Bt ≫ v₀) ⊗≫ A ◁ (Bt ◁ lv.hom ≫ nB.inv) ⊗≫ nA.inv ▷ Bt' ⊗≫ u ◁ hx'.hom ⊗≫
          nQ.hom ▷ W' ⊗≫ Q ◁ 𝟙 (r ≫ W') ⊗≫ mr.hom ▷ W' := by rw [h₁]; bicategory
    _ = 𝟙 (A ≫ Bt ≫ v₀) ⊗≫ (A ≫ Bt) ◁ lv.hom ⊗≫ A ◁ nB.inv ⊗≫ nA.inv ▷ Bt' ⊗≫
          (u ◁ hx'.hom ≫ (α_ _ _ _).inv ≫ nQ.hom ▷ W' ≫ (α_ _ _ _).hom ≫ Q ◁ nW.hom ≫
            (α_ _ _ _).inv) ⊗≫ Q ◁ nW.inv ⊗≫ mr.hom ▷ W' := by
      rw [← nW.hom_inv_id]; bicategory
    _ = 𝟙 (A ≫ Bt ≫ v₀) ⊗≫ (A ≫ Bt) ◁ lv.hom ⊗≫ A ◁ nB.inv ⊗≫
          (nA.inv ≫ nA.hom) ▷ Bt' ⊗≫ A ◁ nB.hom ⊗≫ hx.hom ▷ v ⊗≫ Q ◁ nW.inv ⊗≫ mr.hom ▷ W' := by
      rw [hK]; bicategory
    _ = 𝟙 (A ≫ Bt ≫ v₀) ⊗≫ (A ≫ Bt) ◁ lv.hom ⊗≫ A ◁ (nB.inv ≫ nB.hom) ⊗≫
          hx.hom ▷ v ⊗≫ Q ◁ nW.inv ⊗≫ mr.hom ▷ W' := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (A ≫ Bt ≫ v₀) ⊗≫ ((A ≫ Bt) ◁ lv.hom ≫ hx.hom ▷ v) ⊗≫ Q ◁ nW.inv ⊗≫ mr.hom ▷ W' := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Plain

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)

/-- The hexagonator comparisons are natural in three variables. -/
theorem hexComparison_naturality₃ {c c' m m' x x' : B} (g : c ⟶ c') (y : m ⟶ m') (h : x ⟶ x') :
    SquareComm (pasteNat (MB.assocInvNat g y h) (β.bNat (MB.tensorHom g y) h))
      (pasteNat (MB.tensorNat (idNat g) (β.bNat y h))
        (Twist.twistNat (ModuleTwoCategory.regular MB) β g h y))
      (hexComparison x H c m).hom (hexComparison x' H c' m').hom := by
  have h₀ : SquareComm _ _ (H.hexS c m x).hom (H.hexS c' m' x').hom :=
    H.hexS_naturality g y h
  have hc : SquareComm (pasteNat (MB.assocInvNat h g y) (MB.assocNat h g y))
      (idNat (MB.tensorHom h (MB.tensorHom g y)))
      (MB.assocCounitIso x c m).hom (MB.assocCounitIso x' c' m').hom :=
    MB.associator.counit.hom.as.naturality ((h ×ₘ g) ×ₘ y)
  refine SquareComm.comp (((SquareComm.inv _ _ (SquareComm.rightUnitor_hom _)).comp
    (((SquareComm.inv _ _ hc).whiskerLeft _).comp
      (SquareComm.associator_inv _ _ _))).whiskerLeft _) ?_
  exact (SquareComm.associator_inv _ _ _).comp ((h₀.whiskerRight _).comp
    ((SquareComm.associator_hom _ _ _).comp ((SquareComm.associator_hom _ _ _).whiskerLeft _)))

end FarTopology.Fusion

end
