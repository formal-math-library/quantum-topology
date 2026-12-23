import Canon.Other.Proofs.Lemmas.Category.Bicategory.Layers

/-!
# Six factors with a cancelling pair in the middle

A composite of six 1-morphisms whose middle two cancel reads as a composite of three. Slides of the
two halves give the slide of the three when their slides of the cancelling pair cancel, and a
pseudofunctor respects the reading.

## Main definitions

* `Canon.cancelMiddle`: the reading as a composite of three.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u w' v' u'

variable {B : Type u} [Bicategory.{w, v} B]

variable {n₀ n₁ n₂ n₃ n₄ n₅ m₁ m₂ m₃ m₄ : B} {u : n₀ ⟶ n₁} {c : n₁ ⟶ n₂} {k : n₂ ⟶ n₃}
  {k' : n₃ ⟶ n₂} {e : n₂ ⟶ n₄} {l : n₄ ⟶ n₅} {u' : n₀ ⟶ m₁} {c' : m₁ ⟶ m₂} {a : m₂ ⟶ m₃}
  {a' : m₃ ⟶ m₂} {e' : m₂ ⟶ m₄} {l' : m₄ ⟶ n₅}

/-- A composite of six with a cancelling pair in the middle, read as a composite of three. -/
abbrev cancelMiddle (u : n₀ ⟶ n₁) (c : n₁ ⟶ n₂) (η : 𝟙 n₂ ≅ k ≫ k') (e : n₂ ⟶ n₄)
    (l : n₄ ⟶ n₅) : (u ≫ c ≫ k) ≫ k' ≫ e ≫ l ≅ u ≫ (c ≫ e) ≫ l :=
  α_ _ _ _ ≪≫ whiskerLeftIso u (α_ _ _ _ ≪≫
    whiskerLeftIso c ((α_ _ _ _).symm ≪≫ whiskerRightIso η.symm _ ≪≫ λ_ _) ≪≫ (α_ _ _ _).symm)

/-- Slides of both halves of such composites are the slide of the composites of three, as soon as
the slides of the cancelling pair cancel. -/
theorem cancelMiddle_slide {σ : n₁ ⟶ m₁} {σp : n₂ ⟶ m₂} {P : n₃ ⟶ m₃} {σ' : n₄ ⟶ m₄}
    {η : 𝟙 n₂ ≅ k ≫ k'} {η' : 𝟙 m₂ ≅ a ≫ a'} (U : u ≫ σ ≅ u') (Rc : c ≫ σp ≅ σ ≫ c')
    (A : k ≫ P ≅ σp ≫ a) (A' : BicatSquare k' a' P σp) (Es : BicatSquare e e' σp σ')
    (Us : BicatSquare l l' σ' (𝟙 n₅))
    (hA : (λ_ σp).inv ≫ η.hom ▷ σp ≫ (α_ _ _ _).hom ≫ k ◁ A'.inv ≫ (α_ _ _ _).inv ≫
      A.hom ▷ a' ≫ (α_ _ _ _).hom ≫ σp ◁ η'.inv ≫ (ρ_ σp).hom = 𝟙 σp) :
    whiskerLeftIso _ ((ρ_ _).symm ≪≫ (BicatSquare.paste A' (BicatSquare.paste Es Us)).symm) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (BicatSquare.comp (u := 𝟙 n₀) (f := u) (g := u') (U ≪≫ (λ_ u').symm)
          (BicatSquare.comp (u := σ) (f := c) (g := c') Rc
            (A : BicatSquare σp P k a)) ≪≫ λ_ _) _ =
      cancelMiddle u c η e l ≪≫
        threeLayers U (BicatSquare.comp (u := σ) (v := σp) (w := σ') Rc Es.symm)
          ((ρ_ l).symm ≪≫ Us.symm) ≪≫
        (cancelMiddle u' c' η' e' l').symm := by
  ext
  dsimp [threeLayers, whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ u ◁ c ◁ η.inv ▷ (e ≫ l) ⊗≫ u ◁ c ◁ e ◁ Us.inv ⊗≫ u ◁ c ◁ Es.inv ▷ l' ⊗≫
          u ◁ (Rc.hom ▷ (e' ≫ l') ≫ (σ ≫ c') ◁ 𝟙 _) ⊗≫
          (U.hom ▷ (c' ≫ 𝟙 _ ≫ e' ≫ l') ≫ u' ◁ c' ◁ η'.hom ▷ (e' ≫ l')) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ u ◁ c ◁ η.inv ▷ (e ≫ l) ⊗≫ u ◁ c ◁ e ◁ Us.inv ⊗≫ u ◁ c ◁ Es.inv ▷ l' ⊗≫
          u ◁ (Rc.hom ▷ (𝟙 _ ≫ e' ≫ l') ≫ (σ ≫ c') ◁ η'.hom ▷ (e' ≫ l')) ⊗≫
          U.hom ▷ (c' ≫ (a ≫ a') ≫ e' ≫ l') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange U.hom]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ c ◁ η.inv ▷ (e ≫ l) ⊗≫ u ◁ c ◁ e ◁ Us.inv ⊗≫ u ◁ c ◁ Es.inv ▷ l' ⊗≫
          u ◁ c ◁ ((ρ_ σp).inv ≫ σp ◁ η'.hom) ▷ (e' ≫ l') ⊗≫
          u ◁ Rc.hom ▷ ((a ≫ a') ≫ e' ≫ l') ⊗≫ U.hom ▷ (c' ≫ (a ≫ a') ≫ e' ≫ l') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange Rc.hom]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ c ◁ η.inv ▷ (e ≫ l) ⊗≫ u ◁ c ◁ e ◁ Us.inv ⊗≫ u ◁ c ◁ Es.inv ▷ l' ⊗≫
          u ◁ c ◁ ((λ_ σp).inv ≫ η.hom ▷ σp) ▷ (e' ≫ l') ⊗≫
          u ◁ c ◁ (k ◁ A'.inv) ▷ (e' ≫ l') ⊗≫ u ◁ c ◁ A.hom ▷ (a' ≫ e' ≫ l') ⊗≫
          u ◁ Rc.hom ▷ ((a ≫ a') ≫ e' ≫ l') ⊗≫ U.hom ▷ (c' ≫ (a ≫ a') ≫ e' ≫ l') ⊗≫ 𝟙 _ := by
      rw [show (ρ_ σp).inv ≫ σp ◁ η'.hom = (λ_ σp).inv ≫ η.hom ▷ σp ≫ (α_ _ _ _).hom ≫
          k ◁ A'.inv ≫ (α_ _ _ _).inv ≫ A.hom ▷ a' ≫ (α_ _ _ _).hom by
        rw [← cancel_mono (σp ◁ η'.inv ≫ (ρ_ σp).hom)]
        simp only [Category.assoc, hA]
        simp]
      bicategory
    _ = 𝟙 _ ⊗≫ u ◁ c ◁ η.inv ▷ (e ≫ l) ⊗≫
          u ◁ c ◁ ((𝟙 n₂ ◁ (e ◁ Us.inv ⊗≫ Es.inv ▷ l' ⊗≫ 𝟙 (σp ≫ e' ≫ l'))) ≫
            η.hom ▷ (σp ≫ e' ≫ l')) ⊗≫
          u ◁ c ◁ (k ◁ A'.inv) ▷ (e' ≫ l') ⊗≫ u ◁ c ◁ A.hom ▷ (a' ≫ e' ≫ l') ⊗≫
          u ◁ Rc.hom ▷ ((a ≫ a') ≫ e' ≫ l') ⊗≫ U.hom ▷ (c' ≫ (a ≫ a') ≫ e' ≫ l') ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ u ◁ c ◁ (η.inv ≫ η.hom) ▷ (e ≫ l) ⊗≫
          u ◁ c ◁ (k ≫ k') ◁ (e ◁ Us.inv ⊗≫ Es.inv ▷ l' ⊗≫ 𝟙 (σp ≫ e' ≫ l')) ⊗≫
          u ◁ c ◁ (k ◁ A'.inv) ▷ (e' ≫ l') ⊗≫ u ◁ c ◁ A.hom ▷ (a' ≫ e' ≫ l') ⊗≫
          u ◁ Rc.hom ▷ ((a ≫ a') ≫ e' ≫ l') ⊗≫ U.hom ▷ (c' ≫ (a ≫ a') ≫ e' ≫ l') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange η.hom]; bicategory
    _ = _ := by rw [Iso.inv_hom_id η]; bicategory

/-- A splitting used forwards and backwards between cancelling pairs cancels. -/
theorem splitting_cancel {σ : n₂ ⟶ m₂} {P : n₃ ⟶ m₃} (η : 𝟙 n₂ ≅ k ≫ k')
    (η' : 𝟙 m₂ ≅ a ≫ a') (β : P ≅ k' ≫ σ ≫ a) :
    (λ_ σ).inv ≫ η.hom ▷ σ ≫ (α_ _ _ _).hom ≫
      k ◁ (whiskerRightIso β a' ≪⊗≫ whiskerLeftIso (k' ≫ σ) η'.symm ≪⊗≫
        Iso.refl (k' ≫ σ)).inv ≫ (α_ _ _ _).inv ≫
      (whiskerLeftIso k β ≪⊗≫ whiskerRightIso η.symm (σ ≫ a) ≪⊗≫ Iso.refl (σ ≫ a)).hom ▷ a' ≫
      (α_ _ _ _).hom ≫ σ ◁ η'.inv ≫ (ρ_ σ).hom = 𝟙 σ := by
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ η.hom ▷ σ ⊗≫ k ◁ k' ◁ σ ◁ η'.hom ⊗≫ k ◁ (β.inv ≫ β.hom) ▷ a' ⊗≫
          η.inv ▷ (σ ≫ a) ▷ a' ⊗≫ σ ◁ η'.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ η.hom ▷ σ ⊗≫ ((k ≫ k') ◁ (σ ◁ η'.hom) ≫ η.inv ▷ (σ ≫ a ≫ a')) ⊗≫
          σ ◁ η'.inv ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id β]; bicategory
    _ = 𝟙 _ ⊗≫ (η.hom ≫ η.inv) ▷ σ ⊗≫ σ ◁ (η'.hom ≫ η'.inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id η, Iso.hom_inv_id η']; bicategory

/-- A pseudofunctor takes the cancelling reading to the cancelling reading. -/
theorem map₂Iso_cancelMiddle {C : Type u'} [Bicategory.{w', v'} C] (F : B ⥤ᵖ C)
    (η : 𝟙 n₂ ≅ k ≫ k') {h : n₁ ⟶ n₄} (p : c ≫ e ≅ h) :
    F.map₂Iso (cancelMiddle u c η e l ≪≫ whiskerLeftIso u (whiskerRightIso p l)) =
      (F.mapComp _ _) ≪≫ whiskerRightIso (map₃Iso F u c k).symm _ ≪≫
        whiskerLeftIso _ (map₃Iso F k' e l).symm ≪≫
        cancelMiddle (F.map u) (F.map c) ((F.mapId n₂).symm ≪≫ F.map₂Iso η ≪≫ F.mapComp k k')
          (F.map e) (F.map l) ≪≫
        whiskerLeftIso (F.map u)
          (whiskerRightIso ((F.mapComp c e).symm ≪≫ F.map₂Iso p) (F.map l)) ≪≫
        map₃Iso F u h l := by
  ext
  simp only [map₃Iso, cancelMiddle, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, BicatSquare.map₂_associator_inv, Pseudofunctor.map₂_left_unitor,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc]
  simp
  generalize F.mapComp u (c ≫ k) = A₁, F.mapComp c k = A₂, F.mapComp k' (e ≫ l) = A₃,
    F.mapComp k k' = A₄, F.map₂ η.inv = N, F.mapId n₂ = I, F.mapComp e l = X, F.mapComp c e = A₅,
    F.map₂ p.hom = Q, F.mapComp h l = A₆, F.mapComp u (h ≫ l) = A₇
  calc
    _ = 𝟙 _ ⊗≫ A₁.hom ▷ F.map (k' ≫ e ≫ l) ⊗≫
          F.map u ◁ A₂.hom ▷ F.map (k' ≫ e ≫ l) ⊗≫
          F.map u ◁ F.map c ◁ F.map k ◁ A₃.hom ⊗≫
          F.map u ◁ F.map c ◁ ((A₄.inv ≫ N ≫ I.hom) ▷ F.map (e ≫ l) ≫ 𝟙 _ ◁ X.hom) ⊗≫
          F.map u ◁ A₅.inv ▷ F.map l ⊗≫ F.map u ◁ Q ▷ F.map l ⊗≫ F.map u ◁ A₆.inv ⊗≫
          A₇.inv := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Canon
