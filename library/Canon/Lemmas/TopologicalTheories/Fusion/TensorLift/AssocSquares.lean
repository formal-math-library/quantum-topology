/-
Squares over squares for the associativity of lift cells.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Basic
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.EndSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.SplitSquares

/-!
# Squares in the associativity of lift cells

The two composite squares over an associativity cell, built from squares over identities, the
naturality of a transformation and lift cells, are the lift at an end and a lift cell acted on.

* `FarTopology.Fusion.core_overCell_assoc`: the ends of the two composites read.
* `FarTopology.Fusion.core_squareIdInner`, `FarTopology.Fusion.core_squareIdOuter`: squares with
  an identity factor.
* `FarTopology.Fusion.core_liftAt_heq`, `FarTopology.Fusion.core_actLift_heq`: the lift at an end
  and the lift cell acted on.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

section Squares

variable {P : Type*} [Bicategory P] {D : Type*} [Bicategory D] {F : P ⥤ᵖ D}
  {z w x : D} {X Y Z : P} {e e₀ : z ⟶ F.obj X} {e' e₀' : w ⟶ F.obj Y} {e'' : x ⟶ F.obj Z}

/-- A composite with a change of the middle end, which slides to the second factor. -/
theorem core_compOver_slide {u : z ⟶ w} {v : w ⟶ x} {p : X ⟶ Y} {q : Y ⟶ Z} (R₀ : e ≅ e₀)
    (R₁ : e' ≅ e₀') (S : u ≫ e₀' ≅ e₀ ≫ F.map p) (T : v ≫ e'' ≅ e' ≫ F.map q) :
    F.compOver (whiskerLeftIso u R₁ ≪≫ S ≪≫ whiskerRightIso R₀.symm _) T =
      F.compOver S (T ≪≫ whiskerRightIso R₁ _) ≪≫ whiskerRightIso R₀.symm _ := by
  ext
  simp only [Pseudofunctor.compOver, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp]
  rw [whisker_exchange]
  simp

/-- A change of the first end passes through a composite. -/
theorem core_compOver_post {u : z ⟶ w} {v : w ⟶ x} {p : X ⟶ Y} {q : Y ⟶ Z} (R : e ≅ e₀)
    (S : u ≫ e' ≅ e ≫ F.map p) (T : v ≫ e'' ≅ e' ≫ F.map q) :
    F.compOver (S ≪≫ whiskerRightIso R _) T = F.compOver S T ≪≫ whiskerRightIso R _ := by
  ext
  simp only [Pseudofunctor.compOver, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, comp_whiskerRight]
  rw [whisker_exchange]
  simp

/-- Squares lying over one another still do with a change of the first end. -/
theorem core_overCell_post {u u' : z ⟶ w} {p p' : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p}
    {n' : u' ≫ e' ≅ e ≫ F.map p'} {t : u ⟶ u'} {s : p ⟶ p'} (R : e ≅ e₀)
    (h : F.OverCell n n' t s) :
    F.OverCell (n ≪≫ whiskerRightIso R _) (n' ≪≫ whiskerRightIso R _) t s := by
  unfold Pseudofunctor.OverCell LegsComm at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← whisker_exchange, reassoc_of% h]

/-- Squares that are transported identities compose to transports. -/
theorem core_compOver_conjId {v : z ⟶ w} {q : X ⟶ Y} {L R : z ⟶ F.obj X} (l : L ≅ e) (r : R ≅ e)
    (T : v ≫ e' ≅ R ≫ F.map q) :
    F.compOver (Bicategory.conjSquare (F.idOver e) l.symm r.symm) T =
      F.compOver (F.idOver e) (T ≪≫ whiskerRightIso r _) ≪≫ whiskerRightIso l.symm _ := by
  ext
  simp only [Pseudofunctor.compOver, sqVPaste, Bicategory.conjSquare, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, comp_whiskerRight,
    Bicategory.whiskerLeft_comp]
  congr 2
  calc
    _ = 𝟙 _ ⊗≫ r.hom ▷ F.map q ⊗≫ (F.idOver e).hom ▷ F.map q ⊗≫
          (l.inv ▷ (F.map (𝟙 X) ≫ F.map q) ≫ L ◁ (F.mapComp (𝟙 X) q).inv) := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The two composites of the law of associativity, with their ends read. -/
theorem core_overCell_assoc {v₁ v₂ : D} {X₁ X₂ : P} {z' : D} {W : P}
    {e₁ e₁' : v₁ ⟶ F.obj X₁} {f₀ f : z ⟶ F.obj X} {e₂ : v₂ ⟶ F.obj X₂} {r₀ r : z ⟶ F.obj X}
    {r₁ r₁' : z' ⟶ F.obj W} {E : z ⟶ F.obj X} {u₁ : z ⟶ v₁} {u₂ : v₁ ⟶ v₂} {u₃ : v₂ ⟶ x}
    {p₁ : X ⟶ X₁} {p₂ : X₁ ⟶ X₂} {p₃ : X₂ ⟶ Z} {q₁ : z ⟶ z'} {q₂ : z' ⟶ x} {o₁ : X ⟶ W}
    {o₂ : W ⟶ Z} (R₀ : f₀ ≅ f) (Y₀ : f ≅ E) (R₁ : e₁ ≅ e₁') (R₀' : r₀ ≅ r) (Z₀ : r ≅ E)
    (R₁' : r₁ ≅ r₁') (S : u₁ ≫ e₁' ≅ f ≫ F.map p₁) (T₁ : u₂ ≫ e₂ ≅ e₁ ≫ F.map p₂)
    (P₃ : u₃ ≫ e'' ≅ e₂ ≫ F.map p₃) (S' : q₁ ≫ r₁' ≅ r ≫ F.map o₁)
    (T₂ : q₂ ≫ e'' ≅ r₁ ≫ F.map o₂) {t : u₁ ≫ u₂ ≫ u₃ ⟶ 𝟙 z ≫ q₁ ≫ q₂}
    {s : p₁ ≫ p₂ ≫ p₃ ⟶ 𝟙 X ≫ o₁ ≫ o₂} {N : (u₁ ≫ u₂ ≫ u₃) ≫ e'' ≅ f₀ ≫ F.map (p₁ ≫ p₂ ≫ p₃)}
    {N' : (𝟙 z ≫ q₁ ≫ q₂) ≫ e'' ≅ f₀ ≫ F.map (𝟙 X ≫ o₁ ≫ o₂)}
    (hN : N =
      F.compOver (whiskerLeftIso u₁ R₁ ≪≫ S ≪≫ whiskerRightIso R₀.symm _) (F.compOver T₁ P₃))
    (hN' : N' = F.compOver
      (Bicategory.conjSquare (F.idOver E) (R₀ ≪≫ Y₀).symm (R₀' ≪≫ Z₀).symm)
      (F.compOver (whiskerLeftIso q₁ R₁' ≪≫ S' ≪≫ whiskerRightIso R₀'.symm _) T₂))
    (h : F.OverCell
      (F.compOver (S ≪≫ whiskerRightIso Y₀ _)
        (F.compOver (T₁ ≪≫ whiskerRightIso R₁ _) P₃))
      (F.compOver (F.idOver E)
        (F.compOver (S' ≪≫ whiskerRightIso Z₀ _) (T₂ ≪≫ whiskerRightIso R₁' _))) t s) :
    F.OverCell N N' t s := by
  subst hN hN'
  have hr : F.compOver (S' ≪≫ whiskerRightIso Z₀ _) (T₂ ≪≫ whiskerRightIso R₁' _) =
      F.compOver (whiskerLeftIso q₁ R₁' ≪≫ S' ≪≫ whiskerRightIso R₀'.symm _) T₂ ≪≫
        whiskerRightIso (R₀' ≪≫ Z₀) _ := by
    rw [core_compOver_slide, core_compOver_post]
    ext
    simp
  have hl : F.compOver (whiskerLeftIso u₁ R₁ ≪≫ S ≪≫ whiskerRightIso R₀.symm _)
        (F.compOver T₁ P₃) =
      F.compOver (S ≪≫ whiskerRightIso Y₀ _) (F.compOver (T₁ ≪≫ whiskerRightIso R₁ _) P₃) ≪≫
        whiskerRightIso (R₀ ≪≫ Y₀).symm _ := by
    rw [core_compOver_slide, core_compOver_post Y₀ S, core_compOver_post R₁ T₁]
    ext
    simp
  rw [hl, core_compOver_conjId, ← hr]
  exact core_overCell_post _ h

/-- Squares lie over one another along equal cells. -/
theorem core_overCell_cells {u u' : z ⟶ w} {p p' : X ⟶ Y} {n : u ≫ e' ≅ e ≫ F.map p}
    {n' : u' ≫ e' ≅ e ≫ F.map p'} {t t' : u ⟶ u'} {s s' : p ⟶ p'} (ht : t' = t) (hs : s' = s)
    (h : F.OverCell n n' t s) : F.OverCell n n' t' s' := by
  subst ht hs
  exact h

/-- The readings of an associativity cell, split at their first factors. -/
theorem core_splitReading {a b c d b' : D} {u₁ v₁ w₁ : a ⟶ b} {u₂ v₂ : b ⟶ c} {u₃ : c ⟶ d}
    {q₁ n₁ m₁ : a ⟶ b'} {q₂ n₂ : b' ⟶ d} (r : u₁ ≅ v₁) (i : v₁ ≅ w₁) (i₂ : u₂ ≅ v₂)
    (l : q₁ ≅ n₁) (i' : n₁ ≅ m₁) (i₃ : q₂ ≅ n₂) (j : w₁ ≫ v₂ ≫ u₃ ⟶ m₁ ≫ n₂) :
    (readComp (r ≪≫ i) (readComp i₂ (Iso.refl u₃))).hom ≫ j ≫
        (readComp (Iso.refl (𝟙 a)) (readComp (l ≪≫ i') i₃) ≪≫ λ_ _).inv =
      r.hom ▷ (u₂ ≫ u₃) ≫ ((readComp i (readComp i₂ (Iso.refl u₃))).hom ≫ j ≫
          (readComp i' i₃).inv) ≫ l.inv ▷ q₂ ≫ (λ_ (q₁ ≫ q₂)).inv := by
  simp only [readComp, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc,
    comp_whiskerRight, id_whiskerRight, Category.comp_id, Bicategory.whiskerLeft_id,
    Bicategory.whiskerLeft_comp]
  simp [whisker_exchange_assoc]

/-- Readings along equalities do not change a cell. -/
theorem core_eqReadings {Q : Type*} [Bicategory Q] {G : Q ⥤ᵖ D} {a c d : D} {o o' : Q}
    {v₁ w₁ : G.obj o ⟶ a} {u₂ v₂ : a ⟶ c} {u₃ : c ⟶ d} {n₁ m₁ : o ⟶ o'} {q₂ n₂ : G.obj o' ⟶ d}
    (e₁ : v₁ = w₁) (e₂ : u₂ = v₂) (e₃ : n₁ = m₁) (e₄ : q₂ = n₂)
    (j : w₁ ≫ v₂ ≫ u₃ ⟶ G.map m₁ ≫ n₂) :
    (readComp (eqToIso e₁) (readComp (eqToIso e₂) (Iso.refl u₃))).hom ≫ j ≫
        (readComp (G.map₂Iso (eqToIso e₃)) (eqToIso e₄)).inv ≍ j := by
  subst e₁ e₂ e₃ e₄
  simp only [readComp, eqToIso_refl]
  simp only [PrelaxFunctor.map₂Iso, Functor.mapIso_refl]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp, Iso.trans_inv, whiskerLeftIso_inv,
    Iso.refl_inv, Category.comp_id, heq_eq_eq]
  change j ≫ 𝟙 (G.map n₁) ▷ q₂ = j
  simp

end Squares

section Tensor

variable {P : Type*} [Bicategory P] {F G G' : P ⥤ᵖ P}

/-- The pasting of a unit square in the first place reads as naturality and the second square. -/
theorem core_squareIdInner {z y W : P} {r : z ⟶ F.obj y} {πz : G.obj z ⟶ G'.obj z}
    {πy : G.obj (F.obj y) ⟶ G'.obj (F.obj y)} {τy : G.obj (F.obj y) ⟶ F.obj (G.obj y)}
    (nπ : G.map r ≫ πy ≅ πz ≫ G'.map r) {n : 𝟙 z ≫ r ≅ r ≫ F.map (𝟙 y)} (hn : n = F.idOver r)
    (nτ : G.map (F.map (𝟙 y)) ≫ τy ≅ τy ≫ F.map (G.map (𝟙 y)))
    (hτ : nτ.hom ≫ τy ◁ (F.map₂ (G.mapId y).hom ≫ (F.mapId (G.obj y)).hom) =
      (G.map₂ (F.mapId y).hom ≫ (G.mapId (F.obj y)).hom) ▷ τy ≫ (λ_ τy).hom ≫ (ρ_ τy).inv)
    {q : G'.obj (F.obj y) ⟶ F.obj W} {p : G.obj y ⟶ W} (c : πy ≫ q ≅ τy ≫ F.map p) :
    F.OverCell
      (pasteNat (sqVPaste (G.mapSquare n) nπ.symm) (sqVPaste nτ c) ≪≫
        whiskerLeftIso (G.map r ≫ τy) (F.mapComp (G.map (𝟙 y)) p).symm)
      (pasteNat nπ.symm c)
      (whiskerRightIso (G.mapId z) πz ≪≫ λ_ πz).hom
      (whiskerRightIso (G.mapId y) p ≪≫ λ_ p).hom := by
  subst hn
  have hτ' : nτ.hom = (G.map₂ (F.mapId y).hom ≫ (G.mapId (F.obj y)).hom) ▷ τy ≫
      (λ_ τy).hom ≫ (ρ_ τy).inv ≫ τy ◁ ((F.mapId (G.obj y)).inv ≫
        F.map₂ (G.mapId y).inv) := by
    rw [← reassoc_of% hτ]
    simp [← Bicategory.whiskerLeft_comp]
  unfold Pseudofunctor.OverCell LegsComm
  simp only [Pseudofunctor.idOver, sqVPaste, pasteNat, Pseudofunctor.mapSquare, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, hτ', Category.assoc,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_left_unitor,
    Bicategory.whiskerLeft_comp, comp_whiskerRight]
  have e : G.map₂ (ρ_ r).inv =
      (ρ_ (G.map r)).inv ≫ G.map r ◁ (G.mapId (F.obj y)).inv ≫ (G.mapComp r (𝟙 _)).inv := by
    rw [← cancel_mono (G.map₂ (ρ_ r).hom), ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id,
      PrelaxFunctor.map₂_id, Pseudofunctor.map₂_right_unitor]
    simp
  simp only [e, comp_whiskerRight, Category.assoc]
  simp only [whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (G.map (𝟙 z) ◁ nπ.inv ≫ (G.mapId z).hom ▷ (G.map r ≫ πy)) ▷ q ⊗≫
          G.map r ◁ (((G.mapId (F.obj y)).inv ≫ G.map₂ (F.mapId y).inv) ▷ (πy ≫ q) ≫
            G.map (F.map (𝟙 y)) ◁ c.hom) ⊗≫
          G.map r ◁ (G.map₂ (F.mapId y).hom ≫ (G.mapId (F.obj y)).hom) ▷ (τy ≫ F.map p) ⊗≫
          (G.map r ≫ τy) ◁ ((F.mapId (G.obj y)).inv ≫ F.map₂ (G.mapId y).inv ≫
            F.map₂ (G.mapId y).hom ≫ (F.mapId (G.obj y)).hom) ▷ F.map p ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((G.mapId z).hom ▷ (πz ≫ G'.map r) ≫ 𝟙 (G.obj z) ◁ nπ.inv) ▷ q ⊗≫
          G.map r ◁ (((G.mapId (F.obj y)).inv ≫ G.map₂ (F.mapId y).inv) ▷ (πy ≫ q) ≫
            G.map (F.map (𝟙 y)) ◁ c.hom) ⊗≫
          G.map r ◁ (G.map₂ (F.mapId y).hom ≫ (G.mapId (F.obj y)).hom) ▷ (τy ≫ F.map p) ⊗≫
          (G.map r ≫ τy) ◁ ((F.mapId (G.obj y)).inv ≫ F.map₂ (G.mapId y).inv ≫
            F.map₂ (G.mapId y).hom ≫ (F.mapId (G.obj y)).hom) ▷ F.map p ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((G.mapId z).hom ▷ (πz ≫ G'.map r) ≫ 𝟙 (G.obj z) ◁ nπ.inv) ▷ q ⊗≫
          G.map r ◁ c.hom ⊗≫
          G.map r ◁ ((G.mapId (F.obj y)).inv ≫ (G.map₂ (F.mapId y).inv ≫
            G.map₂ (F.mapId y).hom) ≫ (G.mapId (F.obj y)).hom) ▷ (τy ≫ F.map p) ⊗≫
          (G.map r ≫ τy) ◁ ((F.mapId (G.obj y)).inv ≫ (F.map₂ (G.mapId y).inv ≫
            F.map₂ (G.mapId y).hom) ≫ (F.mapId (G.obj y)).hom) ▷ F.map p ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange _ c.hom]; bicategory
    _ = _ := by
      simp only [← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id,
        Category.id_comp]
      bicategory

/-- The pasting of a unit square in the last place reads as the image and naturality. -/
theorem core_squareIdOuter {z w y W : P} {r : z ⟶ F.obj y} {q : w ⟶ F.obj W} {u : z ⟶ w}
    {p : y ⟶ W} {σy : G.obj (F.obj y) ⟶ F.obj (G.obj y)}
    {σW : G.obj (F.obj W) ⟶ F.obj (G.obj W)}
    (nσ : G.map (F.map p) ≫ σW ≅ σy ≫ F.map (G.map p)) (n : u ≫ q ≅ r ≫ F.map p)
    {n' : 𝟙 (G.obj (F.obj W)) ≫ σW ≅ σW ≫ F.map (𝟙 (G.obj W))} (hn' : n' = F.idOver σW) :
    F.OverCell
      (pasteNat (sqVPaste (G.mapSquare n) (ρ_ (G.map q) ≪≫ (λ_ (G.map q)).symm).symm)
          (sqVPaste nσ n') ≪≫
        whiskerLeftIso (G.map r ≫ σy) (F.mapComp (G.map p) (𝟙 _)).symm)
      (pasteNat (G.mapSquare n) nσ) (ρ_ (G.map u)).hom (ρ_ (G.map p)).hom := by
  subst hn'
  unfold Pseudofunctor.OverCell LegsComm
  simp only [Pseudofunctor.idOver, sqVPaste, pasteNat, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc,
    Pseudofunctor.map₂_right_unitor, Bicategory.whiskerLeft_comp, comp_whiskerRight,
    whiskerLeft_inv_hom_assoc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (G.mapSquare n).hom ▷ σW ⊗≫ G.map r ◁ G.map (F.map p) ◁ σW ◁
          (F.mapId (G.obj W)).inv ⊗≫ G.map r ◁ (nσ.hom ▷ F.map (𝟙 (G.obj W)) ≫
            (σy ≫ F.map (G.map p)) ◁ (F.mapId (G.obj W)).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (G.mapSquare n).hom ▷ σW ⊗≫ G.map r ◁ (G.map (F.map p) ≫ σW) ◁
          ((F.mapId (G.obj W)).inv ≫ (F.mapId (G.obj W)).hom) ⊗≫ G.map r ◁ nσ.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The reading of an identity next to an identity. -/
theorem core_unitRead {D : Type*} [Bicategory D] {o : D} {I : o ⟶ o} (i : I ≅ 𝟙 o) :
    (whiskerRightIso i (𝟙 o) ≪≫ λ_ (𝟙 o)).hom = (ρ_ I).hom ≫ i.hom := by
  simp [unitors_equal]

/-- The square of a cell of identities is the identity square. -/
theorem core_idSquare {D : Type*} [Bicategory D] {o o' : D} {T : o ⟶ o} {S J : o' ⟶ o'}
    (r : T ≅ 𝟙 o) (l : S ≅ J) (i : J ≅ 𝟙 o') (e : o ⟶ o') (t : T ≅ 𝟙 o) (s : S ≅ 𝟙 o')
    (ht : t.hom = r.hom) (hs : s.hom = l.hom ≫ i.hom) :
    (whiskerRightIso r.symm e ≪≫ (whiskerRightIso t e ≪≫ λ_ e ≪≫ (ρ_ e).symm ≪≫
      whiskerLeftIso e s.symm) ≪≫ whiskerLeftIso e l).hom =
      (λ_ e ≪≫ (ρ_ e).symm ≪≫ whiskerLeftIso e i.symm).hom := by
  obtain rfl : t = r := Iso.ext ht
  obtain rfl : s = l ≪≫ i := Iso.ext hs
  simp

/-- A change of the second end inside a pasting followed by a rebracketing conjugates it. -/
theorem core_pastePost {D : Type*} [Bicategory D] {a a' b b' c c' : D} {u : a ⟶ a'} {v : b ⟶ b'}
    {z : c ⟶ c'} {x : a ⟶ b} {x' : a' ⟶ b'} {y y₀ : b ⟶ c} {y' : b' ⟶ c'} {E : a ⟶ c}
    (n : u ≫ x' ≅ x ≫ v) (T : v ≫ y' ≅ y ≫ z) (K : y ≅ y₀) (Z : x ≫ y₀ ≅ E) :
    pasteNat n T ≪≫ whiskerRightIso (whiskerLeftIso x K ≪≫ Z) z =
      Bicategory.conjSquare (pasteNat n (T ≪≫ whiskerRightIso K z)) Z (Iso.refl _) := by
  ext
  simp [pasteNat, Bicategory.conjSquare]

/-- A change of the end of an imaged square slides out of a pasting. -/
theorem core_mapPastePost {z w y W : P} {r r₀ : z ⟶ y} {q : w ⟶ W} {u : z ⟶ w} {p : y ⟶ W}
    {o o' : P} {σy : G.obj y ⟶ o} {σW : G.obj W ⟶ o'} {v : o ⟶ o'}
    (n : u ≫ q ≅ r ≫ p) (nσ : G.map p ≫ σW ≅ σy ≫ v) (K : r ≅ r₀) :
    pasteNat (G.mapSquare n) nσ ≪≫ whiskerRightIso (whiskerRightIso (G.map₂Iso K) σy) v =
      pasteNat (G.mapSquare (n ≪≫ whiskerRightIso K p)) nσ := by
  ext
  simp only [pasteNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Category.assoc, comp_whiskerRight]
  calc
    _ = 𝟙 _ ⊗≫ (G.mapComp u q).inv ▷ σW ⊗≫ G.map₂ n.hom ▷ σW ⊗≫ (G.mapComp r p).hom ▷ σW ⊗≫
          (G.map r ◁ nσ.hom ≫ G.map₂ K.hom ▷ (σy ≫ v)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [whisker_exchange]
      simp only [inv_hom_whiskerRight_assoc]
      bicategory

end Tensor

section Passing

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  {A : ModuleTwoCategory MC M} (F : ModuleTwoFunctor A A)

/-- Naturality of the joining next to a lift cell is the lift at an end. -/
theorem core_liftAt_heq (a b : C) {z y : M} (e : z ⟶ F.obj y)
    {π : (A.actBy b).comp (A.actBy a) ⟶ A.actBy (MC.tensorObj a b)} (hπ : π = pairTrans A a b)
    {q : A.actObj (MC.tensorObj a b) (F.obj y) ⟶ F.obj (A.actObj (MC.tensorObj a b) y)}
    (hq : q = F.χApp (MC.tensorObj a b) y)
    {rb : A.actObj b (F.obj y) ⟶ F.obj (A.actObj b y)} (hb : rb = F.χApp b y)
    {ra : A.actObj a (F.obj (A.actObj b y)) ⟶ F.obj (A.actObj a (A.actObj b y))}
    (ha : ra = F.χApp a (A.actObj b y))
    {τ : A.actObj a (A.actObj b (F.obj y)) ⟶ F.obj (A.actObj a (A.actObj b y))}
    (K : τ ≅ A.actHom (𝟙 a) rb ≫ ra)
    (T : π.app (F.obj y) ≫ q ≅ τ ≫ F.map (π.app y))
    (hT : (T ≪≫ whiskerRightIso K _).hom ≍ (liftCell F a b y).hom) :
    (pasteNat (π.naturality e).symm T ≪≫ whiskerRightIso
        (whiskerLeftIso (A.actHom (𝟙 a) (A.actHom (𝟙 b) e)) K ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso ((A.actBy a).mapComp (A.actHom (𝟙 b) e) rb).symm ra) _).hom ≍
      (liftAt F a b e).hom := by
  subst hπ hq hb ha
  have hT' : T ≪≫ whiskerRightIso K _ = liftCell F a b y := Iso.ext (eq_of_heq hT)
  refine heq_of_eq (congrArg Iso.hom ((core_pastePost _ T K _).trans ?_))
  exact (congrArg (fun t => Bicategory.conjSquare (pasteNat _ t) _ _) hT').trans
    (liftAt_eq F a b e).symm

/-- The image of a lift cell next to naturality of passing is the lift cell acted on. -/
theorem core_actLift_heq (a b d : C) (m : M)
    {σ : F.toPseudofunctor.comp (A.actBy a) ⟶ (A.actBy a).comp F.toPseudofunctor}
    (hσ : σ = passTrans F a)
    {u : A.actObj b (A.actObj d (F.obj m)) ⟶ A.actObj (MC.tensorObj b d) (F.obj m)}
    (hu : u = actInvApp A b d (F.obj m))
    {p : A.actObj b (A.actObj d m) ⟶ A.actObj (MC.tensorObj b d) m}
    (hp : p = actInvApp A b d m)
    {q : A.actObj (MC.tensorObj b d) (F.obj m) ⟶ F.obj (A.actObj (MC.tensorObj b d) m)}
    (hq : q = F.χApp (MC.tensorObj b d) m)
    {rd : A.actObj d (F.obj m) ⟶ F.obj (A.actObj d m)} (hd : rd = F.χApp d m)
    {rb : A.actObj b (F.obj (A.actObj d m)) ⟶ F.obj (A.actObj b (A.actObj d m))}
    (hb : rb = F.χApp b (A.actObj d m))
    {τ : A.actObj b (A.actObj d (F.obj m)) ⟶ F.obj (A.actObj b (A.actObj d m))}
    (K : τ ≅ A.actHom (𝟙 b) rd ≫ rb) (T : u ≫ q ≅ τ ≫ F.map p)
    (hT : (T ≪≫ whiskerRightIso K _).hom ≍ (liftCell F b d m).hom) :
    (pasteNat ((A.actBy a).mapSquare T) (σ.naturality p) ≪≫
        whiskerRightIso (whiskerRightIso ((A.actBy a).map₂Iso K) _) _).hom ≍
      (actSquare F (𝟙 a) (liftCell F b d m)).hom := by
  subst hσ hu hp hq hd hb
  have hT' : T ≪≫ whiskerRightIso K _ = liftCell F b d m := Iso.ext (eq_of_heq hT)
  have h := core_mapPastePost (G := A.actBy a) T ((passTrans F a).naturality (actInvApp A b d m)) K
  refine heq_of_eq (congrArg Iso.hom (h.trans ?_))
  rw [hT']
  exact congrArg (Bicategory.pasteNat · _) (mapSquare_actLeft a _)

end Passing

end FarTopology.Fusion

end
