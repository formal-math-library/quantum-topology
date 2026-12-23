/-
The vertices of the tube with two edges, contracted along either edge.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerThread
import Canon.Lemmas.StringNet.EdgeErase
import Canon.Lemmas.StringNet.LoopPassing
import Canon.Lemmas.StringNet.RebaseTrans

/-!
# The two contractions on the tube with two edges

A 2-cell whose sides are a word `A` between two edges, read from the first edge, has the vertex
`coev ≫ Kᘁ ◁ g` for a morphism `g` of `K` into the word.  This file computes, for the two
2-cells of the tube with two edges, the contraction along either edge, in terms of `g`.

## Main definitions

* `snocVertex`: a vertex with two legs, the first a word, as a vertex of the word with one more
  letter.

## Main results

* `turnList_snocVertex`, `turnList_cons`: turning the last and the first letter.
* `coevaluation_comp_contractLeg_turn`: the contraction along the new edge, one dual pair.
* `snocVertex_bend`, `contract_bend_comp_appIso`: the words of the results.
-/

universe w v u

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Words

variable {J : Type w} (P : J → C)

/-- A vertex with two legs, the first a word, as a vertex of the word with one more letter. -/
def snocVertex (L : List J) (q : J) (X : 𝟙_ C ⟶ listObj P L ⊗ P q) :
    𝟙_ C ⟶ listObj P (L ++ [q]) :=
  X ≫ listObj P L ◁ (ρ_ (P q)).inv ≫ (appIso P L [q]).inv

/-- A word with a first letter. -/
theorem snocVertex_cons (p : J) (L : List J) (q : J)
    (Y : 𝟙_ C ⟶ P p ⊗ (listObj P L ⊗ P q)) :
    snocVertex P (p :: L) q (Y ≫ (α_ _ _ _).inv) =
      Y ≫ P p ◁ (listObj P L ◁ (ρ_ (P q)).inv ≫ (appIso P L [q]).inv) := by
  simp only [snocVertex, appIso_cons_inv]
  monoidal

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The last letter turned to the front. -/
theorem turnList_snocVertex (L : List J) (q : J) (X : 𝟙_ C ⟶ listObj P L ⊗ P q) :
    turnList P L [q] rfl rfl (snocVertex P L q X) = turnEquiv (listObj P L) (P q) X := by
  have h1 : snocVertex P L q X ≫ (castIso P (rfl : L ++ [q] = L ++ [q]) ≪≫ appIso P L [q]).hom =
      X ≫ (𝟙 (listObj P L) ⊗ₘ (ρ_ (P q)).inv) := by
    simp [snocVertex, id_tensorHom]
  change (Iso.refl (𝟙_ C)).inv ≫ turnEquiv (listObj P L) (listObj P [q])
      ((Iso.refl (𝟙_ C)).inv ≫ snocVertex P L q X ≫
        (castIso P (rfl : L ++ [q] = L ++ [q]) ≪≫ appIso P L [q]).hom) ≫
    ((appIso P [q] L).symm ≪≫
      (castIso P (rfl : q :: L = [q] ++ L)).symm).hom = _
  simp only [Iso.refl_inv, Category.id_comp]
  rw [h1, turnEquiv_comp_tensorHom]
  simp only [tensorHom_id, Iso.trans_hom, Iso.symm_hom, appIso_cons_inv, appIso_nil_inv,
    castIso_refl, Category.assoc]
  monoidal

/-- The first letter turned to the end. -/
theorem turnList_cons (p : J) (L : List J) (X : 𝟙_ C ⟶ P p ⊗ listObj P L) :
    turnList P [p] L rfl rfl X = snocVertex P L p (turnEquiv (P p) (listObj P L) X) := by
  have h1 : X ≫ (castIso P (rfl : p :: L = [p] ++ L) ≪≫ appIso P [p] L).hom =
      X ≫ ((ρ_ (P p)).inv ⊗ₘ 𝟙 (listObj P L)) := by
    simp only [Iso.trans_hom, castIso_refl, Iso.refl_hom, appIso_cons, appIso_nil,
      whiskerLeftIso_hom, Iso.symm_hom, tensorHom_id]
    monoidal
  change (Iso.refl (𝟙_ C)).inv ≫ turnEquiv (listObj P [p]) (listObj P L)
      ((Iso.refl (𝟙_ C)).inv ≫ X ≫
        (castIso P (rfl : p :: L = [p] ++ L) ≪≫ appIso P [p] L).hom) ≫
    ((appIso P L [p]).symm ≪≫ (castIso P (rfl : L ++ [p] = L ++ [p])).symm).hom = _
  simp only [Iso.refl_inv, Category.id_comp]
  rw [h1, turnEquiv_comp_tensorHom]
  simp [snocVertex, id_tensorHom]

end Words

section Contraction

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The coevaluation turned around. -/
theorem turnEquiv_coevaluation (X : C) :
    turnEquiv X (Xᘁ : C) (η_ X (Xᘁ : C)) = pivotalCoevaluation X := by
  have h := turnEquiv_coevaluation_comp (A := X) (𝟙 (Xᘁ : C))
  rwa [MonoidalCategory.whiskerLeft_id, Category.comp_id, id_whiskerRight, Category.comp_id] at h

/-- The coevaluation of the pivotal structure turned around. -/
theorem turnEquiv_pivotalCoevaluation (X : C) :
    turnEquiv (Xᘁ : C) X (pivotalCoevaluation X) = η_ X (Xᘁ : C) := by
  rw [← turnEquiv_coevaluation, turnEquiv_turnEquiv]

/-- A morphism bent to a vertex, contracted along the bent leg. -/
theorem contractLeg_pivotalEvaluation_bend {K W : C} (g : K ⟶ W) :
    contractLeg (pivotalEvaluation K) (pivotalCoevaluation K ≫ (Kᘁ : C) ◁ g) = g := by
  have hK : K ◁ pivotalCoevaluation K ⊗≫ pivotalEvaluation K ▷ K = ⊗𝟙.hom :=
    let _ := PivotalCategoryB.leftDualPairing K
    ExactPairing.coevaluation_evaluation'' (Kᘁ : C) K
  calc
    _ = 𝟙 _ ⊗≫ K ◁ pivotalCoevaluation K ⊗≫
          ((K ⊗ (Kᘁ : C)) ◁ g ≫ pivotalEvaluation K ▷ W) ⊗≫ 𝟙 _ := by
      dsimp only [contractLeg]; monoidal
    _ = 𝟙 _ ⊗≫ (K ◁ pivotalCoevaluation K ⊗≫ pivotalEvaluation K ▷ K) ⊗≫ g ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [hK]; monoidal

/-- The vertex of the second 2-cell, read from the new edge. -/
theorem turnEquiv_coevaluation_comp_whiskerRight {Q L : C} (b : L ⟶ Q) :
    turnEquiv Q (Lᘁ : C) (η_ L (Lᘁ : C) ≫ b ▷ (Lᘁ : C)) =
      pivotalCoevaluation L ≫ (Lᘁ : C) ◁ b := by
  rw [← tensorHom_id, turnEquiv_comp_tensorHom, turnEquiv_coevaluation, id_tensorHom]

/-- **The contraction along the new edge**, for one pair of morphisms `b : Q ⟶ L`,
`b' : L ⟶ Q`: the vertex `W` with `b ≫ b'` on its last leg. -/
theorem coevaluation_comp_contractLeg_turn {S Q L : C} (W : 𝟙_ C ⟶ S ⊗ Q) (b : Q ⟶ L)
    (b' : L ⟶ Q) :
    turnEquiv Q (Lᘁ : C) (η_ L (Lᘁ : C) ≫ b' ▷ (Lᘁ : C)) ≫
        contractLeg (ε_ L (Lᘁ : C)) (turnEquiv S L (W ≫ S ◁ b)) ▷ Q =
      W ≫ S ◁ (b ≫ b') := by
  rw [turnEquiv_coevaluation_comp_whiskerRight, ← id_tensorHom S b, turnEquiv_comp_tensorHom,
    tensorHom_id]
  have hc : contractLeg (ε_ L (Lᘁ : C)) (turnEquiv S Q W ≫ b ▷ S) =
      (bᘁ : (Lᘁ : C) ⟶ (Qᘁ : C)) ≫ contractLeg (ε_ Q (Qᘁ : C)) (turnEquiv S Q W) := by
    calc
      _ = 𝟙 _ ⊗≫ (Lᘁ : C) ◁ turnEquiv S Q W ⊗≫ ((Lᘁ : C) ◁ b ≫ ε_ L (Lᘁ : C)) ▷ S ⊗≫
            𝟙 _ := by
        dsimp only [contractLeg]; monoidal
      _ = 𝟙 _ ⊗≫ ((Lᘁ : C) ◁ turnEquiv S Q W ≫ (bᘁ : (Lᘁ : C) ⟶ (Qᘁ : C)) ▷ (Q ⊗ S)) ⊗≫
            ε_ Q (Qᘁ : C) ▷ S ⊗≫ 𝟙 _ := by
        rw [← rightAdjointMate_comp_evaluation]; monoidal
      _ = _ := by
        rw [whisker_exchange]; dsimp only [contractLeg]; monoidal
  have hW : pivotalCoevaluation Q ≫ contractLeg (ε_ Q (Qᘁ : C)) (turnEquiv S Q W) ▷ Q = W := by
    have h := turnEquiv_turnEquiv S Q W
    rw [turnEquiv_apply Q S] at h
    exact h
  rw [hc, comp_whiskerRight, Category.assoc, whisker_exchange_assoc,
    ← Category.assoc (pivotalCoevaluation L), pivotalCoevaluation_dinatural b, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange, ← Category.assoc, hW]

end Contraction

section Results

variable {J : Type w} (P : J → C)

/-- The vertex bent at the first edge, in the word of the tube. -/
theorem snocVertex_bend [RightRigidCategory C] (A B : List J) (e e' : J) {K : C}
    (eη : 𝟙_ C ⟶ K ⊗ P e') (g : K ⟶ listObj P A ⊗ (P e ⊗ listObj P B)) :
    snocVertex P (A ++ e :: B) e' (eη ≫ (g ≫ (appIso P A (e :: B)).inv) ▷ P e') ≫
        (castIso P (List.append_assoc A (e :: B) [e'])).hom =
      (eη ≫ g ▷ P e' ≫ (α_ _ _ _).hom ≫ listObj P A ◁ (α_ _ _ _).hom) ≫
        listObj P A ◁ P e ◁ (listObj P B ◁ (ρ_ (P e')).inv ≫ (appIso P B [e']).inv) ≫
        (appIso P A (e :: (B ++ [e']))).inv := by
  have key : (appIso P A (e :: B)).inv ▷ P e' ≫ listObj P (A ++ e :: B) ◁ (ρ_ (P e')).inv ≫
      (appIso P (A ++ e :: B) [e']).inv ≫
        (castIso P (List.append_assoc A (e :: B) [e'])).hom =
      (α_ _ _ _).hom ≫ listObj P A ◁ ((α_ _ _ _).hom ≫
        P e ◁ (listObj P B ◁ (ρ_ (P e')).inv ≫ (appIso P B [e']).inv)) ≫
        (appIso P A (e :: (B ++ [e']))).inv := by
    rw [← whisker_exchange_assoc,
      BordismPresentation.StringNets.appIso_inv_assoc A (e :: B) [e']]
    simp only [appIso_cons_inv]
    monoidal
  simp only [snocVertex, comp_whiskerRight, Category.assoc]
  rw [key]
  simp

/-- The vertices contracted at the first edge, in the word of the tube. -/
theorem contract_bend_comp_appIso (A B : List J) (q p : J) {K : C}
    (g : K ⟶ listObj P A ⊗ P q) (Y : 𝟙_ C ⟶ K ⊗ (listObj P B ⊗ P p)) :
    (Y ≫ K ◁ (listObj P B ◁ (ρ_ (P p)).inv ≫ (appIso P B [p]).inv)) ≫
        (g ≫ listObj P A ◁ (ρ_ (P q)).inv ≫ (appIso P A [q]).inv) ▷ listObj P (B ++ [p]) ≫
        (appIso P (A ++ [q]) (B ++ [p])).inv ≫
        (castIso P (List.append_assoc A [q] (B ++ [p]))).hom =
      (Y ≫ g ▷ (listObj P B ⊗ P p) ≫ (α_ _ _ _).hom) ≫
        listObj P A ◁ P q ◁ (listObj P B ◁ (ρ_ (P p)).inv ≫ (appIso P B [p]).inv) ≫
        (appIso P A (q :: (B ++ [p]))).inv := by
  simp only [comp_whiskerRight, Category.assoc]
  rw [BordismPresentation.StringNets.appIso_inv_assoc A [q] (B ++ [p]),
    whisker_exchange_assoc]
  simp only [appIso_cons_inv, appIso_nil_inv]
  monoidal

end Results

end ShortProofs.TuraevViroExtended
