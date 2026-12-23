/-
A braid between sorted cups and caps has the trace as its value.
-/
import Canon.Lemmas.Pivotal.AxisFubini
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.QuiverSeries.Bridge.PairExchange

/-!
# A braid closed by cups and caps

In a ribbon category, for an object `S` and the cups and caps of the pairing twisted by the
ribbon structure, a morphism of `S^{⊗n}` between the sorted cups and caps of `n` pairs `Sᘁ`, `S`
is its trace.

* `QuiverSeries.splitCups_comp_splitCaps`: this statement.
* `QuiverSeries.splitCups_rep_comp_splitCaps`: a braid on the dual factors gives the trace of
  its reversed word.
* `QuiverSeries.pairSplit_conj_first`: a morphism of the left factors of the first two pairs,
  read on the pairs.
-/

open CategoryTheory MonoidalCategory BraidedCategory Braid

universe v u

namespace QuiverSeries

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A cup and a cap with further cups and caps sorted into them, beside a bystander, are a loop
around these cups and caps. -/
theorem pairExchange_bystander {A B X Y : C} (η : 𝟙_ C ⟶ A ⊗ B) (e : A ⊗ B ⟶ 𝟙_ C)
    (H : 𝟙_ C ⟶ X ⊗ Y) (E : X ⊗ Y ⟶ 𝟙_ C) (Z : C) (g : (B ⊗ Y) ⊗ Z ⟶ (B ⊗ Y) ⊗ Z) :
    (λ_ Z).inv ≫ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ H) ≫ (pairExchange A B X Y).hom) ▷ Z ≫
        (α_ (A ⊗ X) (B ⊗ Y) Z).hom ≫ (A ⊗ X) ◁ g ≫ (α_ (A ⊗ X) (B ⊗ Y) Z).inv ≫
        ((pairExchange A B X Y).inv ≫ (e ⊗ₘ E) ≫ (λ_ (𝟙_ C)).hom) ▷ Z ≫ (λ_ Z).hom =
      (λ_ Z).inv ≫ η ▷ Z ≫ (α_ A B Z).hom ≫
        A ◁ ((λ_ (B ⊗ Z)).inv ≫ H ▷ (B ⊗ Z) ≫ (α_ X Y (B ⊗ Z)).hom ≫
          X ◁ ((α_ Y B Z).inv ≫ (β_ Y B).hom ▷ Z ≫ g ≫ (β_ Y B).inv ▷ Z ≫ (α_ Y B Z).hom) ≫
          (α_ X Y (B ⊗ Z)).inv ≫ E ▷ (B ⊗ Z) ≫ (λ_ (B ⊗ Z)).hom) ≫
        (α_ A B Z).inv ≫ e ▷ Z ≫ (λ_ Z).hom := by
  have k₁ := whiskerLeft_comp_braiding_inv B H
  have k₂ := braiding_hom_comp_whiskerLeft B E
  rw [pairExchange_hom, pairExchange_inv, tensorHom_def, tensorHom_def' e]
  calc
    _ = 𝟙 _ ⊗≫ η ▷ Z ⊗≫
          A ◁ (B ◁ H ≫ (α_ B X Y).inv ≫ (β_ X B).inv ▷ Y ≫ (α_ X B Y).hom) ▷ Z ⊗≫
          A ◁ X ◁ g ⊗≫
          A ◁ ((α_ X B Y).inv ≫ (β_ X B).hom ▷ Y ≫ (α_ B X Y).hom ≫ B ◁ E) ▷ Z ⊗≫
          e ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [k₁, k₂]; monoidal

/-- A morphism of the left factors of two pairs, among sorted pairs. -/
theorem pairExchange_conj_first (A B X Y : C) (p : A ⊗ A ⟶ A ⊗ A) :
    (pairExchange (A ⊗ A) (B ⊗ B) X Y).hom ≫ ((α_ A A X).hom ⊗ₘ (α_ B B Y).hom) ≫
        ((α_ A A X).inv ≫ p ▷ X ≫ (α_ A A X).hom) ▷ (B ⊗ (B ⊗ Y)) ≫
        ((α_ A A X).inv ⊗ₘ (α_ B B Y).inv) ≫ (pairExchange (A ⊗ A) (B ⊗ B) X Y).inv =
      (p ▷ (B ⊗ B)) ▷ (X ⊗ Y) := by
  have h : ((α_ A A X).hom ⊗ₘ (α_ B B Y).hom) ≫
      ((α_ A A X).inv ≫ p ▷ X ≫ (α_ A A X).hom) ▷ (B ⊗ (B ⊗ Y)) ≫
        ((α_ A A X).inv ⊗ₘ (α_ B B Y).inv) = (p ▷ X ⊗ₘ (𝟙 (B ⊗ B)) ▷ Y) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  rw [reassoc_of% h, ← reassoc_of% pairExchange_natural_left p (𝟙 (B ⊗ B)) X Y,
    Iso.hom_inv_id, Category.comp_id, tensorHom_id]

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The trace of an endomorphism of the unit object is that endomorphism. -/
theorem ribbonTrace_unit (hθ : TensorCat.IsRibbon θ) (f : 𝟙_ C ⟶ 𝟙_ C) :
    TensorCat.ribbonTrace θ f = f := by
  rw [TensorCat.ribbonTrace_eq_braiding_comp_evaluation, hθ.1.app_unit, Category.comp_id]
  have key : ∀ (U : C) [ExactPairing (𝟙_ C) U],
      η_ (𝟙_ C) U ≫ f ▷ U ≫ (β_ (𝟙_ C) U).hom ≫ ε_ (𝟙_ C) U = f := by
    intro U _
    have h := Pivotal.coevaluation_comp_swapEvaluation_unit U
    dsimp only [Pivotal.swapEvaluation] at h
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ (𝟙_ C) U ≫ f ▷ ((𝟙_ C) ⊗ U)) ⊗≫
            ((β_ (𝟙_ C) U).hom ≫ ε_ (𝟙_ C) U) := by monoidal
      _ = f ≫ η_ (𝟙_ C) U ≫ (β_ (𝟙_ C) U).hom ≫ ε_ (𝟙_ C) U := by
        rw [whisker_exchange]; monoidal
      _ = f := by rw [h, Category.comp_id]
  exact @key _ _

/-- The cup to the signs `false`, `true`, by the twisted pairing. -/
def RibbonSkein.turnedCup (θ : 𝟭 C ≅ 𝟭 C) (S : C) : 𝟙_ C ⟶ (Sᘁ : C) ⊗ S :=
  @ExactPairing.coevaluation C _ _ (Sᘁ : C) S (TensorCat.twistedPairing θ S)

variable (S : C)

open RibbonSkein (turnedCup)

/-- Beside a bystander, the sorted cups and caps take the trace. -/
theorem ribbonTrace_splitCups_bystander (hθ : TensorCat.IsRibbon θ) :
    ∀ (n : ℕ) (Z : C) (g : BraidRep.tensorPow S n ⊗ Z ⟶ BraidRep.tensorPow S n ⊗ Z),
      TensorCat.ribbonTrace θ ((λ_ Z).inv ≫ splitCups (turnedCup θ S) n ▷ Z ≫ (α_ _ _ Z).hom ≫
          BraidRep.tensorPow (Sᘁ : C) n ◁ g ≫ (α_ _ _ Z).inv ≫ splitCaps (ε_ S (Sᘁ : C)) n ▷ Z ≫
          (λ_ Z).hom) =
        TensorCat.ribbonTrace θ g
  | 0, Z, g => by
    refine Eq.trans (congrArg _ ?_) (TensorCat.ribbonTrace_conj θ (λ_ Z) g)
    change (λ_ Z).inv ≫ (λ_ (𝟙_ C)).inv ▷ Z ≫ (α_ (𝟙_ C) (𝟙_ C) Z).hom ≫ 𝟙_ C ◁ g ≫
      (α_ (𝟙_ C) (𝟙_ C) Z).inv ≫ (λ_ (𝟙_ C)).hom ▷ Z ≫ (λ_ Z).hom = _
    monoidal
  | n + 1, Z, g => by
    refine (congrArg _ (pairExchange_bystander (turnedCup θ S) (ε_ S (Sᘁ : C))
      (splitCups (turnedCup θ S) n) (splitCaps (ε_ S (Sᘁ : C)) n) Z g)).trans ?_
    let _ := TensorCat.twistedPairing θ S
    change TensorCat.ribbonTrace θ (Pivotal.leftPartialTrace S (Sᘁ : C) _) = _
    rw [← hθ.ribbonTrace_eq_ribbonTrace_leftPartialTrace,
      ribbonTrace_splitCups_bystander hθ n]
    refine Eq.trans (congrArg _ ?_) (TensorCat.ribbonTrace_conj θ
      ((whiskerRightIso (β_ (BraidRep.tensorPow S n) S) Z).symm ≪≫ α_ _ S Z) g)
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, Category.assoc]

/-- **A braid closed by cups and caps is its trace.** -/
theorem splitCups_comp_splitCaps (hθ : TensorCat.IsRibbon θ) (n : ℕ)
    (g : BraidRep.tensorPow S n ⟶ BraidRep.tensorPow S n) :
    splitCups (turnedCup θ S) n ≫ BraidRep.tensorPow (Sᘁ : C) n ◁ g ≫
        splitCaps (ε_ S (Sᘁ : C)) n =
      TensorCat.ribbonTrace θ g := by
  have h := ribbonTrace_splitCups_bystander S hθ n (𝟙_ C) (g ▷ 𝟙_ C)
  rw [ribbonTrace_unit hθ] at h
  have e : TensorCat.ribbonTrace θ (g ▷ 𝟙_ C) = TensorCat.ribbonTrace θ g := by
    refine Eq.trans (congrArg _ ?_) (TensorCat.ribbonTrace_conj θ (ρ_ _).symm g)
    simp
  rw [← e, ← h]
  monoidal

/-- A braid on the dual factors between sorted cups and caps is the trace of the reversed
word. -/
theorem splitCups_rep_comp_splitCaps (hθ : TensorCat.IsRibbon θ) (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) :
    splitCups (turnedCup θ S) n ≫
        (BraidRep.rep (Sᘁ : C) n (BraidGroup.mk n (FreeGroup.mk w))).hom ▷
          BraidRep.tensorPow S n ≫ splitCaps (ε_ S (Sᘁ : C)) n =
      TensorCat.ribbonTrace θ
        (BraidRep.rep S n (BraidGroup.mk n (FreeGroup.mk w.reverse))).hom := by
  rw [reassoc_of% splitCups_rep, splitCups_comp_splitCaps S hθ]

omit [RightRigidCategory C] in
/-- A morphism of the left factors of the first two pairs, among the pairs. -/
theorem pairSplit_conj_first (A B : C) (n : ℕ) (p : A ⊗ A ⟶ A ⊗ A) :
    (pairSplit A B (n + 2)).hom ≫
        ((α_ A A (BraidRep.tensorPow A n)).inv ≫ p ▷ BraidRep.tensorPow A n ≫
          (α_ A A (BraidRep.tensorPow A n)).hom) ▷ BraidRep.tensorPow B (n + 2) ≫
        (pairSplit A B (n + 2)).inv =
      (α_ (A ⊗ B) (A ⊗ B) (BraidRep.tensorPow (A ⊗ B) n)).inv ≫
        ((pairExchange A B A B).hom ≫ p ▷ (B ⊗ B) ≫ (pairExchange A B A B).inv) ▷
          BraidRep.tensorPow (A ⊗ B) n ≫
        (α_ (A ⊗ B) (A ⊗ B) (BraidRep.tensorPow (A ⊗ B) n)).hom := by
  have e : pairSplit A B (n + 2) = (α_ (A ⊗ B) (A ⊗ B) _).symm ≪≫
      (pairExchange A B A B ⊗ᵢ pairSplit A B n) ≪≫
        pairExchange (A ⊗ A) (B ⊗ B) _ _ ≪≫
          (α_ A A (BraidRep.tensorPow A n) ⊗ᵢ α_ B B (BraidRep.tensorPow B n)) := by
    ext
    change (A ⊗ B) ◁ ((A ⊗ B) ◁ (pairSplit A B n).hom ≫ (pairExchange A B _ _).hom) ≫
      (pairExchange A B (A ⊗ _) (B ⊗ _)).hom = _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_pairExchange_comp,
      associator_inv_naturality_right_assoc]
    simp [tensorHom_def']
  rw [e]
  change ((α_ _ _ _).inv ≫ (_ ⊗ₘ _) ≫ (pairExchange (A ⊗ A) (B ⊗ B) _ _).hom ≫ (_ ⊗ₘ _)) ≫ _ ≫
      ((((α_ A A _).inv ⊗ₘ (α_ B B _).inv) ≫ (pairExchange (A ⊗ A) (B ⊗ B) _ _).inv) ≫
        (_ ⊗ₘ _)) ≫ (α_ _ _ _).hom = _
  simp only [Category.assoc]
  refine congrArg ((α_ _ _ _).inv ≫ ·) ?_
  have hkey := pairExchange_conj_first A B (BraidRep.tensorPow A n) (BraidRep.tensorPow B n) p
  refine (congrArg (_ ≫ ·) ((reassoc_of% hkey) _)).trans ?_
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Iso.hom_inv_id]
  simp only [Category.assoc, tensorHom_id]

end QuiverSeries
