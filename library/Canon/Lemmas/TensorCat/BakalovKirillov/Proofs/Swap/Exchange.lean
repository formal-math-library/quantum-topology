/-
Pairings and copairings of two objects in a braided category with a twist.
-/
import Canon.Lemmas.TensorCat.BakalovKirillov.Basic

/-!
# Pairings seen from the other side

A morphism `𝟙 ⟶ X ⊗ V` and a pairing of `Y` and `X` give a morphism `Y ⟶ V`. If two pairings, one
of `Y` and `X` and one of `X` and `Y`, contract words in the same way when all words are exchanged
by twist and braiding, then one is the other composed with the twist and the braiding.

## Main definitions

* `TensorCat.BakalovKirillov.bend p b`: the morphism given by a pairing and a copairing.
* `TensorCat.BakalovKirillov.word x`: a morphism to a product as one to the word of two letters.

## Main results

* `TensorCat.BakalovKirillov.eq_of_exchange`.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorCat.BakalovKirillov

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {V V' W X Y Y' : C}

/-- The morphism `Y ⟶ V` given by a pairing of `Y` and `X` and a copairing of `X` and `V`. -/
def bend (p : Y ⊗ X ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ X ⊗ V) : Y ⟶ V :=
  (ρ_ Y).inv ≫ Y ◁ b ≫ (α_ Y X V).inv ≫ p ▷ V ≫ (λ_ V).hom

theorem bend_comp (p : Y ⊗ X ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ X ⊗ V) (f : V ⟶ V') :
    bend p (b ≫ X ◁ f) = bend p b ≫ f := by
  simp only [bend, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- Contracting a copairing of `V` and `X` with one of `Y` and `W`, read on either of them. -/
theorem comp_whiskerLeft_bend (q : X ⊗ Y ⟶ 𝟙_ C) (u : 𝟙_ C ⟶ V ⊗ X) (v : 𝟙_ C ⟶ Y ⊗ W) :
    u ≫ V ◁ bend q v =
      v ≫ ((λ_ Y).inv ≫ u ▷ Y ≫ (α_ V X Y).hom ≫ V ◁ q ≫ (ρ_ V).hom) ▷ W := by
  have h : u ≫ V ◁ bend q v = (λ_ (𝟙_ C)).inv ≫ (u ▷ 𝟙_ C ≫ (V ⊗ X) ◁ v) ≫
      (α_ V X (Y ⊗ W)).hom ≫ V ◁ ((α_ X Y W).inv ≫ q ▷ W ≫ (λ_ W).hom) := by
    rw [bend]
    monoidal
  rw [h, ← whisker_exchange u v]
  monoidal

theorem comp_bend (q : X ⊗ Y ⟶ 𝟙_ C) (u : 𝟙_ C ⟶ V ⊗ X) (f : Y' ⟶ Y) :
    f ≫ (λ_ Y).inv ≫ u ▷ Y ≫ (α_ V X Y).hom ≫ V ◁ q ≫ (ρ_ V).hom =
      (λ_ Y').inv ≫ u ▷ Y' ≫ (α_ V X Y').hom ≫ V ◁ (X ◁ f ≫ q) ≫ (ρ_ V).hom := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, associator_naturality_right_assoc]

/-- A pairing with an object that has a dual is the evaluation after its mate. -/
theorem bend_evaluation [ExactPairing Y W] (s : X ⊗ Y ⟶ 𝟙_ C) :
    bend s (η_ Y W) ▷ Y ≫ ε_ Y W = s := by
  have h : bend s (η_ Y W) ▷ Y ≫ ε_ Y W = (ρ_ X).inv ▷ Y ≫ (α_ X (𝟙_ C) Y).hom ≫
      X ◁ (η_ Y W ▷ Y ≫ (α_ Y W Y).hom) ≫ (α_ X Y (W ⊗ Y)).inv ≫
        (s ▷ (W ⊗ Y) ≫ 𝟙_ C ◁ ε_ Y W) ≫ (λ_ (𝟙_ C)).hom := by
    rw [bend]
    monoidal
  have h' : X ◁ (η_ Y W ▷ Y ≫ (α_ Y W Y).hom) ≫ (α_ X Y (W ⊗ Y)).inv ≫ (X ⊗ Y) ◁ ε_ Y W =
      X ◁ (η_ Y W ▷ Y ≫ (α_ Y W Y).hom ≫ Y ◁ ε_ Y W) ≫ (α_ X Y (𝟙_ C)).inv := by
    monoidal
  rw [h, ← whisker_exchange]
  simp only [Category.assoc]
  rw [reassoc_of% h', ExactPairing.evaluation_coevaluation]
  monoidal

/-- A twist which respects duals may act on either side of a pairing. -/
theorem whiskerLeft_comp_pairing [RightRigidCategory C] {t : ∀ X : C, X ≅ X}
    (ht : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (t Y).hom = (t X).hom ≫ f)
    (hd : ∀ X, ((t X).hom)ᘁ = (t Xᘁ).hom) (s : X ⊗ Y ⟶ 𝟙_ C) :
    X ◁ (t Y).hom ≫ s = (t X).hom ▷ Y ≫ s := by
  conv_lhs => rw [← bend_evaluation (W := Yᘁ) s]
  conv_rhs => rw [← bend_evaluation (W := Yᘁ) s]
  rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation, hd, ← comp_whiskerRight_assoc,
    ht, comp_whiskerRight_assoc]

/-- A morphism from an object that has a dual is determined by its mate. -/
theorem eq_of_coevaluation_comp [ExactPairing Y W] {f g : Y ⟶ V}
    (h : η_ Y W ≫ f ▷ W = η_ Y W ≫ g ▷ W) : f = g := by
  have key (f : Y ⟶ V) : f = (λ_ Y).inv ≫ (η_ Y W ≫ f ▷ W) ▷ Y ≫ (α_ V W Y).hom ≫ V ◁ ε_ Y W ≫
      (ρ_ V).hom := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, reassoc_of% ExactPairing.evaluation_coevaluation Y W]
    simp
  rw [key f, key g, h]

/-- A morphism to a product as one to the word of its two letters. -/
def word (x : 𝟙_ C ⟶ V ⊗ W) : 𝟙_ C ⟶ tensorWord [V, W] :=
  x ≫ V ◁ (ρ_ W).inv

theorem word_injective : Function.Injective (word : (𝟙_ C ⟶ V ⊗ W) → _) :=
  fun _ _ h => (cancel_mono (V ◁ (ρ_ W).inv)).1 h

theorem pairWord_word (p : Y ⊗ X ⟶ 𝟙_ C) (a : 𝟙_ C ⟶ W ⊗ Y) (b : 𝟙_ C ⟶ X ⊗ V) :
    (λ_ (𝟙_ C)).inv ≫ (word a ⊗ₘ word b) ≫ pairWord p [W] [V] = word (a ≫ W ◁ bend p b) := by
  show (λ_ (𝟙_ C)).inv ≫ ((a ≫ W ◁ (ρ_ Y).inv) ⊗ₘ (b ≫ X ◁ (ρ_ V).inv)) ≫
    (α_ W (Y ⊗ 𝟙_ C) (X ⊗ V ⊗ 𝟙_ C)).hom ≫ W ◁ ((ρ_ Y).hom ▷ (X ⊗ V ⊗ 𝟙_ C) ≫
      (α_ Y X (V ⊗ 𝟙_ C)).inv ≫ p ▷ (V ⊗ 𝟙_ C) ≫ (λ_ (V ⊗ 𝟙_ C)).hom) = _
  rw [word, bend, MonoidalCategory.tensorHom_def]
  monoidal

variable [BraidedCategory C]

theorem word_braid (θ : 𝟭 C ≅ 𝟭 C) (x : 𝟙_ C ⟶ V ⊗ W) :
    word x ≫ twistAt θ [] V [W] ≫ braidAt [] V W [] =
      word (x ≫ (θ.app V).hom ▷ W ≫ (β_ V W).hom) := by
  show (x ≫ V ◁ (ρ_ W).inv) ≫ (θ.app V).hom ▷ (W ⊗ 𝟙_ C) ≫ (α_ V W (𝟙_ C)).inv ≫
    (β_ V W).hom ▷ 𝟙_ C ≫ (α_ W V (𝟙_ C)).hom = _
  rw [word]
  monoidal

/-- A copairing may be braided on either side of a pairing. -/
theorem bend_braiding (p : Y ⊗ X ⟶ 𝟙_ C) (b : 𝟙_ C ⟶ V ⊗ X) : bend p (b ≫ (β_ V X).hom) =
    (λ_ Y).inv ≫ b ▷ Y ≫ (α_ V X Y).hom ≫ V ◁ ((β_ X Y).hom ≫ p) ≫ (ρ_ V).hom := by
  have h := BraidedCategory.braiding_naturality_left b Y
  rw [BraidedCategory.braiding_tensor_left_hom] at h
  have h' : b ▷ Y ≫ (α_ V X Y).hom ≫ V ◁ (β_ X Y).hom ≫ (α_ V Y X).inv ≫ (β_ V Y).hom ▷ X =
      (β_ (𝟙_ C) Y).hom ≫ Y ◁ b ≫ (α_ Y V X).inv := by
    rw [← reassoc_of% h]
    simp
  rw [← braiding_leftUnitor V, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    reassoc_of% BraidedCategory.braiding_naturality_right V p,
    BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc]
  rw [reassoc_of% h']
  simp [bend]

/-- **The pairing on the other side** is given by the twist and the braiding, if it is so for the
contractions of copairings. -/
theorem eq_of_exchange [RightRigidCategory C] {t : ∀ X : C, X ≅ X}
    (ht : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (t Y).hom = (t X).hom ≫ f)
    (hd : ∀ X, ((t X).hom)ᘁ = (t Xᘁ).hom) {p : Y ⊗ X ⟶ 𝟙_ C} {q : X ⊗ Y ⟶ 𝟙_ C}
    (h : ∀ (V W : C) (u : 𝟙_ C ⟶ V ⊗ X) (v : 𝟙_ C ⟶ Y ⊗ W),
      (v ≫ (t Y).hom ▷ W ≫ (β_ Y W).hom) ≫ W ◁ bend p (u ≫ (t V).hom ▷ X ≫ (β_ V X).hom) =
        (u ≫ V ◁ bend q v) ≫ (t V).hom ▷ W ≫ (β_ V W).hom) :
    q = (t X).hom ▷ Y ≫ (β_ X Y).hom ≫ p := by
  let e : ExactPairing Xᘁ X := BraidedCategory.exactPairing_swap X Xᘁ
  have h1 : bend p (η_ Xᘁ X ≫ (t Xᘁ).hom ▷ X ≫ (β_ Xᘁ X).hom) =
      bend p (η_ Xᘁ X ≫ (β_ Xᘁ X).hom) ≫ (t Xᘁ).hom := by
    rw [BraidedCategory.braiding_naturality_left, ← Category.assoc, bend_comp]
  have h2 := h Xᘁ Yᘁ (η_ Xᘁ X) (η_ Y Yᘁ)
  rw [h1, Category.assoc, Category.assoc, ← BraidedCategory.braiding_naturality_left,
    comp_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc, ← Category.assoc, cancel_mono,
    bend_braiding, comp_whiskerLeft_bend, comp_bend] at h2
  have h3 : X ◁ (t Y).hom ≫ (β_ X Y).hom ≫ p = q := by
    refine (tensorLeftHomEquiv Y Xᘁ X (𝟙_ C)).injective ?_
    rw [← cancel_mono (ρ_ Xᘁ).hom]
    simpa only [tensorLeftHomEquiv, Equiv.coe_fn_mk, Category.assoc] using
      eq_of_coevaluation_comp h2
  rw [← h3]
  exact whiskerLeft_comp_pairing ht hd _

end TensorCat.BakalovKirillov
