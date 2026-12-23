/-
The lantern identity of twists on three objects.
-/
import Canon.TensorCat.Ribbon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The lantern of twists

For three objects `P`, `Q`, `S` the twists of `P ⊗ Q ⊗ S` and of each of them are the product of
the twists of `P ⊗ Q`, of `Q ⊗ S` and of `P ⊗ S`, the last carried past `Q` on either side.

## Main definitions

* `Lyubashenko.MappingClass.skipUnder`, `Lyubashenko.MappingClass.skipOver`: the twist of `P ⊗ S`
  carried past `Q`.

## Main results

* `Lyubashenko.MappingClass.twist_lantern`, `Lyubashenko.MappingClass.twist_lantern'`: the two
  forms of the identity.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An endomorphism of `P ⊗ S`, with `P` carried past `Q`. -/
def skipUnder {P S : C} (Q : C) (f : P ⊗ S ⟶ P ⊗ S) : (P ⊗ Q) ⊗ S ⟶ (P ⊗ Q) ⊗ S :=
  (β_ P Q).hom ▷ S ⊗≫ Q ◁ f ⊗≫ (β_ P Q).inv ▷ S

/-- An endomorphism of `P ⊗ S`, with `S` carried past `Q`. -/
def skipOver {P S : C} (Q : C) (f : P ⊗ S ⟶ P ⊗ S) : (P ⊗ Q) ⊗ S ⟶ (P ⊗ Q) ⊗ S :=
  𝟙 _ ⊗≫ P ◁ (β_ Q S).hom ⊗≫ f ▷ Q ⊗≫ P ◁ (β_ Q S).inv ⊗≫ 𝟙 _

/-- The first way carried to the other strand. -/
theorem skipUnder_eq {P S : C} (Q : C) (f : P ⊗ S ⟶ P ⊗ S) :
    skipUnder Q f = 𝟙 _ ⊗≫ P ◁ (β_ S Q).inv ⊗≫ f ▷ Q ⊗≫ P ◁ (β_ S Q).hom ⊗≫ 𝟙 _ := by
  have h1 : (β_ P Q).hom ▷ S ⊗≫ 𝟙 (Q ⊗ (P ⊗ S)) =
      𝟙 _ ⊗≫ P ◁ (β_ S Q).inv ⊗≫ (β_ (P ⊗ S) Q).hom := by
    rw [braiding_tensor_left_hom]
    calc _ = 𝟙 _ ⊗≫ P ◁ ((β_ S Q).inv ≫ (β_ S Q).hom) ⊗≫ (β_ P Q).hom ▷ S ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; monoidal
      _ = _ := by monoidal
  calc skipUnder Q f = ((β_ P Q).hom ▷ S ⊗≫ 𝟙 (Q ⊗ (P ⊗ S))) ≫ Q ◁ f ⊗≫
        (β_ P Q).inv ▷ S := by simp only [skipUnder]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ S Q).inv ⊗≫ ((β_ (P ⊗ S) Q).hom ≫ Q ◁ f) ⊗≫ (β_ P Q).inv ▷ S := by
        rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ S Q).inv ⊗≫ f ▷ Q ⊗≫ P ◁ (β_ S Q).hom ⊗≫
        ((β_ P Q).hom ≫ (β_ P Q).inv) ▷ S := by
        rw [← braiding_naturality_left, braiding_tensor_left_hom]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

variable {t : ∀ X : C, X ⟶ X} (htn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ t Y = t X ≫ f)
  (ht : ∀ X Y : C, t (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (t X ⊗ₘ t Y))

include htn ht in
/-- **The lantern**, first form. -/
theorem twist_lantern (P Q S : C) :
    t ((P ⊗ Q) ⊗ S) ≫ ((t P ⊗ₘ t Q) ⊗ₘ t S) =
      (α_ P Q S).hom ≫ P ◁ t (Q ⊗ S) ≫ (α_ P Q S).inv ≫
        skipUnder Q (t (P ⊗ S)) ≫ t (P ⊗ Q) ▷ S := by
  have hα : t ((P ⊗ Q) ⊗ S) = (α_ P Q S).hom ≫ t (P ⊗ (Q ⊗ S)) ≫ (α_ P Q S).inv := by
    rw [reassoc_of% htn (α_ P Q S).hom]; simp
  have hM : (β_ P (Q ⊗ S)).hom ≫ (β_ (Q ⊗ S) P).hom =
      𝟙 _ ⊗≫ ((β_ P Q).hom ▷ S ⊗≫ Q ◁ ((β_ P S).hom ≫ (β_ S P).hom) ⊗≫ (β_ Q P).hom ▷ S) ⊗≫
        𝟙 _ := by
    rw [braiding_tensor_right_hom, braiding_tensor_left_hom]; monoidal
  have hskip : skipUnder Q (t (P ⊗ S)) ≫ t (P ⊗ Q) ▷ S =
      𝟙 _ ⊗≫ (β_ P Q).hom ▷ S ⊗≫ Q ◁ ((β_ P S).hom ≫ (β_ S P).hom) ⊗≫ (β_ Q P).hom ▷ S ⊗≫
        ((t P ⊗ₘ t Q) ⊗ₘ t S) ≫ (t P ▷ Q) ▷ S := by
    calc skipUnder Q (t (P ⊗ S)) ≫ t (P ⊗ Q) ▷ S
        = 𝟙 _ ⊗≫ (β_ P Q).hom ▷ S ⊗≫ Q ◁ ((β_ P S).hom ≫ (β_ S P).hom) ⊗≫
            Q ◁ (t P ⊗ₘ t S) ⊗≫ (((β_ P Q).inv ≫ (β_ P Q).hom) ≫ (β_ Q P).hom ≫
              (t P ⊗ₘ t Q)) ▷ S := by
          simp only [skipUnder, ht P S, ht P Q]; monoidal
      _ = 𝟙 _ ⊗≫ (β_ P Q).hom ▷ S ⊗≫ Q ◁ ((β_ P S).hom ≫ (β_ S P).hom) ⊗≫
            ((((Q ◁ t P) ⊗ₘ t S) ≫ ((β_ Q P).hom ⊗ₘ 𝟙 S)) ≫ ((t P ⊗ₘ t Q) ⊗ₘ 𝟙 S)) := by
          rw [Iso.inv_hom_id, Category.id_comp, tensorHom_id, tensorHom_id]
          monoidal
      _ = 𝟙 _ ⊗≫ (β_ P Q).hom ▷ S ⊗≫ Q ◁ ((β_ P S).hom ≫ (β_ S P).hom) ⊗≫
            (((β_ Q P).hom ⊗ₘ 𝟙 S) ≫ ((t P ⊗ₘ t Q) ⊗ₘ t S) ≫ ((t P ▷ Q) ⊗ₘ 𝟙 S)) := by
          simp only [tensorHom_comp_tensorHom, Category.comp_id,
            braiding_naturality_right, Category.assoc, ← tensorHom_id, htn]
      _ = _ := by
          rw [tensorHom_id, tensorHom_id]
          monoidal
  have hQS : P ◁ t (Q ⊗ S) ≫ (β_ P (Q ⊗ S)).hom ≫ (β_ (Q ⊗ S) P).hom =
      ((β_ P (Q ⊗ S)).hom ≫ (β_ (Q ⊗ S) P).hom) ≫ P ◁ t (Q ⊗ S) := by
    rw [braiding_naturality_right_assoc, braiding_naturality_left, Category.assoc]
  rw [hskip, hα, ht P (Q ⊗ S)]
  calc _ = (α_ P Q S).hom ≫ (((β_ P (Q ⊗ S)).hom ≫ (β_ (Q ⊗ S) P).hom) ≫ P ◁ t (Q ⊗ S)) ≫
        (α_ P Q S).inv ≫ (t P ▷ Q) ▷ S ≫ ((t P ⊗ₘ t Q) ⊗ₘ t S) := by
        rw [MonoidalCategory.tensorHom_def' (t P) (t (Q ⊗ S))]; monoidal
    _ = (α_ P Q S).hom ≫ P ◁ t (Q ⊗ S) ≫ ((β_ P (Q ⊗ S)).hom ≫ (β_ (Q ⊗ S) P).hom) ≫
        (α_ P Q S).inv ≫ ((t P ⊗ₘ t Q) ⊗ₘ t S) ≫ (t P ▷ Q) ▷ S := by
        rw [← hQS]
        simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, htn]
    _ = _ := by
        rw [hM]; monoidal

include htn ht in
/-- The two ways are conjugate by the twist of `Q ⊗ S`. -/
theorem skipOver_comp_twist (P Q S : C) :
    skipOver Q (t (P ⊗ S)) ≫ (α_ P Q S).hom ≫ P ◁ t (Q ⊗ S) ≫ (α_ P Q S).inv =
      (α_ P Q S).hom ≫ P ◁ t (Q ⊗ S) ≫ (α_ P Q S).inv ≫ skipUnder Q (t (P ⊗ S)) := by
  rw [skipUnder_eq]
  obtain ⟨T, hT⟩ : ∃ T, T = t (P ⊗ S) := ⟨_, rfl⟩
  have hQS : t (Q ⊗ S) = (β_ Q S).hom ≫ (t S ⊗ₘ t Q) ≫ (β_ S Q).hom := by
    rw [ht, braiding_naturality]
  have hc : P ◁ t S ≫ T = T ≫ P ◁ t S := by rw [hT, htn]
  rw [← hT, hQS]
  calc _ = 𝟙 _ ⊗≫ P ◁ (β_ Q S).hom ⊗≫ T ▷ Q ⊗≫ P ◁ ((β_ Q S).inv ≫ (β_ Q S).hom) ⊗≫
        P ◁ (t S ⊗ₘ t Q) ⊗≫ P ◁ (β_ S Q).hom ⊗≫ 𝟙 _ := by
        simp only [skipOver]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q S).hom ⊗≫ (T ≫ P ◁ t S) ▷ Q ⊗≫ P ◁ S ◁ t Q ⊗≫
        P ◁ (β_ S Q).hom ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q S).hom ⊗≫ (P ◁ t S) ▷ Q ⊗≫ (T ▷ Q ≫ (P ⊗ S) ◁ t Q) ⊗≫
        P ◁ (β_ S Q).hom ⊗≫ 𝟙 _ := by
        rw [← hc]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q S).hom ⊗≫ P ◁ (t S ⊗ₘ t Q) ⊗≫
        P ◁ ((β_ S Q).hom ≫ (β_ S Q).inv) ⊗≫ T ▷ Q ⊗≫
        P ◁ (β_ S Q).hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, MonoidalCategory.tensorHom_def, ← whisker_exchange]; monoidal
    _ = _ := by monoidal

include htn ht in
/-- **The lantern**, second form. -/
theorem twist_lantern' (P Q S : C) :
    t ((P ⊗ Q) ⊗ S) ≫ ((t P ⊗ₘ t Q) ⊗ₘ t S) =
      skipOver Q (t (P ⊗ S)) ≫ (α_ P Q S).hom ≫ P ◁ t (Q ⊗ S) ≫ (α_ P Q S).inv ≫
        t (P ⊗ Q) ▷ S := by
  rw [twist_lantern htn ht, reassoc_of% skipOver_comp_twist htn ht P Q S]

end Lyubashenko.MappingClass
