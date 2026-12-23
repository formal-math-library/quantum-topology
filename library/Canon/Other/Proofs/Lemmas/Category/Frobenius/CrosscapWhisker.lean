import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapNormal
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.WordValue

/-!
# Composites of operations with involutions and crosscaps beside further factors

The composites of Frobenius operations, exchanges, involutions and crosscaps are closed under
further factors in front and behind, and contain the involutions of any set of factors.

## Main results

* `FrobeniusWord.IsCrosscapHom.whiskerRight`, `FrobeniusWord.IsCrosscapHom.whiskerLeft`;
* `FrobeniusWord.IsCrosscapHom.pointwise`.
-/

open CategoryTheory MonoidalCategory

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A : C}
  [MonObj A] [ComonObj A] {φ : A ⟶ A} {θ : 𝟙_ C ⟶ A} {a b : ℕ}
  {x : tensorPow A a ⟶ tensorPow A b}

/-- A value of a word is a composite. -/
theorem IsValue.isCrosscapHom (φ : A ⟶ A) (θ : 𝟙_ C ⟶ A) (hx : IsValue x) :
    IsCrosscapHom φ θ x := by
  obtain ⟨w, rfl⟩ := hx
  exact .word w

/-- A composite with one factor in front is one. -/
theorem IsCrosscapHom.lift (hx : IsCrosscapHom φ θ x) :
    IsCrosscapHom φ θ (FrobeniusWord.lift A x) := by
  induction hx with
  | word w => exact eval_inFront A w ▸ .word _
  | involution n =>
    have h : FrobeniusWord.lift A (mapHead A φ n) =
        swapHead A n ≫ mapHead A φ (n + 1) ≫ swapHead A n := by
      rw [mapHead_swapHead, swapHead_swapHead_assoc]
    have hs : IsCrosscapHom φ θ (swapHead A n) := .word (.swap (0 : Fin (n + 1)))
    exact h ▸ hs.comp (.comp (.involution _) hs)
  | crosscap n =>
    exact consState_swapHead θ n ▸
      (IsCrosscapHom.crosscap _).comp (.word (.swap (0 : Fin (n + 1))))
  | comp _ _ hf hg =>
    rw [lift_comp]
    exact .comp hf hg

/-- A composite with factors behind is one. -/
theorem IsCrosscapHom.whiskerRight (hx : IsCrosscapHom φ θ x) (k : ℕ) :
    IsCrosscapHom φ θ ((tensorPowConcatIso A a k).inv ≫ x ▷ tensorPow A k ≫
      (tensorPowConcatIso A b k).hom) := by
  induction hx with
  | word w => exact IsValue.isCrosscapHom φ θ (IsValue.whiskerRight ⟨w, rfl⟩ k)
  | involution n =>
    have h {Q Q' P : C} (c : Q ⊗ P ≅ Q') : (α_ A Q P ≪≫ whiskerLeftIso A c).inv ≫
        (φ ▷ Q) ▷ P ≫ (α_ A Q P ≪≫ whiskerLeftIso A c).hom = φ ▷ Q' := by
      calc _ = A ◁ c.inv ≫ φ ▷ (Q ⊗ P) ≫ A ◁ c.hom := by
            simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeftIso_inv]
            monoidal
        _ = _ := by rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc,
          Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact (h (tensorPowConcatIso A n k)).symm ▸ .involution _
  | crosscap n =>
    have h {Q Q' P : C} (c : Q ⊗ P ≅ Q') : c.inv ≫ ((λ_ Q).inv ≫ θ ▷ Q) ▷ P ≫
        (α_ A Q P ≪≫ whiskerLeftIso A c).hom = (λ_ Q').inv ≫ θ ▷ Q' := by
      rw [Iso.inv_comp_eq]
      calc _ = (λ_ (Q ⊗ P)).inv ≫ θ ▷ (Q ⊗ P) ≫ A ◁ c.hom := by
            simp only [Iso.trans_hom, whiskerLeftIso_hom]; monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    exact (h (tensorPowConcatIso A n k)).symm ▸ .crosscap _
  | comp _ _ hf hg =>
    convert hf.comp hg using 1
    simp

/-- A composite with factors in front is one. -/
theorem IsCrosscapHom.whiskerLeft (hx : IsCrosscapHom φ θ x) : ∀ k : ℕ,
    IsCrosscapHom φ θ ((tensorPowConcatIso A k a).inv ≫ tensorPow A k ◁ x ≫
      (tensorPowConcatIso A k b).hom)
  | 0 => by
    have h : (λ_ (tensorPow A a)).inv ≫ 𝟙_ C ◁ x ≫ (λ_ (tensorPow A b)).hom = x := by simp
    rw [← h] at hx
    exact hx
  | k + 1 => by
    have key {P Q Q' R R' : C} (c : P ⊗ Q ≅ R) (c' : P ⊗ Q' ≅ R') (f : Q ⟶ Q') :
        (α_ A P Q ≪≫ whiskerLeftIso A c).inv ≫ (A ⊗ P) ◁ f ≫
            (α_ A P Q' ≪≫ whiskerLeftIso A c').hom = A ◁ (c.inv ≫ P ◁ f ≫ c'.hom) := by
      simp
    exact (key (tensorPowConcatIso A k a) (tensorPowConcatIso A k b) x).symm ▸
      (hx.whiskerLeft k).lift

/-- Reflections of some of the factors are composites. -/
theorem IsCrosscapHom.pointwise (φ : A ⟶ A) (θ : 𝟙_ C ⟶ A) :
    ∀ {n : ℕ} (e : Fin n → Bool), IsCrosscapHom φ θ (FrobeniusWord.pointwise A (twist φ ∘ e))
  | 0, _ => .word (.id 0)
  | n + 1, e => by
    rw [pointwise_succ]
    refine .comp ?_ (IsCrosscapHom.pointwise φ θ (e ∘ Fin.succ)).lift
    cases h : e 0 with
    | false =>
      rw [Function.comp_apply, h, twist, mapHead_id]
      exact .word (.id _)
    | true =>
      rw [Function.comp_apply, h, twist]
      exact .involution n

end Canon.FrobeniusWord
