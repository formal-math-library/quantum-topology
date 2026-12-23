import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Word

/-!
# Values of words

The morphisms between powers of an object that are values of words of Frobenius operations are
closed under composition and under further factors in front and behind.

## Main definitions

* `FrobeniusWord.IsValue`: being the value of a word.

## Main results

* `FrobeniusWord.IsValue.whiskerRight`, `FrobeniusWord.IsValue.whiskerLeft`.
-/

open CategoryTheory MonoidalCategory

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Def

variable [BraidedCategory C] {A : C} [MonObj A] [ComonObj A]

/-- A morphism of powers is the value of a word. -/
def IsValue {a b : ℕ} (f : tensorPow A a ⟶ tensorPow A b) : Prop :=
  ∃ w : FrobeniusWord a b, w.eval A = f

/-- An identity is a value. -/
theorem IsValue.id (n : ℕ) : IsValue (𝟙 (tensorPow A n)) :=
  ⟨.id n, rfl⟩

/-- An exchange of neighbours is a value. -/
theorem IsValue.swapAt {n : ℕ} (k : Fin n) : IsValue (FrobeniusWord.swapAt A k) :=
  ⟨.swap k, rfl⟩

/-- A composite of values is one. -/
theorem IsValue.comp {a b c : ℕ} {f : tensorPow A a ⟶ tensorPow A b}
    {g : tensorPow A b ⟶ tensorPow A c} (hf : IsValue f) (hg : IsValue g) : IsValue (f ≫ g) := by
  obtain ⟨w, rfl⟩ := hf
  obtain ⟨w', rfl⟩ := hg
  exact ⟨w.comp w', rfl⟩

/-- A value with factors behind is one. -/
theorem IsValue.whiskerRight {a b : ℕ} {f : tensorPow A a ⟶ tensorPow A b} (hf : IsValue f)
    (k : ℕ) :
    IsValue ((tensorPowConcatIso A a k).inv ≫ f ▷ tensorPow A k ≫
      (tensorPowConcatIso A b k).hom) := by
  obtain ⟨w, rfl⟩ := hf
  exact ⟨w.behind k, by rw [eval_behind, Iso.inv_hom_id_assoc]⟩

end Def

variable [SymmetricCategory C] {A : C} [MonObj A] [ComonObj A]

/-- A value with one factor in front is one. -/
theorem IsValue.lift {a b : ℕ} {f : tensorPow A a ⟶ tensorPow A b} (hf : IsValue f) :
    IsValue (FrobeniusWord.lift A f) := by
  obtain ⟨w, rfl⟩ := hf
  exact ⟨w.inFront, eval_inFront A w⟩

/-- A value with factors in front is one. -/
theorem IsValue.whiskerLeft {a b : ℕ} {f : tensorPow A a ⟶ tensorPow A b} (hf : IsValue f) :
    ∀ k : ℕ, IsValue ((tensorPowConcatIso A k a).inv ≫ tensorPow A k ◁ f ≫
      (tensorPowConcatIso A k b).hom)
  | 0 => by
    have h : (λ_ (tensorPow A a)).inv ≫ 𝟙_ C ◁ f ≫ (λ_ (tensorPow A b)).hom = f := by simp
    rw [← h] at hf
    exact hf
  | k + 1 => by
    have key {P Q Q' R R' : C} (c : P ⊗ Q ≅ R) (c' : P ⊗ Q' ≅ R') (f : Q ⟶ Q') :
        (α_ A P Q ≪≫ whiskerLeftIso A c).inv ≫ (A ⊗ P) ◁ f ≫
            (α_ A P Q' ≪≫ whiskerLeftIso A c').hom = A ◁ (c.inv ≫ P ◁ f ≫ c'.hom) := by
      simp
    have h := (IsValue.whiskerLeft hf k).lift
    exact (key (tensorPowConcatIso A k a) (tensorPowConcatIso A k b) f).symm ▸ h

end Canon.FrobeniusWord
