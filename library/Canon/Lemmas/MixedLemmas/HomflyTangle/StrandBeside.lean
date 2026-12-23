/-
Braiding generators beside one more tensor factor on the right.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Semisimple.HandlePower

/-!
# Braiding generators beside one more factor

The generator `i` of the braid action on `X^{⊗(n+1)}`, tensored on the right with the identity of
`X`, is the generator `i` of the braid action on `X^{⊗(n+2)}`.

## Main results

* `MixedLemmas.gen_whiskerRight`: this equality.
-/

open CategoryTheory MonoidalCategory BraidRep CategoryTheory.Semisimple

universe v u

namespace MixedLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of the first two factors, beside one more object on the right that is merged with
the remaining factors. -/
theorem braidFirst_whiskerRight (X Y Z : C) {W : C} (f : Y ⊗ Z ⟶ W) :
    (braidFirst X Y).hom ▷ Z ≫ (α_ X (X ⊗ Y) Z).hom ≫ X ◁ ((α_ X Y Z).hom ≫ X ◁ f) =
      ((α_ X (X ⊗ Y) Z).hom ≫ X ◁ ((α_ X Y Z).hom ≫ X ◁ f)) ≫ (braidFirst X W).hom := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← braidFirst_naturality]
  simp only [braidFirst_hom]
  monoidal

/-- **A generator beside one more factor is the generator with the same index.** -/
theorem gen_whiskerRight (X : C) : ∀ (n : ℕ) (i : Fin n),
    (gen X n i).hom ▷ X ≫ (tensorPowSuccIso X (n + 1)).inv =
      (tensorPowSuccIso X (n + 1)).inv ≫ (gen X (n + 1) i.castSucc).hom
  | 0, i => i.elim0
  | n + 1, i => by
    have e (m : ℕ) : (tensorPowSuccIso X (m + 1)).inv =
        (α_ X (tensorPow X m) X).hom ≫ X ◁ (tensorPowSuccIso X m).inv := rfl
    induction i using Fin.cases with
    | zero =>
      rw [e (n + 1), e n]
      exact braidFirst_whiskerRight X (tensorPow X n) X (tensorPowSuccIso X n).inv
    | succ j =>
      change (X ◁ (gen X n j).hom) ▷ X ≫ _ = _ ≫ X ◁ (gen X (n + 1) j.castSucc).hom
      rw [e (n + 1), Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← gen_whiskerRight X n j,
        MonoidalCategory.whiskerLeft_comp]
      simp

end MixedLemmas
