import Canon.Other.Proofs.Category.Frobenius.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.End

/-!
# The Frobenius object of an ambidextrous adjunction

An adjunction `l ⊣ r` in a bicategory makes `l ≫ r` a monoid in the category of endomorphisms of
its source, and an adjunction `r ⊣ l` makes it a comonoid. If both are given, it is a Frobenius
object.

## Main definitions

* `Bicategory.Adjunction.monObj`, `Bicategory.Adjunction.comonObj_o`.

## Main results

* `Bicategory.Adjunction.isFrobeniusObj`.
-/

namespace CategoryTheory.Bicategory.Adjunction



universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}

/-- The monoid of an adjunction, in the endomorphisms of the source. -/
abbrev monObj (adj : l ⊣ r) : MonObj (l ≫ r : a ⟶ a) where
  one := adj.unit
  mul := 𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ adj.counit ▷ r ⊗≫ 𝟙 (l ≫ r)
  one_mul := by
    change adj.unit ▷ (l ≫ r) ≫
        (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ adj.counit ▷ r ⊗≫ 𝟙 (l ≫ r)) = (λ_ (l ≫ r)).hom
    calc _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ▷ r ⊗≫ 𝟙 _ := by
          dsimp [leftZigzag]; bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory
  mul_one := by
    change (l ≫ r) ◁ adj.unit ≫
        (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ adj.counit ▷ r ⊗≫ 𝟙 (l ≫ r)) = (ρ_ (l ≫ r)).hom
    calc _ = 𝟙 _ ⊗≫ l ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory
  mul_assoc := by
    let m := 𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ adj.counit ▷ r ⊗≫ 𝟙 (l ≫ r)
    change m ▷ (l ≫ r) ≫ m = (α_ (l ≫ r) (l ≫ r) (l ≫ r)).hom ≫ (l ≫ r) ◁ m ≫ m
    calc _ = 𝟙 _ ⊗≫ l ◁ (adj.counit ▷ (r ≫ l) ≫ 𝟙 b ◁ adj.counit) ▷ r ⊗≫ 𝟙 _ := by
          dsimp [m]; bicategory
      _ = _ := by rw [← whisker_exchange]; dsimp [m]; bicategory

/-- The comonoid of an adjunction, in the endomorphisms of the target. -/
abbrev comonObj_o (adj : r ⊣ l) : ComonObj (l ≫ r : a ⟶ a) where
  counit := adj.counit
  comul := 𝟙 (l ≫ r) ⊗≫ l ◁ adj.unit ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r)
  counit_comul := by
    change (𝟙 (l ≫ r) ⊗≫ l ◁ adj.unit ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r)) ≫
        adj.counit ▷ (l ≫ r) = (λ_ (l ≫ r)).inv
    calc _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ r ⊗≫ 𝟙 _ := by
          dsimp [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory
  comul_counit := by
    change (𝟙 (l ≫ r) ⊗≫ l ◁ adj.unit ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r)) ≫
        (l ≫ r) ◁ adj.counit = (ρ_ (l ≫ r)).inv
    calc _ = 𝟙 _ ⊗≫ l ◁ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          dsimp [leftZigzag]; bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory
  comul_assoc := by
    let d := 𝟙 (l ≫ r) ⊗≫ l ◁ adj.unit ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r)
    change d ≫ (l ≫ r) ◁ d = d ≫ d ▷ (l ≫ r) ≫ (α_ (l ≫ r) (l ≫ r) (l ≫ r)).hom
    calc _ = 𝟙 _ ⊗≫ l ◁ (adj.unit ▷ 𝟙 b ≫ (r ≫ l) ◁ adj.unit) ▷ r ⊗≫ 𝟙 _ := by
          dsimp [d]; bicategory
      _ = _ := by rw [← whisker_exchange]; dsimp [d]; bicategory

/-- The monoid and comonoid of an ambidextrous adjunction form a Frobenius object. -/
theorem isFrobeniusObj (adj : l ⊣ r) (adj' : r ⊣ l) :
    @Canon.IsFrobeniusObj (a ⟶ a) _ _ (l ≫ r) adj.monObj adj'.comonObj_o := by
  let m := 𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ adj.counit ▷ r ⊗≫ 𝟙 (l ≫ r)
  let d := 𝟙 (l ≫ r) ⊗≫ l ◁ adj'.unit ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r)
  refine @Canon.IsFrobeniusObj.mk (a ⟶ a) _ _ (l ≫ r) adj.monObj adj'.comonObj_o ?_ ?_
  · change (l ≫ r) ◁ d ≫ (α_ (l ≫ r) (l ≫ r) (l ≫ r)).inv ≫ m ▷ (l ≫ r) = m ≫ d
    calc _ = 𝟙 _ ⊗≫ l ◁ ((r ≫ l) ◁ adj'.unit ≫ adj.counit ▷ (r ≫ l)) ▷ r ⊗≫ 𝟙 _ := by
          dsimp [m, d]; bicategory
      _ = _ := by rw [whisker_exchange]; dsimp [m, d]; bicategory
  · change d ▷ (l ≫ r) ≫ (α_ (l ≫ r) (l ≫ r) (l ≫ r)).hom ≫ (l ≫ r) ◁ m = m ≫ d
    calc _ = 𝟙 _ ⊗≫ l ◁ (adj'.unit ▷ (r ≫ l) ≫ (r ≫ l) ◁ adj.counit) ▷ r ⊗≫ 𝟙 _ := by
          dsimp [m, d]; bicategory
      _ = _ := by rw [← whisker_exchange]; dsimp [m, d]; bicategory

end CategoryTheory.Bicategory.Adjunction
