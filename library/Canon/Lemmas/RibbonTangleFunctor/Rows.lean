import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# Rows and words

The ends of a ribbon graph are a bracketed row of signed colours, an object of the free monoidal
category. The ends of a ribbon tangle are a word of directed colours. The sign `+` (`true`) stands
for the direction downwards (`false`).

## Main definitions

* `word X`: the word of a row.
* `row x`: the row of a word, bracketed from the right.
* `toRow X`: the rebracketing of a row to the row of its word.
-/

open CategoryTheory MonoidalCategory

universe u

namespace ComparisonTheorems.RibbonTangleFunctor

variable {V : Type u}

/-- The word of directed colours of a bracketed row of signed colours. -/
def word : FreeMonoidalCategory (V × Bool) → List (V × Bool)
  | .of a => [(a.1, !a.2)]
  | .unit => []
  | .tensor X Y => word X ++ word Y

/-- The row of signed colours of a word of directed colours, bracketed from the right. -/
def row : List (V × Bool) → FreeMonoidalCategory (V × Bool)
  | [] => .unit
  | [a] => .of (a.1, !a.2)
  | a :: b :: x => .tensor (.of (a.1, !a.2)) (row (b :: x))

/-- The word of the row of a word is the word. -/
theorem word_row : ∀ x : List (V × Bool), word (row x) = x
  | [] => rfl
  | [a] => by simp [row, word]
  | a :: b :: x => by
    rw [row, word, word_row (b :: x)]
    simp [word]

/-- The rebracketing of the rows of two words side by side to the row of the concatenation. -/
def rowTensor : ∀ x y : List (V × Bool), row x ⊗ row y ⟶ row (x ++ y)
  | [], y => (λ_ (row y)).hom
  | [a], [] => (ρ_ (row [a])).hom
  | [a], b :: y => 𝟙 (row (a :: b :: y))
  | a :: b :: x, y => (α_ (.of (a.1, !a.2)) (row (b :: x)) (row y)).hom ≫
      .of (a.1, !a.2) ◁ rowTensor (b :: x) y

/-- The rebracketing of a row to the row of its word. -/
def toRow : ∀ X : FreeMonoidalCategory (V × Bool), X ⟶ row (word X)
  | .of a => eqToHom (by simp [word, row])
  | .unit => 𝟙 _
  | .tensor X Y => (toRow X ⊗ₘ toRow Y) ≫ rowTensor _ _

end ComparisonTheorems.RibbonTangleFunctor
