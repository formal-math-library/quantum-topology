import Canon.Lemmas.Links3.SegalSpace.MappingSpace
import Canon.Lemmas.Links3.SegalSpace.NerveSpace
import Mathlib.CategoryTheory.SingleObj

/-!
# Mapping spaces of the discrete nerve of a category

The objects of a mapping space of the discrete nerve of a category are the arrows of the category
between the two objects.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Published3.SegalSpace

open nerveSpace (obj)

variable {C : Type u} [Category.{v} C]

/-- An arrow of the discrete nerve goes from `x` to `y` when it does so in the category. -/
theorem mem_nerve_iff {n : ℕ} (x y : C) (s : (nerve C) _⦋1⦌) :
    (show (((nerveSpace (0 : Fin (n + 1)) C).curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌ from s) ∈
        (chainSpace.level (nerveSpace 0 C) ![obj x, obj y] (op (zeroIndex n))).obj (op ⦋0⦌) ↔
      (nerve C).δ 1 s = ComposableArrows.mk₀ x ∧ (nerve C).δ 0 s = ComposableArrows.mk₀ y := by
  rw [mem_level_zero_iff, Fin.forall_fin_two]
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
  rw [e₁, e₀]
  rfl

/-- The objects of the mapping space of the discrete nerve are the arrows of the category. -/
def homEquiv {n : ℕ} (x y : C) :
    (mappingSpace (nerveSpace (0 : Fin (n + 1)) C) (obj x) (obj y)).Obj ≃ (x ⟶ y) :=
  Equiv.trans
    { toFun p := SSet.Edge.mk (X := nerve C) p.1 ((mem_nerve_iff x y _).1 p.2).1
        ((mem_nerve_iff x y _).1 p.2).2
      invFun e := ⟨e.edge, (mem_nerve_iff x y _).2 ⟨e.src_eq, e.tgt_eq⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    nerve.homEquiv

/-- A natural number as an arrow of the discrete nerve of the additive monoid of the natural
numbers, a category with one object. -/
def number (a : ℕ) : (mappingSpace (nerveSpace (0 : Fin 1) (SingleObj (Multiplicative ℕ)))
    (obj (SingleObj.star _)) (obj (SingleObj.star _))).Obj :=
  (homEquiv (C := SingleObj (Multiplicative ℕ)) _ _).symm (Multiplicative.ofAdd a)

end Published3.SegalSpace
