import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Tensor products of finite lists of objects

The tensor product of a list of objects of a monoidal category, bracketed to the right, and the
rebracketing isomorphism for a concatenation.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w}

/-- The tensor product of the objects `f a`, `a` running through a list, bracketed to the right
and ended by the unit. -/
def tensorList (f : α → C) : List α → C
  | [] => 𝟙_ C
  | a :: l => f a ⊗ tensorList f l

@[simp]
theorem tensorList_nil (f : α → C) : tensorList f [] = 𝟙_ C := rfl

@[simp]
theorem tensorList_cons (f : α → C) (a : α) (l : List α) :
    tensorList f (a :: l) = f a ⊗ tensorList f l := rfl

/-- The product of a concatenation is the tensor product of the products, by associators and
unitors alone. -/
def tensorListAppendIso (f : α → C) :
    ∀ l m : List α, tensorList f (l ++ m) ≅ tensorList f l ⊗ tensorList f m
  | [], m => (λ_ (tensorList f m)).symm
  | a :: l, m => whiskerLeftIso (f a) (tensorListAppendIso f l m) ≪≫
      (α_ (f a) (tensorList f l) (tensorList f m)).symm

@[simp]
theorem tensorListAppendIso_nil (f : α → C) (m : List α) :
    tensorListAppendIso f [] m = (λ_ (tensorList f m)).symm := rfl

@[simp]
theorem tensorListAppendIso_cons (f : α → C) (a : α) (l m : List α) :
    tensorListAppendIso f (a :: l) m = whiskerLeftIso (f a) (tensorListAppendIso f l m) ≪≫
      (α_ (f a) (tensorList f l) (tensorList f m)).symm := rfl

/-- The product of a one-element list is that element. -/
def tensorListSingletonIso (f : α → C) (a : α) : tensorList f [a] ≅ f a := ρ_ (f a)

end Canon
