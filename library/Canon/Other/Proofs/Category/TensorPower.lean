import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Tensor powers of an object

The powers `V^⊗n` of an object of a monoidal category, bracketed to the right, and the
associativity isomorphism that moves the outer factor from one end to the other.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The `n`-th tensor power of `V`, bracketed to the right: the empty power is the unit and the
power `n + 1` is `V ⊗ V^⊗n`. -/
def tensorPow (V : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => V ⊗ tensorPow V n

@[simp]
theorem tensorPow_zero (V : C) : tensorPow V 0 = 𝟙_ C := rfl

@[simp]
theorem tensorPow_succ (V : C) (n : ℕ) : tensorPow V (n + 1) = V ⊗ tensorPow V n := rfl

/-- The rebracketing isomorphism `V^⊗n ⊗ V ≅ V^⊗(n+1)`, made of associators and unitors alone. -/
def tensorPowSuccIso (V : C) : ∀ n : ℕ, tensorPow V n ⊗ V ≅ tensorPow V (n + 1)
  | 0 => λ_ V ≪≫ (ρ_ V).symm
  | n + 1 => α_ V (tensorPow V n) V ≪≫ whiskerLeftIso V (tensorPowSuccIso V n)

end Canon
