import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Adic systems

## Main definition

* `Supplements.WebsterWilliamson.IsAdicSystem ℓ H`: each object of the projective system `H` is
  the quotient of the next one by a power of `ℓ`.
-/

open CategoryTheory Limits Opposite

namespace Supplements.WebsterWilliamson

/-- A projective system is adic, if its `m`-th object is the quotient of the next one by `ℓ ^ m`. -/
def IsAdicSystem {A : Type*} [Category* A] [Preadditive A] (ℓ : ℕ) (H : ℕᵒᵖ ⥤ A) : Prop :=
  ∀ m : ℕ, ∃ w : (ℓ ^ m • 𝟙 (H.obj (op (m + 1)))) ≫ H.map (homOfLE m.le_succ).op = 0,
    Nonempty (IsColimit (CokernelCofork.ofπ _ w))

end Supplements.WebsterWilliamson
