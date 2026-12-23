import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Fox free differential calculus

The Fox derivatives on a free group and the Jacobian matrix of a presentation, pushed to a ring by
a multiplicative map on the free group.
-/

noncomputable section

namespace Canon

open MonoidAlgebra

variable {α : Type*} [DecidableEq α]

/-- The free group acting on its integral group ring by left multiplication, as a map to the
automorphisms of the additive group written multiplicatively. -/
def foxAction : FreeGroup α →* MulAut (Multiplicative (MonoidAlgebra ℤ (FreeGroup α))) where
  toFun g := AddEquiv.toMultiplicative
    { toFun := fun x => of ℤ _ g * x
      invFun := fun x => of ℤ _ g⁻¹ * x
      left_inv := fun x => by
        show of ℤ _ g⁻¹ * (of ℤ _ g * x) = x
        rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      right_inv := fun x => by
        show of ℤ _ g * (of ℤ _ g⁻¹ * x) = x
        rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
      map_add' := fun x y => mul_add _ x y }
  map_one' := MulEquiv.ext fun x => congrArg Multiplicative.ofAdd
    ((congrArg (· * x.toAdd) (map_one (of ℤ (FreeGroup α)))).trans (one_mul _))
  map_mul' g h := MulEquiv.ext fun x => congrArg Multiplicative.ofAdd
    ((congrArg (· * x.toAdd) (map_mul (of ℤ (FreeGroup α)) g h)).trans (mul_assoc _ _ _))

/-- The homomorphism to the semidirect product whose first coordinate is the `j`-th derivative. -/
def foxHom (j : α) :
    FreeGroup α →* Multiplicative (MonoidAlgebra ℤ (FreeGroup α)) ⋊[foxAction] FreeGroup α :=
  FreeGroup.lift fun i =>
    ⟨Multiplicative.ofAdd (if i = j then 1 else 0), FreeGroup.of i⟩

/-- The Fox derivative `∂w/∂xⱼ` of a word `w` of a free group, in the integral group ring: it
vanishes on the generators other than `xⱼ`, is `1` on `xⱼ`, and obeys `∂(uv) = ∂u + u ∂v`.

-/
def foxDerivative (j : α) (w : FreeGroup α) : MonoidAlgebra ℤ (FreeGroup α) :=
  Multiplicative.toAdd (foxHom j w).left

/-- The Fox derivative matrix `(∂rᵢ/∂xⱼ)` of the relators `r`, with its entries pushed to a ring by
`φ`: along the inclusion in the group ring it is the derivative matrix itself, and along a map of the
presented group onto its free abelianisation it is the Alexander matrix of the presentation.

-/
def foxMatrix {κ R : Type*} [Ring R] (φ : FreeGroup α →* R) (r : κ → FreeGroup α) :
    Matrix κ α R :=
  Matrix.of fun k j => MonoidAlgebra.lift ℤ R (FreeGroup α) φ (foxDerivative j (r k))

end Canon
