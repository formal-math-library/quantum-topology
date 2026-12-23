/-
Two pairings of local systems on parallel curves.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Transport on a tensor product and on homomorphisms of local systems

Two parallel curves carry automorphisms `A` and `B`.  Writing elements of either space as
matrices, the tensor product is transported by `f ↦ B * f * Aᵀ` and the homomorphisms by
`f ↦ B * f * A⁻¹`.  For a companion matrix of order seven over the field with two elements the
first transport of `A` against itself fixes only zero, while the second fixes the identity.

## Main statements

* `FloerLinks.exists_tensor_transport_fixed_ne_hom_transport_fixed`: the two pairings differ.
-/

namespace FloerLinks

/-- The companion matrix of `X ^ 3 + X + 1`, with its inverse. -/
def companionSeven : GL (Fin 3) (ZMod 2) where
  val := !![0, 0, 1; 1, 0, 1; 0, 1, 0]
  inv := !![1, 1, 0; 0, 0, 1; 1, 0, 0]
  val_inv := by decide
  inv_val := by decide

/-- There is a local system whose square tensor transport fixes only zero while its transport on
endomorphisms fixes a non-zero element. -/
theorem exists_tensor_transport_fixed_ne_hom_transport_fixed :
    ∃ A : GL (Fin 3) (ZMod 2),
      (∀ f : Matrix (Fin 3) (Fin 3) (ZMod 2), A.val * f * A.val.transpose = f → f = 0) ∧
      ∃ f : Matrix (Fin 3) (Fin 3) (ZMod 2), A.val * f * (A⁻¹).val = f ∧ f ≠ 0 := by
  refine ⟨companionSeven, ?_, 1, ?_, one_ne_zero⟩
  · decide +kernel
  · rw [mul_one, Units.mul_inv]

end FloerLinks
