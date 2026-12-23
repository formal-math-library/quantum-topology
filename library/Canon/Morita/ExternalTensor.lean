/-
The tensor product over the ground ring of two bimodules.
-/
import Mathlib.LinearAlgebra.TensorProduct.Opposite
import Mathlib.RingTheory.TensorProduct.Maps
import Canon.Morita.RelativeTensor

/-!
# The tensor product of bimodules over the ground ring

Let `k` be a commutative ring. For an `(A, B)`-bimodule `X` and an `(A', B')`-bimodule `X'`,
the `k`-module `X ⊗[k] X'` is an `(A ⊗[k] A', B ⊗[k] B')`-bimodule, with
`(a ⊗ a') · (x ⊗ x') · (b ⊗ b') = (a · x · b) ⊗ (a' · x' · b')`.

## Main definitions

* `Morita.Bimodule.extTensor s s'`: this bimodule structure on `X ⊗[k] X'`.
* `Morita.Bimodule.Tensor.tensorComm s s' t t'`: the isomorphism
  `(X ⊗[k] X') ⊗_{B ⊗ B'} (Y ⊗[k] Y') ≃ (X ⊗_B Y) ⊗[k] (X' ⊗_{B'} Y')`,
  `(x ⊗ x') ⊗ (y ⊗ y') ↦ (x ⊗ y) ⊗ (x' ⊗ y')`.
-/

universe u

open scoped TensorProduct
open MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {A B C A' B' C' : Type*} [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [Ring C] [Algebra k C] [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B']
  [Ring C'] [Algebra k C']
  {X Y X' Y' : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']

/-- The left action of `A ⊗[k] A'` on `X ⊗[k] X'`: `(a ⊗ a') · (x ⊗ x') = (a · x) ⊗ (a' · x')`. -/
def extTensorLsmul (s : Bimodule k A B X) (s' : Bimodule k A' B' X') :
    A ⊗[k] A' →ₐ[k] Module.End k (X ⊗[k] X') :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map s.lsmul s'.lsmul)

/-- The right action of `B ⊗[k] B'` on `X ⊗[k] X'`:
`(x ⊗ x') · (b ⊗ b') = (x · b) ⊗ (x' · b')`. -/
def extTensorRsmul (s : Bimodule k A B X) (s' : Bimodule k A' B' X') :
    (B ⊗[k] B')ᵐᵒᵖ →ₐ[k] Module.End k (X ⊗[k] X') :=
  ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map s.rsmul s'.rsmul)).comp
      (Algebra.TensorProduct.opAlgEquiv k k B B').symm.toAlgHom

@[simp]
theorem extTensorLsmul_tmul (s : Bimodule k A B X) (s' : Bimodule k A' B' X') (a : A) (a' : A')
    (x : X) (x' : X') :
    extTensorLsmul s s' (a ⊗ₜ[k] a') (x ⊗ₜ[k] x') = s.lsmul a x ⊗ₜ[k] s'.lsmul a' x' :=
  rfl

@[simp]
theorem extTensorRsmul_tmul (s : Bimodule k A B X) (s' : Bimodule k A' B' X') (b : B) (b' : B')
    (x : X) (x' : X') :
    extTensorRsmul s s' (op (b ⊗ₜ[k] b')) (x ⊗ₜ[k] x') =
      s.rsmul (op b) x ⊗ₜ[k] s'.rsmul (op b') x' :=
  rfl

/-- The two actions on `X ⊗[k] X'` commute. -/
theorem extTensorLsmul_rsmul (s : Bimodule k A B X) (s' : Bimodule k A' B' X') (a : A ⊗[k] A')
    (b : (B ⊗[k] B')ᵐᵒᵖ) (x : X ⊗[k] X') :
    extTensorLsmul s s' a (extTensorRsmul s s' b x) =
      extTensorRsmul s s' b (extTensorLsmul s s' a x) := by
  obtain ⟨b, rfl⟩ := op_surjective b
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a₁ a₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a a' =>
    induction b using TensorProduct.induction_on with
    | zero => simp only [op_zero, map_zero, LinearMap.zero_apply]
    | add b₁ b₂ h₁ h₂ => simp only [op_add, map_add, LinearMap.add_apply, h₁, h₂]
    | tmul b b' =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul x x' =>
        simp only [extTensorRsmul_tmul, extTensorLsmul_tmul, s.lsmul_rsmul, s'.lsmul_rsmul]

/-- The tensor product over `k` of an `(A, B)`-bimodule `X` and an `(A', B')`-bimodule `X'`: the
`(A ⊗[k] A', B ⊗[k] B')`-bimodule `X ⊗[k] X'` with
`(a ⊗ a') · (x ⊗ x') · (b ⊗ b') = (a · x · b) ⊗ (a' · x' · b')`. -/
def extTensor (s : Bimodule k A B X) (s' : Bimodule k A' B' X') :
    Bimodule k (A ⊗[k] A') (B ⊗[k] B') (X ⊗[k] X') where
  lsmul := extTensorLsmul s s'
  rsmul := extTensorRsmul s s'
  lsmul_rsmul := extTensorLsmul_rsmul s s'

@[simp]
theorem extTensor_lsmul_tmul (s : Bimodule k A B X) (s' : Bimodule k A' B' X') (a : A) (a' : A')
    (x : X) (x' : X') :
    (s.extTensor s').lsmul (a ⊗ₜ[k] a') (x ⊗ₜ[k] x') = s.lsmul a x ⊗ₜ[k] s'.lsmul a' x' :=
  rfl

@[simp]
theorem extTensor_rsmul_tmul (s : Bimodule k A B X) (s' : Bimodule k A' B' X') (b : B) (b' : B')
    (x : X) (x' : X') :
    (s.extTensor s').rsmul (op (b ⊗ₜ[k] b')) (x ⊗ₜ[k] x') =
      s.rsmul (op b) x ⊗ₜ[k] s'.rsmul (op b') x' :=
  rfl

end Bimodule

end Morita
