import Canon.Other.Proofs.Algebra.MoritaBicategory.Elements
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tensor products of algebras and of bimodules over the ground ring
-/

universe u

namespace Canon.Alg2

open CategoryTheory
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A A' B B' : Alg2 k}

/-- The tensor product over `k` of two algebras. -/
abbrev tensorAlg (A A' : Alg2 k) : Alg2 k := ⟨A ⊗[k] A'⟩

/-- The tensor product over `k` of a `B`-`A`-bimodule and a `B'`-`A'`-bimodule, a bimodule over
`B ⊗ B'` and `A ⊗ A'` with each algebra acting on its own factor.

-/
noncomputable def tensorBimodule (M : A ⟶ B) (M' : A' ⟶ B') :
    tensorAlg A A' ⟶ tensorAlg B B' :=
  ofActions k (tensorAlg A A') (tensorAlg B B') (ModuleCat.of k (space M ⊗[k] space M'))
    (TensorProduct.map₂ (lact M) (lact M')) (TensorProduct.map₂ (ract M) (ract M'))
    (fun x => by
      induction x using TensorProduct.induction_on with
      | zero => exact map_zero _
      | tmul m m' =>
        exact congrArg₂ (fun y y' => y ⊗ₜ[k] y') (lact_one M m) (lact_one M' m')
      | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy))
    (fun b b' x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul m m' =>
        induction b using TensorProduct.induction_on with
        | zero => rw [zero_mul, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
        | add b₁ b₂ h₁ h₂ =>
          rw [add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h₁, h₂]
        | tmul p p' =>
          induction b' using TensorProduct.induction_on with
          | zero => rw [mul_zero, map_zero, LinearMap.zero_apply, map_zero]
          | add b₁ b₂ h₁ h₂ =>
            rw [mul_add, map_add, map_add, LinearMap.add_apply, h₁, h₂, LinearMap.add_apply,
              map_add]
          | tmul q q' =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            exact congrArg₂ (fun y y' => y ⊗ₜ[k] y') (lact_mul M p q m) (lact_mul M' p' q' m')
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy])
    (fun x => by
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, LinearMap.zero_apply]
      | tmul m m' =>
        exact congrArg₂ (fun y y' => y ⊗ₜ[k] y') (ract_one M m) (ract_one M' m')
      | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy])
    (fun x a a' => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul m m' =>
        induction a using TensorProduct.induction_on with
        | zero => simp
        | add b₁ b₂ h₁ h₂ =>
          rw [add_mul, map_add, map_add, h₁, h₂, map_add, LinearMap.add_apply]
        | tmul p p' =>
          induction a' using TensorProduct.induction_on with
          | zero => rw [mul_zero, map_zero, map_zero]
          | add b₁ b₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add]
          | tmul q q' =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            exact congrArg₂ (fun y y' => y ⊗ₜ[k] y') (ract_mul M m p q) (ract_mul M' m' p' q')
      | add x y hx hy =>
        rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy, map_add,
          LinearMap.add_apply])
    (fun b x a => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul m m' =>
        induction b using TensorProduct.induction_on with
        | zero => simp
        | add b₁ b₂ h₁ h₂ =>
          rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, h₁, h₂,
            LinearMap.add_apply]
        | tmul p p' =>
          induction a using TensorProduct.induction_on with
          | zero => simp
          | add b₁ b₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add, map_add]
          | tmul q q' =>
            exact congrArg₂ (fun y y' => y ⊗ₜ[k] y') (ract_lact M p m q) (ract_lact M' p' m' q')
      | add x y hx hy =>
        rw [map_add, map_add, LinearMap.add_apply, hx, hy, map_add, LinearMap.add_apply, map_add])

end Canon.Alg2
