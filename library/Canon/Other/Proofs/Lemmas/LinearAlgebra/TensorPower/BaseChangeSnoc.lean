import Canon.Other.Proofs.Lemmas.LinearAlgebra.TensorPower.BaseChange
import Canon.Other.Proofs.Lemmas.LinearAlgebra.TensorPower.Snoc

/-!
# Base change of tensor powers and the last factor

The base change of `M^{⊗(n+1)}` is that of `M^{⊗n}` tensor that of `M`, compatibly with the
comparison of the base change of a tensor power with the tensor power of the base change.

## Main definitions

* `Canon.baseChangeSnoc`: the isomorphism.
-/

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

noncomputable section

namespace Canon

universe u

variable {R : Type u} [CommRing R] (T : Type u) [CommRing T] [Algebra R T] (M : Type u)
  [AddCommGroup M] [Module R M] (n : ℕ)

/-- The base change of `M^{⊗n}` tensor that of `M` is that of `M^{⊗(n+1)}`. -/
def baseChangeSnoc :
    (T ⊗[R] (⨂[R] _ : Fin n, M)) ⊗[T] (T ⊗[R] M) ≃ₗ[T] T ⊗[R] (⨂[R] _ : Fin (n + 1), M) :=
  (distribBaseChange R T (⨂[R] _ : Fin n, M) M).symm.trans
    (LinearEquiv.baseChange R T _ _ (tensorSnoc R M n))

/-- The value on extended tensors. -/
theorem baseChangeSnoc_tmul (a : T) (x : ⨂[R] _ : Fin n, M) (m : M) :
    baseChangeSnoc T M n ((a ⊗ₜ x) ⊗ₜ ((1 : T) ⊗ₜ m)) = a ⊗ₜ tensorSnoc R M n (x ⊗ₜ m) := by
  simp [baseChangeSnoc]

/-- The comparison with the tensor power of the base change splits off the last factor. -/
theorem baseChangeTensorPower_baseChangeSnoc (z : T ⊗[R] (⨂[R] _ : Fin n, M)) (w : T ⊗[R] M) :
    baseChangeTensorPower T M (n + 1) (baseChangeSnoc T M n (z ⊗ₜ w)) =
      tensorSnoc T (T ⊗[R] M) n (baseChangeTensorPower T M n z ⊗ₜ w) := by
  induction w with
  | zero => simp
  | add w w' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
  | tmul c m =>
    rw [← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, map_smul, map_smul, map_smul]
    congr 1
    induction z with
    | zero => simp
    | add z z' h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
    | tmul a x =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul,
        ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]
      congr 1
      induction x using PiTensorProduct.induction_on with
      | add x y h h' =>
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h, h']
      | smul_tprod r v =>
        rw [TensorProduct.tmul_smul, ← algebraMap_smul T r, map_smul, ← TensorProduct.smul_tmul',
          ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]
        congr 1
        rw [baseChangeSnoc_tmul, tensorSnoc_tmul, baseChangeTensorPower_tprod,
          baseChangeTensorPower_tprod, tensorSnoc_tmul]
        refine congrArg _ (funext fun j => ?_)
        induction j using Fin.lastCases with
        | last => simp
        | cast j => simp

end Canon

end
