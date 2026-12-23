import Canon.Other.Proofs.QuantumInvariant.TensorPlaces
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# The first place of a tensor power

The tensor power on one place more splits off its first factor. An endomorphism of two places
among the others passes through, and one of the first two places acts on the factors split off.

## Main definitions

* `Canon.consTensor`, `Canon.unconsTensor`: a factor put first and split off.
-/

noncomputable section

open TensorProduct Function

namespace Canon

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M]

/-- A factor put in front of a tensor power. -/
def consTensor (n : ℕ) : M ⊗[k] (⨂[k] _ : Fin n, M) →ₗ[k] ⨂[k] _ : Fin (n + 1), M :=
  TensorProduct.lift (PiTensorProduct.lift.toLinearMap ∘ₗ
    (PiTensorProduct.tprod k (s := fun _ : Fin (n + 1) => M)).curryLeft)

/-- The first factor split off a tensor power. -/
def unconsTensor (n : ℕ) : (⨂[k] _ : Fin (n + 1), M) →ₗ[k] M ⊗[k] (⨂[k] _ : Fin n, M) :=
  PiTensorProduct.lift (LinearMap.uncurryLeft (M := fun _ : Fin (n + 1) => M)
    { toFun := fun m => (TensorProduct.mk k M _ m).compMultilinearMap (PiTensorProduct.tprod k)
      map_add' := fun a b => MultilinearMap.ext fun v => by simp
      map_smul' := fun c a => MultilinearMap.ext fun v => by simp [smul_tmul'] })

@[simp]
theorem consTensor_tmul_tprod {n : ℕ} (m : M) (v : Fin n → M) :
    consTensor n (m ⊗ₜ[k] PiTensorProduct.tprod k v) = PiTensorProduct.tprod k (Fin.cons m v) := by
  simp [consTensor]

@[simp]
theorem unconsTensor_tprod {n : ℕ} (v : Fin (n + 1) → M) :
    unconsTensor n (PiTensorProduct.tprod k v) =
      v 0 ⊗ₜ[k] PiTensorProduct.tprod k (Fin.tail v) := by
  simp [unconsTensor]

/-- Splitting off undoes putting in front. -/
theorem unconsTensor_consTensor {n : ℕ} (z : M ⊗[k] (⨂[k] _ : Fin n, M)) :
    unconsTensor n (consTensor n z) = z := by
  induction z with
  | zero => simp
  | tmul m r =>
    induction r using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      rw [tmul_smul, map_smul, map_smul, consTensor_tmul_tprod, unconsTensor_tprod, Fin.cons_zero,
        Fin.tail_cons]
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- An endomorphism on two later places passes through the first. -/
theorem pairMap_succ_consTensor {n : ℕ} (T : Module.End k (M ⊗[k] M)) {i j : Fin n} (h : i ≠ j)
    (h' : i.succ ≠ j.succ) (m : M) (r : ⨂[k] _ : Fin n, M) :
    pairMap T h' (consTensor n (m ⊗ₜ[k] r)) = consTensor n (m ⊗ₜ[k] pairMap T h r) := by
  induction r using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [tmul_smul, map_smul, consTensor_tmul_tprod, pairMap_tprod, Fin.cons_succ]
    congr 1
    generalize T (v i ⊗ₜ v j) = z
    induction z with
    | zero => simp
    | tmul x y =>
      rw [insertPair_tmul, insertPair_tmul, consTensor_tmul_tprod]
      exact congrArg _ (by rw [← Fin.cons_update, ← Fin.cons_update])
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

/-- An endomorphism of the first two places acts on the two factors split off. -/
theorem pairMap_zero_one_consTensor {n : ℕ} (T : Module.End k (M ⊗[k] M))
    (h : (0 : Fin (n + 2)) ≠ Fin.succ 0) (a b : M) (r : ⨂[k] _ : Fin n, M) :
    pairMap T h (consTensor (n + 1) (a ⊗ₜ[k] consTensor n (b ⊗ₜ[k] r))) =
      consTensor (n + 1) ((consTensor n).lTensor M
        (TensorProduct.assoc k M M _ (T (a ⊗ₜ[k] b) ⊗ₜ[k] r))) := by
  induction r using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [tmul_smul, map_smul, consTensor_tmul_tprod, pairMap_tprod, Fin.cons_zero,
      Fin.cons_succ]
    congr 1
    generalize T (a ⊗ₜ b) = z
    induction z with
    | zero => simp
    | tmul x y =>
      rw [insertPair_tmul]
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, consTensor_tmul_tprod]
      refine congrArg _ ?_
      rw [Fin.update_cons_zero, ← Fin.cons_update, Fin.update_cons_zero]
    | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

end Canon

end
