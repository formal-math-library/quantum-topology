import Canon.Other.Proofs.FiniteType.KZMonodromy
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Coefficients of operators over formal power series

An operator on `ℂ⟦ℏ⟧ ⊗ V^{⊗n}` has coefficient operators on `V^{⊗n}`; they determine it when `V`
is finite-dimensional, and multiply by the Cauchy product.
-/

noncomputable section

open scoped TensorProduct
open Finset

namespace Canon.FiniteType.KZ

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}

/-- The coefficient of `ℏ^m` of a pure tensor. -/
theorem coeffMap_tmul (m : ℕ) (f : PowerSeries ℂ) (w : ⨂[ℂ] _ : Fin n, V) :
    coeffMap V n m (f ⊗ₜ w) = PowerSeries.coeff m f • w := by
  simp [coeffMap]

/-- Coefficients of a multiple by a power series. -/
theorem coeffMap_smul (m : ℕ) (f : PowerSeries ℂ)
    (x : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) :
    coeffMap V n m (f • x) =
      ∑ p ∈ antidiagonal m, PowerSeries.coeff p.1 f • coeffMap V n p.2 x := by
  induction x with
  | zero => simp
  | tmul g w =>
    simp [TensorProduct.smul_tmul', coeffMap_tmul, PowerSeries.coeff_mul, Finset.sum_smul,
      smul_smul]
  | add x y hx hy => simp [smul_add, hx, hy, Finset.sum_add_distrib]

/-- The coefficient operators of an operator over power series. -/
def endCoeff (A : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))) (m : ℕ) :
    Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  coeffMap V n m ∘ₗ A.restrictScalars ℂ ∘ₗ TensorProduct.mk ℂ (PowerSeries ℂ) _ 1

/-- The coefficient operator applied to a vector. -/
theorem endCoeff_apply (A : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))
    (m : ℕ) (w : ⨂[ℂ] _ : Fin n, V) : endCoeff A m w = coeffMap V n m (A (1 ⊗ₜ w)) := rfl

/-- Coefficients of an image. -/
theorem coeffMap_apply (A : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)))
    (m : ℕ) (x : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V)) :
    coeffMap V n m (A x) = ∑ p ∈ antidiagonal m, endCoeff A p.1 (coeffMap V n p.2 x) := by
  induction x with
  | zero => simp
  | tmul f w =>
    rw [← mul_one f, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, coeffMap_smul,
      ← Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [TensorProduct.smul_tmul', coeffMap_tmul, endCoeff_apply]
  | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]

/-- Coefficient operators multiply by the Cauchy product. -/
theorem endCoeff_mul
    (A B : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))) (m : ℕ) :
    endCoeff (A * B) m = ∑ p ∈ antidiagonal m, endCoeff A p.1 * endCoeff B p.2 :=
  LinearMap.ext fun w => by
    rw [endCoeff_apply, Module.End.mul_apply, coeffMap_apply]
    simp [endCoeff_apply]

/-- An extended operator has itself as its constant coefficient. -/
theorem endCoeff_baseChange_zero (e : Module.End ℂ (⨂[ℂ] _ : Fin n, V)) :
    endCoeff (e.baseChange (PowerSeries ℂ)) 0 = e :=
  LinearMap.ext fun w => by simp [endCoeff_apply, coeffMap_tmul]

/-- An extended operator has no higher coefficients. -/
theorem endCoeff_baseChange_succ (e : Module.End ℂ (⨂[ℂ] _ : Fin n, V)) (m : ℕ) :
    endCoeff (e.baseChange (PowerSeries ℂ)) (m + 1) = 0 :=
  LinearMap.ext fun w => by simp [endCoeff_apply, coeffMap_tmul, PowerSeries.coeff_one]

/-- An operator over power series is determined by its coefficient operators. -/
theorem endCoeff_injective [FiniteDimensional ℂ V]
    {A B : Module.End (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin n, V))}
    (h : ∀ m, endCoeff A m = endCoeff B m) : A = B := by
  refine LinearMap.ext fun x => ((Module.finBasis ℂ (⨂[ℂ] _ : Fin n, V)).baseChange
    (PowerSeries ℂ)).ext_elem fun k => PowerSeries.ext fun m => ?_
  have hc : ∀ y, PowerSeries.coeff m (((Module.finBasis ℂ (⨂[ℂ] _ : Fin n, V)).baseChange
      (PowerSeries ℂ)).repr y k) =
        (Module.finBasis ℂ (⨂[ℂ] _ : Fin n, V)).repr (coeffMap V n m y) k := fun y => by
    induction y with
    | zero => simp
    | tmul p w => simp [coeffMap, mul_comm]
    | add y y' hy hy' => simp [hy, hy']
  simp [hc, coeffMap_apply, h]

end Canon.FiniteType.KZ
