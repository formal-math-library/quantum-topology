import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Series of endomorphisms as endomorphisms over formal power series

For a finite free module `M` over `k` a series of endomorphisms of `M` acts on `k⟦X⟧ ⊗ M`. Its
value is linear in the series over `k⟦X⟧`, so it commutes with linear operations on endomorphisms.

## Main definitions

* `Canon.tensorCoeff`: the coefficients of an element of `k⟦X⟧ ⊗ M`.
* `Canon.seriesEnd`: the action of series of endomorphisms.

## Main results

* `Canon.tensorCoeff_seriesEnd`: the coefficients of a value, by the Cauchy product.
* `Canon.seriesEnd_eq_sum`: a value as a finite combination of extended endomorphisms.
-/

open scoped TensorProduct
open Finset (antidiagonal)

noncomputable section

namespace Canon

variable {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]

variable (k M) in
/-- The coefficient of `X^m` in an element of `k⟦X⟧ ⊗ M`. -/
def tensorCoeff (m : ℕ) : PowerSeries k ⊗[k] M →ₗ[k] M :=
  (TensorProduct.lid k M).toLinearMap ∘ₗ (PowerSeries.coeff (R := k) m).rTensor M

/-- The coefficient of a pure tensor. -/
@[simp]
theorem tensorCoeff_tmul (m : ℕ) (f : PowerSeries k) (x : M) :
    tensorCoeff k M m (f ⊗ₜ x) = PowerSeries.coeff m f • x := by
  simp [tensorCoeff]

/-- The coefficients of a multiple by a series. -/
theorem tensorCoeff_smul (m : ℕ) (f : PowerSeries k) (x : PowerSeries k ⊗[k] M) :
    tensorCoeff k M m (f • x) =
      ∑ p ∈ antidiagonal m, PowerSeries.coeff p.1 f • tensorCoeff k M p.2 x := by
  induction x with
  | zero => simp
  | tmul h w =>
    simp [TensorProduct.smul_tmul', PowerSeries.coeff_mul, Finset.sum_smul, smul_smul]
  | add x y hx hy => simp [smul_add, hx, hy, Finset.sum_add_distrib]

variable [Module.Free k M] [Module.Finite k M]

omit [Module.Finite k M] in
/-- Elements of `k⟦X⟧ ⊗ M` with equal coefficients are equal. -/
theorem tensorCoeff_ext {x y : PowerSeries k ⊗[k] M}
    (h : ∀ m, tensorCoeff k M m x = tensorCoeff k M m y) : x = y := by
  refine ((Module.Free.chooseBasis k M).baseChange (PowerSeries k)).ext_elem fun i =>
    PowerSeries.ext fun m => ?_
  have hc : ∀ z, PowerSeries.coeff m
      (((Module.Free.chooseBasis k M).baseChange (PowerSeries k)).repr z i) =
      (Module.Free.chooseBasis k M).repr (tensorCoeff k M m z) i := fun z => by
    induction z with
    | zero => simp
    | tmul f w => simp [mul_comm]
    | add z z' hz hz' => simp [hz, hz']
  rw [hc, hc, h]

variable (k M) in
/-- The element of `k⟦X⟧ ⊗ M` with given coefficients, linearly in these. -/
def ofTensorCoeff : (ℕ → M) →ₗ[k] PowerSeries k ⊗[k] M where
  toFun w := ∑ i, PowerSeries.mk (fun m => (Module.Free.chooseBasis k M).repr (w m) i) ⊗ₜ
    Module.Free.chooseBasis k M i
  map_add' w w' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.add_tmul]
    congr 1
    ext m
    simp
  map_smul' r w := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul']
    congr 1
    ext m
    simp

/-- The coefficients of `ofTensorCoeff` are the given ones. -/
@[simp]
theorem tensorCoeff_ofTensorCoeff (w : ℕ → M) (m : ℕ) :
    tensorCoeff k M m (ofTensorCoeff k M w) = w m := by
  simp [ofTensorCoeff, (Module.Free.chooseBasis k M).sum_repr]

/-- The action of a series of endomorphisms, as a linear map over `k⟦X⟧`. -/
def seriesEndFun (u : PowerSeries (Module.End k M)) :
    Module.End (PowerSeries k) (PowerSeries k ⊗[k] M) :=
  LinearMap.liftBaseChange (PowerSeries k)
    { toFun := fun x => ofTensorCoeff k M fun m => PowerSeries.coeff m u x
      map_add' := fun x y => by rw [← map_add]; congr 1; funext m; simp
      map_smul' := fun r x => by rw [RingHom.id_apply, ← map_smul]; congr 1; funext m; simp }

/-- The coefficients of the action of a series. -/
theorem tensorCoeff_seriesEndFun (u : PowerSeries (Module.End k M))
    (x : PowerSeries k ⊗[k] M) (m : ℕ) :
    tensorCoeff k M m (seriesEndFun u x) =
      ∑ p ∈ antidiagonal m, PowerSeries.coeff p.1 u (tensorCoeff k M p.2 x) := by
  induction x with
  | zero => simp
  | tmul f w =>
    simp only [seriesEndFun, LinearMap.liftBaseChange_tmul, tensorCoeff_smul, LinearMap.coe_mk,
      AddHom.coe_mk, tensorCoeff_ofTensorCoeff, tensorCoeff_tmul, map_smul]
    exact (Finset.Nat.sum_antidiagonal_swap (n := m)
      (f := fun p => PowerSeries.coeff p.2 f • PowerSeries.coeff p.1 u w))
  | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]

variable (k M) in
/-- The action of series of endomorphisms of `M` on `k⟦X⟧ ⊗ M`. -/
def seriesEnd :
    PowerSeries (Module.End k M) →ₐ[k] Module.End (PowerSeries k) (PowerSeries k ⊗[k] M) :=
  AlgHom.ofLinearMap
    { toFun := seriesEndFun
      map_add' := fun u v => LinearMap.ext fun x => tensorCoeff_ext fun m => by
        simp [tensorCoeff_seriesEndFun, Finset.sum_add_distrib]
      map_smul' := fun r u => LinearMap.ext fun x => tensorCoeff_ext fun m => by
        simp [tensorCoeff_seriesEndFun, Finset.smul_sum] }
    (LinearMap.ext fun x => tensorCoeff_ext fun m => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, tensorCoeff_seriesEndFun, Module.End.one_apply]
      rw [Finset.sum_eq_single (0, m)]
      · simp
      · rintro ⟨a, b⟩ hp hne
        have : a ≠ 0 := fun e => hne (Prod.ext e (by simpa [e] using hp))
        simp [PowerSeries.coeff_one, this]
      · simp)
    (fun u v => LinearMap.ext fun x => tensorCoeff_ext fun m => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, tensorCoeff_seriesEndFun, Module.End.mul_apply,
        PowerSeries.coeff_mul, LinearMap.sum_apply, map_sum, Finset.sum_sigma']
      apply Finset.sum_nbij' (fun ⟨⟨_, j⟩, ⟨l, r⟩⟩ ↦ ⟨(l, r + j), (r, j)⟩)
        (fun ⟨⟨i, _⟩, ⟨l, r⟩⟩ ↦ ⟨(i + l, r), (i, l)⟩) <;>
        aesop (add simp [add_assoc]))

/-- The coefficients of the action of a series. -/
theorem tensorCoeff_seriesEnd (u : PowerSeries (Module.End k M))
    (x : PowerSeries k ⊗[k] M) (m : ℕ) :
    tensorCoeff k M m (seriesEnd k M u x) =
      ∑ p ∈ antidiagonal m, PowerSeries.coeff p.1 u (tensorCoeff k M p.2 x) :=
  tensorCoeff_seriesEndFun u x m

/-- A constant series acts as the extended endomorphism. -/
theorem seriesEnd_C (f : Module.End k M) :
    seriesEnd k M (PowerSeries.C f) = f.baseChange (PowerSeries k) :=
  LinearMap.ext fun x => tensorCoeff_ext fun m => by
    induction x with
    | zero => simp
    | tmul h w =>
      rw [tensorCoeff_seriesEnd, Finset.sum_eq_single (0, m)]
      · simp
      · rintro ⟨a, b⟩ hp hne
        have : a ≠ 0 := fun e => hne (Prod.ext e (by simpa [e] using hp))
        simp [PowerSeries.coeff_C, this]
      · simp
    | add x y hx hy => simp [hx, hy]

/-- In a basis `e` of the endomorphisms the action of `u` is the combination of the extended `e i`
by the series of the coordinates of the coefficients of `u`. -/
theorem seriesEnd_eq_sum {ι : Type*} [Fintype ι] (e : Module.Basis ι k (Module.End k M))
    (u : PowerSeries (Module.End k M)) :
    seriesEnd k M u = ∑ i, (PowerSeries.mk fun m => e.repr (PowerSeries.coeff m u) i) •
      (e i).baseChange (PowerSeries k) :=
  LinearMap.ext fun x => tensorCoeff_ext fun m => by
    have hb : ∀ (f : Module.End k M) (z : PowerSeries k ⊗[k] M) (n : ℕ),
        tensorCoeff k M n (f.baseChange (PowerSeries k) z) = f (tensorCoeff k M n z) :=
      fun f z n => by
        induction z with
        | zero => simp
        | tmul h w => simp
        | add x y hx hy => simp [hx, hy]
    simp only [tensorCoeff_seriesEnd, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      tensorCoeff_smul, PowerSeries.coeff_mk, hb]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h := LinearMap.congr_fun (e.sum_repr (PowerSeries.coeff p.1 u)) (tensorCoeff k M p.2 x)
    rw [LinearMap.sum_apply] at h
    exact h.symm

end Canon

end
