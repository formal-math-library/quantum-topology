import Canon.Other.Proofs.Category.Frobenius.Symmetric
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Unramified.Field

/-!
# Division algebras over a perfect field are separable

A finite-dimensional division algebra over a perfect field is separable: its centre is a separable
extension of the field, and over its centre the algebra with its opposite is the algebra of linear
endomorphisms.

See more: Kong, Zheng, Semisimple and separable algebras in multi-fusion categories,
arXiv:1706.06904, Corollary 5.4 (Definition 4.1).
-/

open scoped TensorProduct
open MulOpposite

namespace Canon

universe w v

section Central

variable (D : Type v) [DivisionRing D]

/-- Over its centre, the two-sided multiplications by linearly independent elements are linearly
independent over the division ring. -/
theorem eq_zero_of_sum_mul_mul_eq_zero {ι : Type*} {b : ι → D}
    (hb : LinearIndependent (Subring.center D) b) (s : Finset ι) (x : ι → D)
    (h : ∀ a : D, ∑ i ∈ s, x i * a * b i = 0) : ∀ i ∈ s, x i = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert j t hj ih =>
    by_cases hxj : x j = 0
    · have ht : ∀ i ∈ t, x i = 0 :=
        ih x fun a => by simpa [Finset.sum_insert hj, hxj] using h a
      simpa [hxj] using ht
    exfalso
    let y : ι → D := fun i => (x j)⁻¹ * x i
    have hy : ∀ a : D, ∑ i ∈ insert j t, y i * a * b i = 0 := fun a => by
      have := congrArg ((x j)⁻¹ * ·) (h a)
      simpa [y, Finset.mul_sum, mul_assoc] using this
    have hyj : y j = 1 := inv_mul_cancel₀ hxj
    have hcen : ∀ i ∈ insert j t, y i ∈ (Subring.center D) := fun i hi => by
      rw [Subring.mem_center_iff]
      intro c
      rcases Finset.mem_insert.mp hi with rfl | hit
      · simp [hyj]
      refine sub_eq_zero.mp (ih (fun i => c * y i - y i * c) (fun a => ?_) i hit)
      have e₁ := congrArg (c * ·) (hy a)
      have e₂ := hy (c * a)
      have : ∑ i ∈ insert j t, (c * y i - y i * c) * a * b i = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib]
        simp only [Finset.mul_sum, mul_zero, ← mul_assoc] at e₁ e₂
        rw [e₁, e₂, sub_zero]
      simpa [Finset.sum_insert hj, hyj] using this
    have h0 := linearIndependent_iff'.mp hb (insert j t)
      (fun i => if hi : i ∈ insert j t then ⟨y i, hcen i hi⟩ else 0) (by
        rw [← hy 1]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [hi, Subring.smul_def])
      j (Finset.mem_insert_self j t)
    simp only [Finset.mem_insert_self, dite_true] at h0
    exact one_ne_zero (hyj.symm.trans (congrArg Subtype.val h0))

/-- A division ring that is finite over its centre is an Azumaya algebra over it. -/
theorem bijective_mulLeftRight [Module.Finite (Subring.center D) D] :
    Function.Bijective (AlgHom.mulLeftRight (Subring.center D) D) := by
  let b := Module.finBasis (Subring.center D) D
  have hinj : Function.Injective (AlgHom.mulLeftRight (Subring.center D) D) := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨x, rfl⟩ : ∃ x : Fin (Module.finrank (Subring.center D) D) → D,
        ∑ i, x i ⊗ₜ[(Subring.center D)] op (b i) = t := by
      clear ht
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul p q =>
        refine ⟨fun i => b.repr q.unop i • p, ?_⟩
        simp only [TensorProduct.smul_tmul, ← MulOpposite.op_smul]
        rw [← TensorProduct.tmul_sum, ← Finset.op_sum, b.sum_repr, op_unop]
      | add p q hp hq =>
        obtain ⟨x, rfl⟩ := hp
        obtain ⟨y, rfl⟩ := hq
        exact ⟨x + y, by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]⟩
    have h0 := eq_zero_of_sum_mul_mul_eq_zero D b.linearIndependent Finset.univ x fun a => by
      simpa [LinearMap.sum_apply] using LinearMap.congr_fun ht a
    simp [fun i => h0 i (Finset.mem_univ i)]
  refine ⟨hinj, ?_⟩
  have hop : Module.finrank (Subring.center D) Dᵐᵒᵖ = Module.finrank (Subring.center D) D :=
    (MulOpposite.opLinearEquiv (Subring.center D)).finrank_eq.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (AlgHom.mulLeftRight (Subring.center D) D).toLinearMap)
    (by rw [Module.finrank_tensorProduct, Module.finrank_linearMap, hop])).mp hinj

/-- A division ring that is finite over its centre is separable over it. -/
theorem isSeparableAlgebra_center [Module.Finite (Subring.center D) D] :
    IsSeparableAlgebra (Subring.center D) D := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (Subring.center D)
    (one_ne_zero (α := D))
  let u := TensorProduct.congr (LinearEquiv.refl (Subring.center D) D)
    (MulOpposite.opLinearEquiv (Subring.center D) (M := D))
  let ν : D ⊗[(Subring.center D)] D →ₗ[(Subring.center D)] Module.End (Subring.center D) D :=
    (AlgHom.mulLeftRight (Subring.center D) D).toLinearMap ∘ₗ u.toLinearMap
  have hν : Function.Bijective ν := (bijective_mulLeftRight D).comp u.bijective
  have hleft : ∀ a s x, ν ((a ⊗ₜ[(Subring.center D)] 1) * s) x = a * ν s x := fun a s x => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [ν, u, mul_assoc]
    | add p q hp hq => simp [mul_add, hp, hq]
  have hright : ∀ a s x, ν (s * (1 ⊗ₜ[(Subring.center D)] a)) x = ν s x * a := fun a s x => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [ν, u, mul_assoc]
    | add p q hp hq => simp [add_mul, hp, hq]
  have hone : ∀ s, ν s 1 = LinearMap.mul' (Subring.center D) D s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [ν, u]
    | add p q hp hq => simp [hp, hq]
  obtain ⟨t, ht⟩ := hν.2 (φ.smulRight 1)
  refine ⟨t, fun a => hν.1 (LinearMap.ext fun x => ?_), ?_⟩
  · rw [hleft, hright, ht]
    simp [Subring.smul_def, Subring.mem_center_iff.mp (φ x).2 a]
  · rw [← hone, ht]
    simp [hφ]

end Central

section Perfect

variable (k : Type w) [Field k] (D : Type v) [DivisionRing D] [Algebra k D]

/-- A finite-dimensional division algebra over a perfect field is separable. -/
theorem isSeparableAlgebra_of_divisionRing [PerfectField k] [Module.Finite k D] :
    IsSeparableAlgebra k D := by
  let Z := Subring.center D
  let : Algebra k Z := ((algebraMap k D).codRestrict Z fun r =>
    Subring.mem_center_iff.mpr fun g => (Algebra.commutes r g).symm).toAlgebra
  have : IsScalarTower k Z D := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite k Z := FiniteDimensional.of_injective
    (IsScalarTower.toAlgHom k Z D).toLinearMap Subtype.val_injective
  have : Module.Finite Z D := Module.Finite.of_restrictScalars_finite k Z D
  have : Algebra.IsSeparable k Z := inferInstance
  have := Algebra.FormallyUnramified.of_isSeparable k Z
  obtain ⟨t, htc, htm⟩ := isSeparableAlgebra_center D
  let ι : Z ⊗[k] Z →ₐ[k] D ⊗[k] D :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k Z D) (IsScalarTower.toAlgHom k Z D)
  let e := ι (Algebra.FormallyUnramified.elem k Z)
  have he : ∀ z : Z, ((z : D) ⊗ₜ[k] (1 : D)) * e = ((1 : D) ⊗ₜ[k] (z : D)) * e := fun z => by
    have := congrArg ι (Algebra.FormallyUnramified.one_tmul_mul_elem (R := k) z)
    simpa [ι, e, show ∀ z : Z, algebraMap Z D z = z from fun _ => rfl] using this.symm
  let B : D →+ D →+ D ⊗[k] D :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (x ⊗ₜ[k] 1) * e * (1 ⊗ₜ[k] y))
      fun y y' => by simp [TensorProduct.tmul_add, mul_add])
      fun x x' => by ext y; simp [TensorProduct.add_tmul, add_mul]
  let Ψ : D ⊗[Z] D →+ D ⊗[k] D := TensorProduct.liftAddHom B fun z x y => by
    change ((z • x) ⊗ₜ[k] (1 : D)) * e * _ = _ * e * ((1 : D) ⊗ₜ[k] (z • y))
    have h : ((1 : D) ⊗ₜ[k] (z : D)) * e = e * ((1 : D) ⊗ₜ[k] (z : D)) := by
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [Subring.mem_center_iff.mp z.2 q]
      | add p q hp hq => simp [mul_add, add_mul, hp, hq]
    have hxz : (z • x) ⊗ₜ[k] (1 : D) = (x ⊗ₜ[k] 1) * ((z : D) ⊗ₜ[k] 1) := by
      simp [Subring.smul_def, Subring.mem_center_iff.mp z.2 x]
    rw [hxz, mul_assoc (x ⊗ₜ[k] (1 : D)), he, h]
    simp [mul_assoc, Subring.smul_def]
  have hΨ : ∀ p q, Ψ (p ⊗ₜ[Z] q) = (p ⊗ₜ[k] 1) * e * (1 ⊗ₜ[k] q) := fun _ _ => rfl
  have hleft : ∀ a s, Ψ ((a ⊗ₜ[Z] 1) * s) = (a ⊗ₜ[k] 1) * Ψ s := fun a s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [hΨ, ← mul_assoc]
    | add p q hp hq => simp [mul_add, hp, hq]
  have hright : ∀ a s, Ψ (s * (1 ⊗ₜ[Z] a)) = Ψ s * (1 ⊗ₜ[k] a) := fun a s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [hΨ, mul_assoc]
    | add p q hp hq => simp [add_mul, hp, hq]
  refine ⟨Ψ t, fun a => by rw [← hleft, htc a, hright], ?_⟩
  have hmul : ∀ (x y : D) (s : D ⊗[k] D),
      LinearMap.mul' k D ((x ⊗ₜ[k] 1) * s * (1 ⊗ₜ[k] y)) = x * LinearMap.mul' k D s * y :=
    fun x y s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [mul_assoc]
    | add p q hp hq => simp [mul_add, add_mul, hp, hq]
  have he1 : LinearMap.mul' k D e = 1 := by
    have h : ∀ s : Z ⊗[k] Z,
        LinearMap.mul' k D (ι s) = ((Algebra.TensorProduct.lmul' k s : Z) : D) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp [ι, show ∀ z : Z, algebraMap Z D z = z from fun _ => rfl]
      | add p q hp hq => simp [hp, hq]
    rw [h, Algebra.FormallyUnramified.lmul_elem]
    rfl
  suffices ∀ s, LinearMap.mul' k D (Ψ s) = LinearMap.mul' Z D s by rw [this, htm]
  intro s
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => rw [hΨ, hmul, he1]; simp
  | add p q hp hq => simp [hp, hq]

end Perfect

end Canon
