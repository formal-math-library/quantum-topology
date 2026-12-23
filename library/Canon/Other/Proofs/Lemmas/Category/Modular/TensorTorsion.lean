import Mathlib.Algebra.CharZero.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Data.ZMod.Basic
import Canon.Other.Proofs.Category.Modular.OrderDvd

/-!
# Vanishing tensors with algebraic integers

If `a ⊗ x = 0` for a non-zero algebraic integer `a` then `x` has finite order and this order
divides `a`.
-/

open TensorProduct

namespace Canon

variable {k : Type*} [Field k] [CharZero k]

/-- If `a ⊗ ζ` vanishes, `ζ` is a root of unity of order dividing `a`. -/
theorem hasOrderDvd_of_tmul_eq_zero {a : integralClosure ℤ k} (ha : a ≠ 0) {ζ : kˣ}
    (h : a ⊗ₜ[ℤ] Additive.ofMul ζ = 0) : HasOrderDvd (ζ : k) (a : k) := by
  have : Module.Flat ℤ (integralClosure ℤ k) := inferInstance
  let x := Additive.ofMul ζ
  let φ : ℤ →ₗ[ℤ] Additive kˣ := LinearMap.toSpanSingleton ℤ _ x
  have hfin : IsOfFinAddOrder x := by
    by_contra hx
    have hφ : Function.Injective φ := fun i j hij =>
      injective_zsmul_iff_not_isOfFinAddOrder.2 hx hij
    have h0 : a ⊗ₜ[ℤ] (1 : ℤ) = 0 := by
      apply Module.Flat.lTensor_preserves_injective_linearMap (M := integralClosure ℤ k) φ hφ
      simpa [φ, x] using h
    exact ha (by simpa using congrArg (TensorProduct.rid ℤ (integralClosure ℤ k)) h0)
  set n := addOrderOf x with hn
  have hord : orderOf (ζ : k) = n := by
    rw [orderOf_units, hn]
    exact (addOrderOf_ofMul_eq_orderOf ζ).symm
  have npos : 0 < n := hfin.addOrderOf_pos
  have hexact : Function.Exact (n • LinearMap.id : ℤ →ₗ[ℤ] ℤ) (φ.rangeRestrict) := by
    intro i
    have hi : φ.rangeRestrict i = 0 ↔ (n : ℤ) ∣ i := by
      rw [← Subtype.coe_inj, hn, addOrderOf_dvd_iff_zsmul_eq_zero]
      rfl
    rw [hi]
    simp [dvd_def, eq_comm]
  have h0 : (φ.rangeRestrict.lTensor (integralClosure ℤ k)) (a ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := integralClosure ℤ k)
      (LinearMap.range φ).subtype Subtype.val_injective
    simpa [φ, x] using h
  obtain ⟨y, hy⟩ := (lTensor_exact (integralClosure ℤ k) hexact
    φ.surjective_rangeRestrict _).1 h0
  obtain ⟨b, rfl⟩ : ∃ b, y = b ⊗ₜ[ℤ] (1 : ℤ) :=
    ⟨TensorProduct.rid ℤ _ y, ((TensorProduct.rid ℤ _).symm_apply_apply y).symm.trans
      (TensorProduct.rid_symm_apply _)⟩
  have hab : (n : integralClosure ℤ k) * b = a := by
    simpa [LinearMap.lTensor_smul] using congrArg (TensorProduct.rid ℤ (integralClosure ℤ k)) hy
  refine ⟨?_, ?_⟩
  · rw [← orderOf_pos_iff, hord]
    exact npos
  · rw [hord, ← hab]
    have hb : ((n : integralClosure ℤ k) * b : k) / (n : k) = b := by
      rw [mul_div_assoc]
      push_cast
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 npos.ne' : (n : k) ≠ 0)]
    rw [MulMemClass.coe_mul, hb]
    exact b.2

end Canon
