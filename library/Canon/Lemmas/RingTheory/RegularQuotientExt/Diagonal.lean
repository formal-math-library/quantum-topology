import Canon.Lemmas.RingTheory.RegularQuotientExt.Iterate
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Bimodules over an algebra with central coordinates

Let `F` be an algebra over the polynomial ring `k[z]`. Then `F ⊗[k[z]] Fᵐᵒᵖ` is the quotient of
`F ⊗[k] Fᵐᵒᵖ` by the central elements `z i ⊗ 1 - 1 ⊗ z i`.

## Main definitions

* `CentralRegular.diagonal`: the family of these central elements.

## Main results

* `CentralRegular.isQuotientBy_diagonal`
-/

noncomputable section

universe u

open TensorProduct

namespace CentralRegular

variable (k : Type u) [Field k] (σ : Type*) (F : Type u) [Ring F] [Algebra k F]
  [Algebra (MvPolynomial σ k) F]

/-- The central elements `z i ⊗ 1 - 1 ⊗ z i`. -/
def diagonal (i : σ) : Subalgebra.center k (F ⊗[k] Fᵐᵒᵖ) :=
  ⟨algebraMap (MvPolynomial σ k) F (.X i) ⊗ₜ 1 - 1 ⊗ₜ algebraMap (MvPolynomial σ k) Fᵐᵒᵖ (.X i),
    Subalgebra.mem_center_iff.2 fun x => by
      induction x with
      | zero => simp
      | add x y hx hy => rw [add_mul, mul_add, hx, hy]
      | tmul a b =>
        simp only [mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          Algebra.commutes]⟩

theorem coe_diagonal (i : σ) : (diagonal k σ F i : F ⊗[k] Fᵐᵒᵖ) =
    algebraMap (MvPolynomial σ k) F (.X i) ⊗ₜ 1 -
      1 ⊗ₜ algebraMap (MvPolynomial σ k) Fᵐᵒᵖ (.X i) :=
  rfl

variable [IsScalarTower k (MvPolynomial σ k) F] [Fintype σ]

/-- The two actions of a polynomial differ by a member of the ideal. -/
theorem tmul_sub_tmul_mem_centralSpan (p : MvPolynomial σ k) :
    algebraMap (MvPolynomial σ k) F p ⊗ₜ[k] (1 : Fᵐᵒᵖ) -
      (1 : F) ⊗ₜ algebraMap (MvPolynomial σ k) Fᵐᵒᵖ p ∈
        centralSpan (diagonal k σ F) Finset.univ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_tmul, sub_self]
    exact zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add, add_tmul, tmul_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p i hp =>
    have h : algebraMap (MvPolynomial σ k) F (p * .X i) ⊗ₜ[k] (1 : Fᵐᵒᵖ) -
        (1 : F) ⊗ₜ algebraMap (MvPolynomial σ k) Fᵐᵒᵖ (p * .X i) =
        algebraMap (MvPolynomial σ k) F p ⊗ₜ 1 * (diagonal k σ F i : F ⊗[k] Fᵐᵒᵖ) +
        (algebraMap (MvPolynomial σ k) F p ⊗ₜ[k] (1 : Fᵐᵒᵖ) -
          (1 : F) ⊗ₜ algebraMap (MvPolynomial σ k) Fᵐᵒᵖ p) *
            (1 ⊗ₜ algebraMap (MvPolynomial σ k) Fᵐᵒᵖ (.X i)) := by
      simp only [coe_diagonal, mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, map_mul]
      abel
    rw [h]
    exact add_mem (Ideal.mul_mem_left _ _
      (Ideal.subset_span ⟨i, Finset.mem_coe.2 (Finset.mem_univ i), rfl⟩))
      (Ideal.mul_mem_right _ _ hp)

/-- **The tensor product over the polynomial ring is the quotient by the family.** -/
theorem isQuotientBy_diagonal : IsQuotientBy (diagonal k σ F)
    (Algebra.TensorProduct.mapOfCompatibleSMul (MvPolynomial σ k) k k F Fᵐᵒᵖ) Finset.univ where
  surjective := Algebra.TensorProduct.mapOfCompatibleSMul_surjective _ _ _ _ _
  ker_iff a := by
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · replace ha : a ∈ (TensorProduct.mapOfCompatibleSMul (MvPolynomial σ k) k (MvPolynomial σ k)
        F Fᵐᵒᵖ).ker := ha
      rw [TensorProduct.AlgebraTensorModule.ker_mapOfCompatibleSMul] at ha
      induction ha using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, m, n, rfl⟩ := hx
        have h : (p • m) ⊗ₜ[k] n - m ⊗ₜ[k] (p • n) =
            (algebraMap (MvPolynomial σ k) F p ⊗ₜ[k] (1 : Fᵐᵒᵖ) -
              (1 : F) ⊗ₜ algebraMap (MvPolynomial σ k) Fᵐᵒᵖ p) * (m ⊗ₜ n) := by
          simp only [sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.smul_def]
        rw [h]
        exact Ideal.mul_mem_right _ _ (tmul_sub_tmul_mem_centralSpan k σ F p)
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul p x _ hx =>
        have h : p • x = algebraMap (MvPolynomial σ k) (F ⊗[k] Fᵐᵒᵖ) p * x := Algebra.smul_def p x
        rw [h]
        exact Ideal.mul_mem_left _ _ hx
    · rw [← RingHom.mem_ker]
      refine (Ideal.span_le.2 ?_ : centralSpan (diagonal k σ F) Finset.univ ≤ _) ha
      rintro _ ⟨i, -, rfl⟩
      show Algebra.TensorProduct.mapOfCompatibleSMul (MvPolynomial σ k) k k F Fᵐᵒᵖ
        (diagonal k σ F i) = 0
      rw [coe_diagonal, map_sub, Algebra.TensorProduct.mapOfCompatibleSMul_tmul,
        Algebra.TensorProduct.mapOfCompatibleSMul_tmul, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_tmul, sub_self]

end CentralRegular

end
