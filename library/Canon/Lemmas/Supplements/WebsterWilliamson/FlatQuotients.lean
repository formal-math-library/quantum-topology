import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Flat modules over the quotients of a valuation ring

## Main result

* `Supplements.flat_quotient_iff`
-/

open scoped TensorProduct

namespace Supplements

/-- A module over the quotient of a valuation ring `R` by `c` is flat, if and only if for every
factorisation `a * b = c` the elements that `a` kills are the multiples of `b`. -/
theorem flat_quotient_iff {R M : Type*} [CommRing R] [IsDomain R] [ValuationRing R] {c : R}
    (hc : c ≠ 0) [AddCommGroup M] [Module R M] [Module (R ⧸ Ideal.span {c}) M]
    [IsScalarTower R (R ⧸ Ideal.span {c}) M] : Module.Flat (R ⧸ Ideal.span {c}) M ↔
      ∀ a b : R, a * b = c → ∀ x : M, a • x = 0 → ∃ y, b • y = x := by
  let π := Ideal.Quotient.mk (Ideal.span {c})
  have hπ (r : R) (x : M) : π r • x = r • x := algebraMap_smul (R ⧸ Ideal.span {c}) r x
  have hπc : π c = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c)
  refine ⟨fun _ a b hab x hx ↦ ?_, fun h ↦ Module.Flat.iff_rTensor_injective.2 fun I hI ↦ ?_⟩
  · obtain ⟨κ, z, y, hy, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
      (f := fun _ : Unit ↦ π a) (x := fun _ ↦ x) (by simpa [hπ] using hx)
    choose r hr using fun j ↦ Ideal.Quotient.mk_surjective (z () j)
    have h (j : Fin κ) : ∃ s, r j = b * s := by
      have h₁ : π (a * r j) = 0 := by simpa [π, hr] using hz j
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h₁)
      refine ⟨s, mul_left_cancel₀ (left_ne_zero_of_mul (hab ▸ hc)) ?_⟩
      rw [hs, ← hab, mul_assoc]
    choose s hs using h
    refine ⟨∑ j, s j • y j, ?_⟩
    rw [Finset.smul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (hy ()).symm
    rw [← hr, smul_smul, ← hs]
    exact (hπ _ _).symm
  · have : IsBezout (R ⧸ Ideal.span {c}) := Ideal.Quotient.mk_surjective.isBezout π
    obtain ⟨d, rfl⟩ := IsBezout.isPrincipal_of_FG I hI
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    let e : Submodule.span (R ⧸ Ideal.span {c}) {π a} := ⟨π a, Submodule.mem_span_singleton_self _⟩
    refine (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x : M, e ⊗ₜ x = t := by
      clear ht
      induction t with
      | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
      | tmul i x =>
        obtain ⟨i, hi⟩ := i
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hi
        exact ⟨r • x, (TensorProduct.smul_tmul r e x).symm⟩
      | add t t' h₁ h₂ =>
        obtain ⟨x, rfl⟩ := h₁
        obtain ⟨x', rfl⟩ := h₂
        exact ⟨x + x', TensorProduct.tmul_add _ _ _⟩
    have hx : a • x = 0 := by
      rw [← hπ]
      exact (TensorProduct.lid_tmul x (π a)).symm.trans
        ((congrArg (TensorProduct.lid (R ⧸ Ideal.span {c}) M) ht).trans (map_zero _))
    obtain ⟨b, hb⟩ | ⟨r, hr⟩ := ValuationRing.dvd_total a c
    · obtain ⟨y, rfl⟩ := h a b hb.symm x hx
      have : π b • e = 0 := Subtype.ext (by
        change π b * π a = 0
        rw [← map_mul, mul_comm, ← hb, hπc])
      rw [← hπ, ← TensorProduct.smul_tmul, this, TensorProduct.zero_tmul]
    · have : e = 0 := Subtype.ext (by
        change π a = 0
        rw [hr, map_mul, hπc, zero_mul])
      rw [this, TensorProduct.zero_tmul]

end Supplements
