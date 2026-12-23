import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# Sums of variables

The zeros of a sum of variables are an affine space.

## Main results

* `MvPolynomial.prime_sum_X`, `MvPolynomial.isRegularRing_quotient_sum_X`: sums of variables are
  prime, with regular quotient.
-/

namespace MvPolynomial

variable {k σ : Type*} {s : Finset σ}

/-- A sum of variables is a variable in other coordinates. -/
theorem exists_algEquiv_sum_X [CommRing k] {i : σ} (hi : i ∈ s) :
    ∃ (e : MvPolynomial σ k ≃ₐ[k] Polynomial (MvPolynomial {j // j ≠ i} k))
      (a : MvPolynomial {j // j ≠ i} k), e (∑ j ∈ s, X j) = Polynomial.X - .C a := by
  classical
  let e := (renameEquiv k (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft k {j // j ≠ i})
  have hX (j) (hj : j ≠ i) : e (X j) = .C (X ⟨j, hj⟩) := by
    simp [e, Equiv.optionSubtypeNe_symm_of_ne hj]
  obtain ⟨a, ha⟩ : ∃ a, e (∑ j ∈ s.erase i, X j) = .C a := by
    rw [map_sum]
    refine Finset.sum_induction _ (∃ a, · = Polynomial.C a) ?_ ⟨0, by simp⟩ fun j hj =>
      ⟨_, hX j (Finset.ne_of_mem_erase hj)⟩
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (map_add Polynomial.C a b).symm⟩
  refine ⟨e, -a, ?_⟩
  rw [← Finset.add_sum_erase s _ hi, map_add, ha, map_neg, sub_neg_eq_add]
  congr 1
  simp [e]

variable [Field k] (hs : s.Nonempty)

include hs

/-- **A sum of variables is prime.** -/
theorem prime_sum_X : Prime (∑ j ∈ s, X j : MvPolynomial σ k) := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨e, a, h⟩ := exists_algEquiv_sum_X (k := k) hi
  exact (MulEquiv.prime_iff e.toMulEquiv).1 (h ▸ Polynomial.prime_X_sub_C a)

/-- **The quotient by a sum of variables is regular.** -/
theorem isRegularRing_quotient_sum_X [Finite σ] :
    IsRegularRing (MvPolynomial σ k ⧸ Ideal.span {(∑ j ∈ s, X j : MvPolynomial σ k)}) := by
  obtain ⟨i, hi⟩ := hs
  obtain ⟨e, a, h⟩ := exists_algEquiv_sum_X (k := k) hi
  have hI : Ideal.span {Polynomial.X - Polynomial.C a} =
      Ideal.map e.toRingEquiv (Ideal.span {∑ j ∈ s, X j}) := by
    rw [Ideal.map_span, Set.image_singleton, ← h]
    rfl
  let e₁ := Ideal.quotientEquiv _ _ e.toRingEquiv hI
  let e₂ := (Polynomial.quotientSpanXSubCAlgEquiv a).toRingEquiv
  exact .of_ringEquiv (e₁.trans e₂).symm

end MvPolynomial
