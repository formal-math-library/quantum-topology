import Canon.Lemmas.ModularData.Integrality
import Canon.Lemmas.ModularData.SMatrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Algebraic integers whose conjugates are bounded, and conjugate characters

* `norm_eq_one_of_isIntegral_of_forall_aeval`: a nonzero algebraic integer all of whose
  conjugates have absolute value at most one has absolute value one (Kronecker).
* `eq_one_of_isIntegral_of_forall_aeval`: an algebraic integer all of whose conjugates are real
  numbers in the interval `(0, 1]` is `1`.
* `exists_mul_eq_sum_of_aeval_minpoly`: the conjugates of a polynomial expression in the values
  of a complex multiplicative function of a fusion rule are the values of the same expression
  in the conjugate multiplicative functions.
-/

namespace ModularData

open Finset Polynomial

/-- A product of complex numbers of absolute value at most one has absolute value at most
one. -/
private theorem norm_multiset_prod_le_one (s : Multiset ℂ) (h : ∀ r ∈ s, ‖r‖ ≤ 1) :
    ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun r hr => h r (Multiset.mem_cons_of_mem hr)
    calc ‖a‖ * ‖s.prod‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- **Kronecker.** A nonzero complex number that is integral over `ℤ` and all of whose
conjugates over `ℚ` have absolute value at most one has absolute value one. -/
theorem norm_eq_one_of_isIntegral_of_forall_aeval {α : ℂ} (hα : IsIntegral ℤ α) (h0 : α ≠ 0)
    (h : ∀ r : ℂ, aeval r (minpoly ℚ α) = 0 → ‖r‖ ≤ 1) : ‖α‖ = 1 := by
  have hαQ : IsIntegral ℚ α := hα.tower_top
  refine le_antisymm (h α (minpoly.aeval ℚ α)) ?_
  have hmin : minpoly ℚ α = (minpoly ℤ α).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα
  obtain ⟨q, hq⟩ : ∃ q : ℂ[X], q = (minpoly ℚ α).map (algebraMap ℚ ℂ) := ⟨_, rfl⟩
  have hmonic : q.Monic := by
    rw [hq]
    exact (minpoly.monic hαQ).map _
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hc0 : (minpoly ℤ α).coeff 0 ≠ 0 := by
    have h1 := minpoly.coeff_zero_ne_zero hαQ h0
    rw [hmin, coeff_map] at h1
    intro h2
    rw [h2, map_zero] at h1
    exact h1 rfl
  have hc : q.coeff 0 = (((minpoly ℤ α).coeff 0 : ℤ) : ℂ) := by
    rw [hq, hmin, coeff_map, coeff_map]
    simp
  have hnorm : 1 ≤ ‖q.coeff 0‖ := by
    rw [hc, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hc0
  have hroot : ∀ r : ℂ, r ∈ q.roots ↔ aeval r (minpoly ℚ α) = 0 := by
    intro r
    rw [mem_roots hmonic.ne_zero, IsRoot.def, hq, eval_map_algebraMap]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ((hroot α).2 (minpoly.aeval ℚ α))
  have hs1 : ‖s.prod‖ ≤ 1 := by
    refine norm_multiset_prod_le_one s fun r hr => h r ((hroot r).1 ?_)
    rw [hs]
    exact Multiset.mem_cons_of_mem hr
  have hprod : ‖q.coeff 0‖ = ‖α‖ * ‖s.prod‖ := by
    rw [hsplit.coeff_zero_eq_prod_roots_of_monic hmonic, hs, Multiset.prod_cons, norm_mul,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc 1 ≤ ‖q.coeff 0‖ := hnorm
    _ = ‖α‖ * ‖s.prod‖ := hprod
    _ ≤ ‖α‖ * 1 := mul_le_mul_of_nonneg_left hs1 (norm_nonneg _)
    _ = ‖α‖ := mul_one _

/-- A complex number that is integral over `ℤ` and all of whose conjugates over `ℚ` are real
numbers in the interval `(0, 1]` is `1`. -/
theorem eq_one_of_isIntegral_of_forall_aeval {α : ℂ} (hα : IsIntegral ℤ α)
    (h : ∀ r : ℂ, aeval r (minpoly ℚ α) = 0 → ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ r = t) : α = 1 := by
  obtain ⟨t, ht0, ht1, hαt⟩ := h α (minpoly.aeval ℚ α)
  have h0 : α ≠ 0 := by
    rw [hαt]
    exact_mod_cast ht0.ne'
  have hnorm := norm_eq_one_of_isIntegral_of_forall_aeval hα h0 fun r hr => by
    obtain ⟨s, hs0, hs1, rfl⟩ := h r hr
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    exact hs1
  rw [hαt, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at hnorm
  rw [hαt, hnorm, Complex.ofReal_one]

/-- **Conjugate characters.** Let `χ` be a nonzero complex multiplicative function for the
structure constants `N`, and `P` a polynomial with rational coefficients in variables indexed
by the labels.  Every conjugate over `ℚ` of the value of `P` at `χ` is the value of `P` at a
multiplicative function `χ'` that satisfies every polynomial relation with rational
coefficients that `χ` satisfies. -/
theorem exists_mul_eq_sum_of_aeval_minpoly {I : Type*} [Fintype I] {N : I → I → I → ℕ}
    {χ : I → ℂ} (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (hχ0 : χ ≠ 0)
    (P : MvPolynomial I ℚ) {r : ℂ} (hr : aeval r (minpoly ℚ (MvPolynomial.aeval χ P)) = 0) :
    ∃ χ' : I → ℂ, (∀ x y, χ' x * χ' y = ∑ z, (N x y z : ℂ) * χ' z) ∧
      (∀ Q : MvPolynomial I ℚ, MvPolynomial.aeval χ Q = 0 → MvPolynomial.aeval χ' Q = 0) ∧
      r = MvPolynomial.aeval χ' P := by
  obtain ⟨c, hc⟩ : ∃ c : I → IntermediateField.adjoin ℚ (Set.range χ), ∀ x, (c x : ℂ) = χ x :=
    ⟨fun x => ⟨χ x, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self x)⟩, fun _ => rfl⟩
  have hval : ∀ Q : MvPolynomial I ℚ,
      ((MvPolynomial.aeval c Q : IntermediateField.adjoin ℚ (Set.range χ)) : ℂ) =
        MvPolynomial.aeval χ Q := by
    intro Q
    have h1 := MvPolynomial.comp_aeval_apply (f := c)
      (IntermediateField.adjoin ℚ (Set.range χ)).val Q
    have h2 : (fun i => (IntermediateField.adjoin ℚ (Set.range χ)).val (c i)) = χ :=
      funext hc
    rw [h2] at h1
    exact h1
  have hint : ∀ s ∈ Set.range χ,
      IsIntegral ℚ s ∧ ((minpoly ℚ s).map (algebraMap ℚ ℂ)).Splits := by
    rintro s ⟨x, rfl⟩
    exact ⟨(isIntegral_of_mul_eq_sum hχ hχ0 x).tower_top, IsAlgClosed.splits _⟩
  have hmem : MvPolynomial.aeval χ P ∈ IntermediateField.adjoin ℚ (Set.range χ) := by
    rw [← hval]
    exact (MvPolynomial.aeval c P).2
  obtain ⟨τ, hτ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval hint hmem hr
  have hτ' : τ (MvPolynomial.aeval c P) = r := by
    rw [← hτ]
    exact congrArg τ (Subtype.ext (hval P))
  refine ⟨fun x => τ (c x), fun x y => ?_, fun Q hQ => ?_, ?_⟩
  · have hmul : c x * c y = ∑ z, (N x y z : IntermediateField.adjoin ℚ (Set.range χ)) * c z := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum, hc]
      simpa using hχ x y
    show τ (c x) * τ (c y) = ∑ z, (N x y z : ℂ) * τ (c z)
    rw [← map_mul, hmul, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, map_natCast]
  · have hzero : MvPolynomial.aeval c Q = 0 := by
      apply Subtype.ext
      rw [hval, hQ]
      rfl
    exact (MvPolynomial.comp_aeval_apply c τ Q).symm.trans ((congrArg τ hzero).trans (map_zero τ))
  · exact hτ'.symm.trans (MvPolynomial.comp_aeval_apply c τ P)

end ModularData
