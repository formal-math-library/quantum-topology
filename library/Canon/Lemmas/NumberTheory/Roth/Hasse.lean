/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NumberTheory.Roth.Defs

/-!
# Hasse derivatives and translations of polynomials in several variables

The calculus of the Hasse derivatives `MvPolynomial.hasseDeriv I` and of the translations
`MvPolynomial.translate ξ` used in the proof of Roth's lemma.

## Main results

* `MvPolynomial.hasseDeriv_monomial`, `MvPolynomial.coeff_hasseDeriv`: the Hasse derivative on
  monomials and on coefficients.
* `MvPolynomial.map_hasseDeriv`, `MvPolynomial.degreeOf_hasseDeriv_le`: it commutes with changes
  of coefficients and does not raise the partial degrees.
* `MvPolynomial.pderiv_hasseDeriv`: `∂ₕ D^I = (I h + 1) D^(I + eₕ)`.
* `MvPolynomial.translate_hasseDeriv`, `MvPolynomial.eval_hasseDeriv`: over a field of
  characteristic zero Hasse derivatives commute with translations, and the value of `D^I P` at
  `ξ` is the coefficient of `X ^ I` in `P(X + ξ)` (Taylor's formula).
-/

open Finsupp

namespace MvPolynomial

variable {σ : Type*} {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The Hasse derivative of a monomial. -/
theorem hasseDeriv_monomial (I J : σ →₀ ℕ) (c : R) :
    hasseDeriv I (monomial J c) =
      monomial (J - I) (c * ((I.prod fun h i => (J h).choose i : ℕ) : R)) := by
  have h : monomial J c = c • basisMonomials σ R J := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, hasseDeriv, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

/-- The coefficients of a Hasse derivative. -/
theorem coeff_hasseDeriv (I L : σ →₀ ℕ) (P : MvPolynomial σ R) :
    coeff L (hasseDeriv I P) =
      ((I.prod fun h i => (L h + i).choose i : ℕ) : R) * coeff (L + I) P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial J c =>
    rw [hasseDeriv_monomial, coeff_monomial, coeff_monomial]
    by_cases hJ : J = L + I
    · subst hJ
      rw [if_pos (add_tsub_cancel_right L I), if_pos rfl, mul_comm]
      congr 2
    · rw [if_neg hJ, mul_zero]
      by_cases hL : J - I = L
      · rw [if_pos hL]
        have hle : ¬ I ≤ J := fun hle => hJ (by rw [← hL, tsub_add_cancel_of_le hle])
        obtain ⟨h, hh⟩ : ∃ h, J h < I h := by
          by_contra hno
          exact hle fun h => not_lt.1 fun hlt => hno ⟨h, hlt⟩
        have h0 : (I.prod fun h i => (J h).choose i) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (Nat.ne_zero_of_lt hh))
            (Nat.choose_eq_zero_of_lt hh)
        rw [h0, Nat.cast_zero, mul_zero]
      · rw [if_neg hL]
  | add P Q hP hQ => rw [map_add, coeff_add, coeff_add, hP, hQ, mul_add]

/-- The Hasse derivative of multi-index `0` is the identity. -/
@[simp]
theorem hasseDeriv_zero (P : MvPolynomial σ R) : hasseDeriv 0 P = P := by
  induction P using MvPolynomial.induction_on' with
  | monomial J c =>
    rw [hasseDeriv_monomial, Finsupp.prod_zero_index, Nat.cast_one, mul_one, tsub_zero]
  | add P Q hP hQ => rw [map_add, hP, hQ]

/-- Hasse derivatives commute with changes of coefficients. -/
theorem map_hasseDeriv (f : R →+* S) (I : σ →₀ ℕ) (P : MvPolynomial σ R) :
    map f (hasseDeriv I P) = hasseDeriv I (map f P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial J c =>
    rw [hasseDeriv_monomial, map_monomial, map_monomial, hasseDeriv_monomial, map_mul,
      map_natCast]
  | add P Q hP hQ => rw [map_add, map_add, map_add, map_add, hP, hQ]

/-- A Hasse derivative does not raise the partial degrees. -/
theorem degreeOf_hasseDeriv_le (h : σ) (I : σ →₀ ℕ) (P : MvPolynomial σ R) :
    degreeOf h (hasseDeriv I P) ≤ degreeOf h P := by
  rw [degreeOf_le_iff]
  intro L hL
  rw [mem_support_iff, coeff_hasseDeriv] at hL
  have hLI : L + I ∈ P.support := mem_support_iff.2 fun h0 => hL (by rw [h0, mul_zero])
  exact (Nat.le_add_right _ _).trans (degreeOf_le_iff.1 le_rfl _ hLI)

/-- The partial derivative of a Hasse derivative: `∂ₕ D^I = (I h + 1) D^(I + eₕ)`. -/
theorem pderiv_hasseDeriv (h : σ) (I : σ →₀ ℕ) (P : MvPolynomial σ R) :
    pderiv h (hasseDeriv I P) = (I h + 1) • hasseDeriv (I + single h 1) P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial J c =>
    -- the products of binomial coefficients over a common set of variables
    have h1 : (I.prod fun g i => (J g).choose i) =
        ∏ g ∈ insert h I.support, (J g).choose (I g) :=
      Finsupp.prod_of_support_subset I (Finset.subset_insert _ _) _
        fun g _ => Nat.choose_zero_right _
    have hsupp : (I + single h 1).support ⊆ insert h I.support := by
      intro g hg
      rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hg
      by_cases hgh : g = h
      · exact hgh ▸ Finset.mem_insert_self _ _
      · rw [Finsupp.single_eq_of_ne hgh, add_zero] at hg
        exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.2 hg)
    have h2 : ((I + single h 1).prod fun g i => (J g).choose i) =
        ∏ g ∈ insert h I.support, (J g).choose ((I + single h 1 : σ →₀ ℕ) g) :=
      Finsupp.prod_of_support_subset _ hsupp _ fun g _ => Nat.choose_zero_right _
    have hmem : h ∈ insert h I.support := Finset.mem_insert_self _ _
    have hrest : ∏ g ∈ (insert h I.support).erase h,
        (J g).choose ((I + single h 1 : σ →₀ ℕ) g) =
        ∏ g ∈ (insert h I.support).erase h, (J g).choose (I g) :=
      Finset.prod_congr rfl fun g hg => by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hg), add_zero]
    have hnat : (I.prod fun g i => (J g).choose i) * (J h - I h) =
        (I h + 1) * ((I + single h 1).prod fun g i => (J g).choose i) := by
      rw [h1, h2, ← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem, hrest,
        Finsupp.add_apply, Finsupp.single_eq_same, mul_right_comm, ← Nat.choose_succ_right_eq]
      ring
    rw [hasseDeriv_monomial, pderiv_monomial, hasseDeriv_monomial, smul_monomial, nsmul_eq_mul,
      tsub_tsub, Finsupp.tsub_apply, mul_assoc, ← Nat.cast_mul, hnat, Nat.cast_mul, mul_left_comm]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ, smul_add]

/-- The constant coefficient of `P(X + ξ)` is `P(ξ)`. -/
theorem coeff_zero_translate (ξ : σ → R) (P : MvPolynomial σ R) :
    coeff 0 (translate ξ P) = eval ξ P := by
  have h : (constantCoeff.comp (translate ξ).toRingHom : MvPolynomial σ R →+* R) = eval ξ := by
    apply ringHom_ext
    · intro r
      simp [translate]
    · intro i
      simp [translate]
  have h' := congrArg (fun f : MvPolynomial σ R →+* R => f P) h
  simpa [constantCoeff_eq] using h'

/-- Partial derivatives commute with translations. -/
theorem translate_pderiv (ξ : σ → R) (h : σ) (P : MvPolynomial σ R) :
    translate ξ (pderiv h P) = pderiv h (translate ξ P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [translate]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : translate ξ (X i) = X i + C (ξ i) := by simp [translate]
    have hd : translate ξ (pderiv h (X i : MvPolynomial σ R)) = pderiv h (X i) := by
      rw [pderiv_X]
      by_cases hi : i = h
      · subst hi
        simp
      · simp [Pi.single_eq_of_ne hi]
    rw [Derivation.leibniz, map_add, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, hd, hp, hX, smul_eq_mul, smul_eq_mul, map_add, pderiv_C, add_zero]

/-- Over a field of characteristic zero the Hasse derivatives are obtained from each other by
partial derivatives. -/
theorem hasseDeriv_add_single {K : Type*} [Field K] [CharZero K] (h : σ) (I : σ →₀ ℕ)
    (P : MvPolynomial σ K) :
    hasseDeriv (I + single h 1) P = ((I h + 1 : ℕ) : K)⁻¹ • pderiv h (hasseDeriv I P) := by
  rw [pderiv_hasseDeriv, ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)

/-- Over a field of characteristic zero Hasse derivatives commute with translations. -/
theorem translate_hasseDeriv {K : Type*} [Field K] [CharZero K] (ξ : σ → K) (I : σ →₀ ℕ)
    (P : MvPolynomial σ K) : translate ξ (hasseDeriv I P) = hasseDeriv I (translate ξ P) := by
  classical
  induction hn : I.degree generalizing I with
  | zero =>
    have hI : I = 0 := (Finsupp.degree_eq_zero_iff I).1 hn
    rw [hI, hasseDeriv_zero, hasseDeriv_zero]
  | succ n ih =>
    obtain ⟨h, hh⟩ : ∃ h, I h ≠ 0 := by
      by_contra hno
      have hI : I = 0 := Finsupp.ext fun g => not_not.1 fun hg => hno ⟨g, hg⟩
      rw [hI, map_zero] at hn
      exact Nat.succ_ne_zero n hn.symm
    have hI : I = (I - single h 1) + single h 1 := by
      ext g
      by_cases hgh : g = h
      · subst hgh
        rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hgh]
        omega
    have hdeg : (I - single h 1).degree = n := by
      have := congrArg Finsupp.degree hI
      rw [map_add, Finsupp.degree_single, hn] at this
      omega
    rw [hI, hasseDeriv_add_single, hasseDeriv_add_single, map_smul, translate_pderiv,
      ih _ hdeg]

/-- **Taylor's formula.**  Over a field of characteristic zero the value at `ξ` of the Hasse
derivative of multi-index `I` of `P` is the coefficient of `X ^ I` in `P(X + ξ)`. -/
theorem eval_hasseDeriv {K : Type*} [Field K] [CharZero K] (ξ : σ → K) (I : σ →₀ ℕ)
    (P : MvPolynomial σ K) : eval ξ (hasseDeriv I P) = coeff I (translate ξ P) := by
  have h1 : (I.prod fun h i => ((0 : σ →₀ ℕ) h + i).choose i) = 1 :=
    Finset.prod_eq_one fun h _ => by
      show ((0 : σ →₀ ℕ) h + I h).choose (I h) = 1
      rw [Finsupp.zero_apply, zero_add, Nat.choose_self]
  rw [← coeff_zero_translate, translate_hasseDeriv, coeff_hasseDeriv, zero_add, h1,
    Nat.cast_one, one_mul]

end MvPolynomial
