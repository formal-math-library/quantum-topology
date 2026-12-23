import Canon.Other.Proofs.KnotPolynomial.LaurentSpan
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Lemmas on spans and monicity of Laurent polynomials
-/

noncomputable section

open LaurentPolynomial

namespace Canon

open scoped LaurentPolynomial

variable {R : Type*} [Semiring R] {f : R[T;T⁻¹]}

/-- The span is read off from two exponents between which the polynomial is supported. -/
theorem laurentSpan_eq {a b : ℤ} (ha : f.coeff a ≠ 0) (hb : f.coeff b ≠ 0)
    (h : ∀ m, f.coeff m ≠ 0 → a ≤ m ∧ m ≤ b) : laurentSpan f = ((b - a : ℤ) : WithBot ℤ) := by
  have hne : f.coeff.support.Nonempty := ⟨a, Finsupp.mem_support_iff.2 ha⟩
  rw [laurentSpan, dif_pos hne]
  congr 2
  · exact le_antisymm
      (Finset.max'_le _ _ _ fun m hm => (h m (Finsupp.mem_support_iff.1 hm)).2)
      (Finset.le_max' _ _ (Finsupp.mem_support_iff.2 hb))
  · exact le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.2 ha))
      (Finset.le_min' _ _ _ fun m hm => (h m (Finsupp.mem_support_iff.1 hm)).1)

/-- The zero polynomial has span `⊥`. -/
theorem laurentSpan_zero : laurentSpan (0 : R[T;T⁻¹]) = ⊥ := by
  simp [laurentSpan]

/-- A nonzero monomial has span zero. -/
theorem laurentSpan_single (n : ℤ) {r : R} (hr : r ≠ 0) :
    laurentSpan (.single n r : R[T;T⁻¹]) = 0 := by
  rw [laurentSpan_eq (a := n) (b := n)]
  · simp
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; exact hr
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]; exact hr
  · intro m hm
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hm
    split_ifs at hm with hnm
    · omega
    · exact absurd rfl hm

/-- Multiplying by a power of the variable shifts the coefficients. -/
theorem coeff_mul_T (f : R[T;T⁻¹]) (n m : ℤ) : (f * T n).coeff m = f.coeff (m - n) := by
  rw [T, AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (m₂ := m - n) (fun k _ => by omega),
    mul_one]

/-- Multiplying by a power of the variable keeps the span. -/
theorem laurentSpan_mul_T (f : R[T;T⁻¹]) (n : ℤ) : laurentSpan (f * T n) = laurentSpan f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [zero_mul]
  have hne : f.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    exact fun h => hf (LaurentPolynomial.ext fun m => by simp [h])
  have hmin := Finset.min'_mem _ hne
  have hmax := Finset.max'_mem _ hne
  rw [Finsupp.mem_support_iff] at hmin hmax
  have hval : laurentSpan f =
      ((f.coeff.support.max' hne - f.coeff.support.min' hne : ℤ) : WithBot ℤ) := by
    rw [laurentSpan, dif_pos hne]
  rw [hval, laurentSpan_eq (a := f.coeff.support.min' hne + n) (b := f.coeff.support.max' hne + n)]
  · congr 1; ring
  · rw [coeff_mul_T]; simpa using hmin
  · rw [coeff_mul_T]; simpa using hmax
  · intro m hm
    rw [coeff_mul_T] at hm
    have h1 := Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hm)
    have h2 := Finset.le_max' _ _ (Finsupp.mem_support_iff.2 hm)
    omega

/-- Multiplying by a power of the variable keeps monicity. -/
theorem IsMonicLaurent.mul_T (h : IsMonicLaurent f) (n : ℤ) : IsMonicLaurent (f * T n) := by
  obtain ⟨k, hk, hk'⟩ := h
  refine ⟨k + n, ?_, fun m hm => ?_⟩
  · rw [coeff_mul_T, add_sub_cancel_right]; exact hk
  · rw [coeff_mul_T]; exact hk' _ (by omega)

/-- A monic polynomial over a nontrivial ring is not zero. -/
theorem IsMonicLaurent.ne_zero [Nontrivial R] (h : IsMonicLaurent f) : f ≠ 0 := by
  rintro rfl
  obtain ⟨k, hk, -⟩ := h
  exact not_isUnit_zero (M₀ := R) (by simpa using hk)

/-- The top coefficient of a polynomial is unique, so monicity may be tested at the top. -/
theorem IsMonicLaurent.isUnit_of_top [Nontrivial R] (h : IsMonicLaurent f) {n : ℤ}
    (hn : f.coeff n ≠ 0) (hn' : ∀ m, n < m → f.coeff m = 0) : IsUnit (f.coeff n) := by
  obtain ⟨k, hk, hk'⟩ := h
  have hk0 : f.coeff k ≠ 0 := hk.ne_zero
  rcases lt_trichotomy n k with h' | h' | h'
  · exact absurd (hn' k h') hk0
  · exact h' ▸ hk
  · exact absurd (hk' n h') hn

variable {S : Type*} [Ring S] {g : S[T;T⁻¹]}

/-- Negation keeps the span. -/
theorem laurentSpan_neg (g : S[T;T⁻¹]) : laurentSpan (-g) = laurentSpan g := by
  have h : (-g).coeff.support = g.coeff.support := by simp [Finsupp.support_neg]
  simp only [laurentSpan, h]

/-- Negation keeps monicity. -/
theorem IsMonicLaurent.neg (h : IsMonicLaurent g) : IsMonicLaurent (-g) := by
  obtain ⟨k, hk, hk'⟩ := h
  exact ⟨k, by simpa using hk, fun m hm => by simp [hk' m hm]⟩

/-- A unit of the Laurent polynomials over a domain is a unit constant times a power of the
variable. -/
theorem exists_eq_C_mul_T_of_isUnit {k : Type*} [CommRing k] [IsDomain k] {u : k[T;T⁻¹]}
    (hu : IsUnit u) : ∃ (r : k) (n : ℤ), IsUnit r ∧ u = C r * T n := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨a, p, hp⟩ := exists_T_pow u
  obtain ⟨b, q, hq⟩ := exists_T_pow v
  have hpq : p * q = Polynomial.X ^ (a + b) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, mul_mul_mul_comm, hv, one_mul, ← T_add,
      Nat.cast_add]
  obtain ⟨j, -, w, hw⟩ := (dvd_prime_pow Polynomial.prime_X (a + b)).1 ⟨q, hpq.symm⟩
  obtain ⟨r, hr, hwr⟩ := Polynomial.isUnit_iff.1 w⁻¹.isUnit
  refine ⟨r, j - a, hr, ?_⟩
  have hp' : p = Polynomial.C r * Polynomial.X ^ j := by
    rw [hwr, ← hw, mul_comm p, Units.inv_mul_cancel_left]
  have h : u * T a = C r * T j := by
    rw [← hp, hp', Polynomial.toLaurent_C_mul_X_pow]
  calc u = u * T a * T (-a) := by rw [mul_T_assoc, add_neg_cancel, T_zero, mul_one]
    _ = C r * T (j - a) := by rw [h, mul_assoc, ← T_add, sub_eq_add_neg]

end Canon

end
