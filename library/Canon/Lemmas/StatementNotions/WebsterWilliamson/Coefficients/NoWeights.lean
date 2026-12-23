import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Canon.StatementNotions.WebsterWilliamson.Coefficients
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Units without weights

Two examples of algebraic units that are no Weil numbers: the number `1 + √2`, and the roots of a
polynomial of degree four. Some complex conjugates of the latter have the absolute value one.

## Main results

* `WebsterWilliamson.exists_unit_sq_eq`, `WebsterWilliamson.exists_unit_pow_eq`: they exist in
  finite extensions of the field of `ℓ`-adic numbers.
* `WebsterWilliamson.not_isWeilNumber_of_sq_eq`, `WebsterWilliamson.not_isWeilNumber_of_pow_eq`
-/

open Polynomial

namespace WebsterWilliamson

/-- A monic polynomial with integral coefficients and an invertible constant term has a root among
the units of the ring of integers of a finite extension of the field of `ℓ`-adic numbers. -/
theorem exists_unit_aeval_eq_zero (ℓ : ℕ) [Fact ℓ.Prime] {P : ℤ[X]} (hP : P.Monic)
    (hd : P.degree ≠ 0) (h : IsUnit (P.coeff 0)) :
    ∃ (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (_ : FiniteDimensional ℚ_[ℓ] E)
      (u : (IntegerRing E)ˣ), aeval (u : IntegerRing E) P = 0 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective (AlgebraicClosure ℚ_[ℓ])
    (algebraMap ℤ (AlgebraicClosure ℚ_[ℓ])).injective_int P hd
  let E := IntermediateField.adjoin ℚ_[ℓ] {x}
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ_[ℓ] x⟩
  have hy : aeval y P = 0 := Subtype.ext ((aeval_algebraMap_apply _ y P).symm.trans hx)
  let z : IntegerRing E := ⟨y, IsIntegral.tower_top ⟨P, hP, hy⟩⟩
  have hz : aeval z P = 0 :=
    Subtype.ext ((aeval_algebraMap_apply E (A := integralClosure ℤ_[ℓ] E) z P).symm.trans hy)
  have hu : IsUnit z := by
    have h₁ := hz
    rw [← P.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at h₁
    exact isUnit_of_mul_isUnit_left (h₁ ▸ (h.map _).neg)
  exact ⟨E, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x), hu.unit,
    hz⟩

theorem exists_unit_sq_eq (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (_ : FiniteDimensional ℚ_[ℓ] E)
      (u : (IntegerRing E)ˣ), (u : IntegerRing E) ^ 2 = 2 * u + 1 := by
  have hd : (X ^ 2 - 2 * X - 1 : ℤ[X]).degree = 2 := by compute_degree!
  obtain ⟨E, hE, u, hu⟩ := exists_unit_aeval_eq_zero ℓ (P := X ^ 2 - 2 * X - 1) (by monicity!)
    (hd ▸ two_ne_zero) (by simp)
  simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one] at hu
  exact ⟨E, hE, u, by linear_combination hu⟩

theorem exists_unit_pow_eq (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (_ : FiniteDimensional ℚ_[ℓ] E)
      (u : (IntegerRing E)ˣ), (u : IntegerRing E) ^ 4 + 1 = 2 * u ^ 3 + 2 * u := by
  have hd : (X ^ 4 - 2 * X ^ 3 - 2 * X + 1 : ℤ[X]).degree = 4 := by compute_degree!
  obtain ⟨E, hE, u, hu⟩ := exists_unit_aeval_eq_zero ℓ (P := X ^ 4 - 2 * X ^ 3 - 2 * X + 1)
    (by monicity!) (hd ▸ four_ne_zero) (by simp)
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat, map_one] at hu
  exact ⟨E, hE, u, by linear_combination hu⟩

/-- The number `1 + √2` is not a Weil number. -/
theorem not_isWeilNumber_of_sq_eq {K : Type*} [Field K] [CharZero K] {α : K}
    (hα : α ^ 2 = 2 * α + 1) (q : ℕ) (w : ℤ) : ¬ IsWeilNumber q w α := by
  intro ⟨h, h'⟩
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (minpoly ℚ α)
    (minpoly.degree_pos h.isIntegral).ne'
  have hβ' : β ^ 2 = 2 * β + 1 := by
    have hd : minpoly ℚ α ∣ X ^ 2 - 2 * X - 1 := minpoly.dvd _ _ (by
      simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one]
      linear_combination hα)
    have := aeval_eq_zero_of_dvd_aeval_eq_zero hd hβ
    simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one] at this
    linear_combination this
  have hre := congrArg Complex.re hβ'
  have him := congrArg Complex.im hβ'
  simp [sq] at hre him
  have hy : β.im = 0 := by
    by_contra hy
    have : β.re = 1 := mul_right_cancel₀ hy (by linear_combination him / 2)
    nlinarith [sq_nonneg β.im]
  have hn := congr($(h' β hβ) ^ 2)
  rw [Complex.sq_norm, Complex.normSq_apply, hy, mul_zero, add_zero,
    ← Real.rpow_mul_natCast q.cast_nonneg, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
    Real.rpow_intCast] at hn
  have h₂ : IsSquare (2 : ℚ) := ⟨((q : ℚ) ^ w - 3) / 2, by
    rw [← Rat.cast_inj (α := ℝ)]
    push_cast
    rw [← hn]
    rw [hy] at hre
    linear_combination -(β.re ^ 2 + 2 * β.re - 1) / 4 * hre⟩
  norm_num at h₂

theorem irreducible_quartic : Irreducible (X ^ 4 + 2 * X ^ 3 - 4 * X - 2 : ℤ[X]) := by
  have hd : (X ^ 4 + 2 * X ^ 3 - 4 * X - 2 : ℤ[X]).degree = 4 := by compute_degree!
  have hm : (X ^ 4 + 2 * X ^ 3 - 4 * X - 2 : ℤ[X]).Monic := by monicity!
  refine irreducible_of_eisenstein_criterion (P := Ideal.span {2})
    ((Ideal.span_singleton_prime two_ne_zero).2 (Nat.prime_iff_prime_int.1 Nat.prime_two)) ?_
      (fun n hn ↦ ?_) (hd ▸ four_pos) ?_ hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    decide
  · rw [hd] at hn
    have hn' : n < 4 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [coeff_X, coeff_ofNat_mul]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp

variable {K : Type*} [Field K] [CharZero K] {α : K} (hα : α ^ 4 + 1 = 2 * α ^ 3 + 2 * α)

include hα

/-- The complex conjugates of a root of the polynomial `X ^ 4 - 2 * X ^ 3 - 2 * X + 1` are all of
its complex roots. -/
theorem aeval_minpoly_eq_zero_iff {β : ℂ} :
    aeval β (minpoly ℚ α) = 0 ↔ β ^ 4 + 1 = 2 * β ^ 3 + 2 * β := by
  have hm : (X ^ 4 + 2 * X ^ 3 - 4 * X - 2 : ℤ[X]).Monic := by monicity!
  have h : (X ^ 4 + 2 * X ^ 3 - 4 * X - 2 : ℤ[X]).map (algebraMap ℤ ℚ) = minpoly ℚ (α - 1) := by
    refine minpoly.eq_of_irreducible_of_monic ((hm.irreducible_iff_irreducible_map_fraction_map
      (K := ℚ)).1 irreducible_quartic) ?_ (hm.map _)
    simp only [aeval_map_algebraMap, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination hα
  have h' : minpoly ℚ α = (minpoly ℚ (α - 1)).comp (X - C 1) := by
    rw [← minpoly.add_algebraMap, map_one, sub_add_cancel]
  simp only [h', ← h, aeval_comp, aeval_map_algebraMap, map_sub, map_add, map_mul, map_pow, aeval_X,
    map_ofNat, map_one]
  constructor <;> intro h <;> linear_combination h

/-- A root of the polynomial `X ^ 4 - 2 * X ^ 3 - 2 * X + 1` is not a Weil number. -/
theorem not_isWeilNumber_of_pow_eq (q : ℕ) (w : ℤ) : ¬ IsWeilNumber q w α := by
  intro h
  obtain ⟨r, ⟨hr, -⟩, hr'⟩ :
      (0 : ℝ) ∈ (fun r : ℝ ↦ r ^ 4 + 1 - 2 * r ^ 3 - 2 * r) '' Set.Icc 2 3 :=
    intermediate_value_Icc (by norm_num) (by fun_prop) (by norm_num)
  have hr₀ : r ≠ 0 := by positivity
  have h₁ := h.2 r ((aeval_minpoly_eq_zero_iff hα).2 (by exact_mod_cast by linear_combination hr'))
  have h₂ := h.2 (r⁻¹ : ℝ) ((aeval_minpoly_eq_zero_iff hα).2 (by
    norm_cast
    field_simp
    linear_combination hr'))
  rw [← h₁, Complex.norm_real, Complex.norm_real, norm_inv,
    Real.norm_of_nonneg (by positivity)] at h₂
  have : r * r⁻¹ = 1 := mul_inv_cancel₀ hr₀
  nlinarith

/-- But its powers have complex conjugates with the absolute value one. -/
theorem exists_norm_eq_one (n : ℕ) :
    IsAlgebraic ℚ (α ^ n) ∧ ∃ β : ℂ, aeval β (minpoly ℚ (α ^ n)) = 0 ∧ ‖β‖ = 1 := by
  have ha : IsAlgebraic ℚ α := by
    by_contra ha
    have := (aeval_minpoly_eq_zero_iff hα (β := 0)).1 (by
      rw [minpoly.eq_zero fun h ↦ ha h.isAlgebraic, map_zero])
    simp at this
  let t : ℝ := 1 - √3
  have ht : t ^ 2 = 2 * t + 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    simp only [t]
    linear_combination this
  have ht' : 0 ≤ 1 - (t / 2) ^ 2 := by
    have h₁ : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    have h₂ : t ≤ 0 := sub_nonpos.2 h₁
    nlinarith
  let β : ℂ := ⟨t / 2, √(1 - (t / 2) ^ 2)⟩
  have hβ : β ^ 2 = t * β - 1 := by
    apply Complex.ext
    · have := Real.sq_sqrt ht'
      simp [β, sq] at this ⊢
      linear_combination -this
    · simp [β, sq]
      ring
  have ht'' : (t : ℂ) ^ 2 = 2 * t + 2 := by exact_mod_cast ht
  have hβ' : aeval β (minpoly ℚ α) = 0 := (aeval_minpoly_eq_zero_iff hα).2 (by
    linear_combination (β ^ 2 - (2 - t) * β + 1) * hβ + β ^ 2 * ht'')
  have hβ'' : ‖β‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    have := Real.sq_sqrt ht'
    simp only [β]
    linear_combination this
  have hd : minpoly ℚ α ∣ (minpoly ℚ (α ^ n)).comp (X ^ n) :=
    minpoly.dvd _ _ (by rw [aeval_comp, map_pow, aeval_X, minpoly.aeval])
  exact ⟨ha.pow n, β ^ n, by simpa [aeval_comp] using aeval_eq_zero_of_dvd_aeval_eq_zero hd hβ',
    by rw [norm_pow, hβ'', one_pow]⟩

end WebsterWilliamson
