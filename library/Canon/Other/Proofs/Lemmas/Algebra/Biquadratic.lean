import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# Irreducibility of biquadratic polynomials

A polynomial `a + b X² + c X⁴` over a GCD domain with `a` and `c` coprime is irreducible when
neither `b² - 4ac` nor `a c` is a square in the fraction field.
-/

namespace Polynomial

/-- Over a field `X⁴ + β X² + γ` is irreducible if neither `β² - 4 γ` nor `γ` is a square.
-/
theorem irreducible_monic_biquadratic {K : Type*} [Field K] {β γ : K}
    (hd : ¬IsSquare (β ^ 2 - 4 * γ)) (hc : ¬IsSquare γ) :
    Irreducible (X ^ 4 + C β * X ^ 2 + C γ) := by
  have hdeg : (X ^ 4 + C β * X ^ 2 + C γ).natDegree = 4 := by compute_degree!
  have hm : (X ^ 4 + C β * X ^ 2 + C γ).Monic := by monicity!
  refine hm.irreducible_iff_natDegree'.2 ⟨fun h => ?_, fun f g hf hg hfg hmem => ?_⟩
  · rw [h, natDegree_one] at hdeg
    omega
  rw [hdeg, Finset.mem_Ioc] at hmem
  have hfd : f.natDegree + g.natDegree = 4 := by rw [← hf.natDegree_mul hg, hfg, hdeg]
  obtain hg1 | hg2 : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  · have he := congrArg (eval (-g.coeff 0)) hfg
    rw [hg.eq_X_add_C hg1] at he
    simp at he
    exact hd ⟨2 * g.coeff 0 ^ 2 + β, by linear_combination 4 * he⟩
  have hf2 : f.natDegree = 2 := by omega
  have e₁ : f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
    conv_lhs => rw [hf.as_sum, hf2]
    simp [Finset.sum_range_succ]; ring
  have e₂ : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
    conv_lhs => rw [hg.as_sum, hg2]
    simp [Finset.sum_range_succ]; ring
  generalize f.coeff 1 = c₁ at e₁
  generalize f.coeff 0 = d₁ at e₁
  generalize g.coeff 1 = c₂ at e₂
  generalize g.coeff 0 = d₂ at e₂
  subst e₁ e₂
  have h : X ^ 4 + C (c₁ + c₂) * X ^ 3 + C (d₁ + d₂ + c₁ * c₂) * X ^ 2 +
      C (c₁ * d₂ + c₂ * d₁) * X + C (d₁ * d₂) = X ^ 4 + C β * X ^ 2 + C γ := by
    rw [← hfg]; simp only [C_add, C_mul]; ring
  have h₀ := congrArg (fun p => p.coeff 0) h
  have h₁ := congrArg (fun p => p.coeff 1) h
  have h₂ := congrArg (fun p => p.coeff 2) h
  have h₃ := congrArg (fun p => p.coeff 3) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h₀ h₁ h₂ h₃
  norm_num at h₀ h₁ h₂ h₃
  obtain rfl : c₂ = -c₁ := by linear_combination h₃
  rcases mul_eq_zero.1 (show c₁ * (d₂ - d₁) = 0 by linear_combination h₁) with h' | h'
  · subst h'
    exact hd ⟨d₁ - d₂, by rw [← h₀, ← h₂]; ring⟩
  · exact hc ⟨d₁, by rw [← h₀, sub_eq_zero.1 h']⟩

/-- A square in the fraction field of an integrally closed domain is a square. -/
theorem _root_.IsSquare.of_algebraMap {R K : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {x : R}
    (h : IsSquare (algebraMap R K x)) : IsSquare x := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective R k
  have hq0 : algebraMap R K q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have he : p ^ 2 = x * q ^ 2 := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_pow, map_pow, hk]
    field_simp
  obtain ⟨t, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1
    (show q ^ 2 ∣ p ^ 2 from ⟨x, by rw [he]; ring⟩)
  exact ⟨t, mul_right_cancel₀ (pow_ne_zero 2 (nonZeroDivisors.ne_zero hq))
    (by linear_combination -he)⟩

/-- A biquadratic with coprime ends is irreducible when neither the discriminant nor the product
of the ends is a square. -/
theorem irreducible_biquadratic {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {a b c : R} (hc : c ≠ 0) (hac : IsRelPrime a c) (hd : ¬IsSquare (b ^ 2 - 4 * a * c))
    (hp : ¬IsSquare (a * c)) : Irreducible (C a + C b * X ^ 2 + C c * X ^ 4) := by
  set K := FractionRing R
  have hprim : (C a + C b * X ^ 2 + C c * X ^ 4).IsPrimitive := fun r hr => by
    rw [C_dvd_iff_dvd_coeff] at hr
    refine hac ?_ ?_
    · simpa [coeff_X_pow, coeff_C] using hr 0
    · simpa [coeff_X_pow, coeff_C] using hr 4
  rw [hprim.irreducible_iff_irreducible_map_fraction_map (K := K)]
  set φ := algebraMap R K
  have hc' : φ c ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective R K)).2 hc
  have he : (C a + C b * X ^ 2 + C c * X ^ 4).map φ =
      C (φ c) * (X ^ 4 + C (φ b / φ c) * X ^ 2 + C (φ a / φ c)) := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X]
    rw [mul_add, mul_add, ← mul_assoc, ← C_mul, ← C_mul, mul_div_cancel₀ _ hc',
      mul_div_cancel₀ _ hc']
    ring
  rw [he, irreducible_isUnit_mul (isUnit_C.2 hc'.isUnit)]
  refine irreducible_monic_biquadratic (fun h => hd ?_) fun h => hp ?_
  · refine IsSquare.of_algebraMap (K := K) ?_
    obtain ⟨k, hk⟩ := h
    refine ⟨φ c * k, ?_⟩
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    have e₁ := div_mul_cancel₀ (φ b) hc'
    have e₂ := div_mul_cancel₀ (φ a) hc'
    linear_combination φ c ^ 2 * hk - (φ b + φ b / φ c * φ c) * e₁ + 4 * φ c * e₂
  · refine IsSquare.of_algebraMap (K := K) ?_
    obtain ⟨k, hk⟩ := h
    refine ⟨φ c * k, ?_⟩
    rw [map_mul]
    linear_combination φ c ^ 2 * hk - φ c * div_mul_cancel₀ (φ a) hc'

end Polynomial
