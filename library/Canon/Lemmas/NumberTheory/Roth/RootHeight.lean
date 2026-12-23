import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Polynomial.GaussNorm

/-!
# Roth's lemma: the height of a multiple root in a number field

Let `V ≠ 0` be a polynomial with integer coefficients of absolute value at most `B`, and let `ξ`
in a number field `K` be a root of `V` of multiplicity `μ`. Then
`H(ξ) ^ μ ≤ (√(deg V + 1) * B) ^ [K : ℚ]`, where `H` is the multiplicative height.

Write `V = (X - ξ) ^ μ * Q` over `K` and let `a` be the leading coefficient of `Q`. At a finite
place `v` the Gauss norm is multiplicative and `V` has Gauss norm at most `1`, so
`max |ξ|_v 1 ^ μ * |a|_v ≤ 1`. At an infinite place `w` the Mahler measure is multiplicative, it
is at least the absolute value of the leading coefficient and at most `√(deg V + 1)` times the
largest coefficient, so `max |ξ|_w 1 ^ μ * |a|_w ≤ √(deg V + 1) * B`. The product formula for `a`
combines the two.

## Main results

* `NumberField.FinitePlace.max_pow_mul_apply_leadingCoeff_le_one`: the estimate at a finite place.
* `NumberField.InfinitePlace.max_pow_mul_apply_leadingCoeff_le`: the estimate at an infinite
  place.
* `Polynomial.mulHeight₁_pow_rootMultiplicity_le`: the bound for `H(ξ) ^ μ`.
-/

open Polynomial

namespace NumberField

variable {K : Type*} [Field K]

/-- If a polynomial `V` with integer coefficients factors over a number field `K` as
`(X - ξ) ^ μ * Q`, then `max (v ξ) 1 ^ μ * v a ≤ 1` at every finite place `v` of `K`, where `a`
is the leading coefficient of `Q`. -/
theorem FinitePlace.max_pow_mul_apply_leadingCoeff_le_one [NumberField K] (v : FinitePlace K)
    (V : ℤ[X]) (ξ : K) (μ : ℕ) (Q : K[X]) (hQ : V.map (Int.castRingHom K) = (X - C ξ) ^ μ * Q) :
    max (v ξ) 1 ^ μ * v Q.leadingCoeff ≤ 1 := by
  have hna : IsNonarchimedean v.val := FinitePlace.add_le v
  have hpow : ∀ n : ℕ, ((X - C ξ) ^ n : K[X]).gaussNorm v.val 1 =
      ((X - C ξ : K[X]).gaussNorm v.val 1) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, ← C_1, gaussNorm_C]
      exact v.val.map_one
    | succ n ih => rw [pow_succ, gaussNorm_mul hna one_pos, ih, pow_succ]
  have h0 : v ξ ≤ (X - C ξ : K[X]).gaussNorm v.val 1 := by
    have := (X - C ξ : K[X]).le_gaussNorm v.val zero_le_one 0
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, pow_zero, mul_one,
      AbsoluteValue.map_neg] at this
    exact this
  have h1 : 1 ≤ (X - C ξ : K[X]).gaussNorm v.val 1 := by
    have := (X - C ξ : K[X]).le_gaussNorm v.val zero_le_one 1
    simp only [coeff_sub, coeff_X_one, coeff_C_succ, sub_zero, pow_one, mul_one,
      AbsoluteValue.map_one] at this
    exact this
  have h2 : v Q.leadingCoeff ≤ Q.gaussNorm v.val 1 := by
    have := Q.le_gaussNorm v.val zero_le_one Q.natDegree
    simp only [coeff_natDegree, one_pow, mul_one] at this
    exact this
  have h3 : (V.map (Int.castRingHom K)).gaussNorm v.val 1 ≤ 1 := by
    obtain ⟨i, hi⟩ := (V.map (Int.castRingHom K)).exists_eq_gaussNorm v.val 1
    rw [hi, one_pow, mul_one, coeff_map]
    exact IsNonarchimedean.apply_intCast_le_one hna
  calc max (v ξ) 1 ^ μ * v Q.leadingCoeff
      ≤ (X - C ξ : K[X]).gaussNorm v.val 1 ^ μ * Q.gaussNorm v.val 1 :=
        mul_le_mul (pow_le_pow_left₀ (le_max_of_le_right zero_le_one) (max_le h0 h1) μ) h2
          (apply_nonneg v _) (pow_nonneg (zero_le_one.trans h1) μ)
    _ = (V.map (Int.castRingHom K)).gaussNorm v.val 1 := by
        rw [hQ, gaussNorm_mul hna one_pos, hpow]
    _ ≤ 1 := h3

/-- If a polynomial `V` with integer coefficients of absolute value at most `B` factors over a
field `K` as `(X - ξ) ^ μ * Q`, then `max (w ξ) 1 ^ μ * w a ≤ √(deg V + 1) * B` at every infinite
place `w` of `K`, where `a` is the leading coefficient of `Q`. -/
theorem InfinitePlace.max_pow_mul_apply_leadingCoeff_le (w : InfinitePlace K) (V : ℤ[X]) (ξ : K)
    (μ : ℕ) (Q : K[X]) (hQ : V.map (Int.castRingHom K) = (X - C ξ) ^ μ * Q) (B : ℝ)
    (hB : ∀ i, |((V.coeff i : ℤ) : ℝ)| ≤ B) :
    max (w ξ) 1 ^ μ * w Q.leadingCoeff ≤ √(V.natDegree + 1) * B := by
  set φ : K →+* ℂ := w.embedding with hφ
  have hmap : V.map (Int.castRingHom ℂ) = (X - C (φ ξ)) ^ μ * Q.map φ := by
    have := congrArg (Polynomial.map φ) hQ
    rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C] at this
    rw [← this]
    congr 1
    exact RingHom.ext_int _ _
  have hpow : ∀ n : ℕ, ((X - C (φ ξ)) ^ n : ℂ[X]).mahlerMeasure = max 1 ‖φ ξ‖ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mahlerMeasure_mul, ih, mahlerMeasure_X_sub_C, pow_succ]
  have h1 : (V.map (Int.castRingHom ℂ)).mahlerMeasure =
      max 1 ‖φ ξ‖ ^ μ * (Q.map φ).mahlerMeasure := by
    rw [hmap, mahlerMeasure_mul, hpow]
  have h2 : w Q.leadingCoeff ≤ (Q.map φ).mahlerMeasure := by
    have := (Q.map φ).leadingCoeff_le_mahlerMeasure
    rwa [leadingCoeff_map, hφ, InfinitePlace.norm_embedding_eq] at this
  have h3 : (V.map (Int.castRingHom ℂ)).supNorm ≤ B := by
    obtain ⟨i, hi⟩ := (V.map (Int.castRingHom ℂ)).exists_eq_supNorm
    rw [hi, coeff_map]
    simpa using hB i
  have hdeg : (V.map (Int.castRingHom ℂ)).natDegree = V.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) V
  have hw : w ξ = ‖φ ξ‖ := (InfinitePlace.norm_embedding_eq w ξ).symm
  calc max (w ξ) 1 ^ μ * w Q.leadingCoeff
      ≤ max 1 ‖φ ξ‖ ^ μ * (Q.map φ).mahlerMeasure := by
        rw [hw, max_comm]
        gcongr
    _ = (V.map (Int.castRingHom ℂ)).mahlerMeasure := h1.symm
    _ ≤ √((V.map (Int.castRingHom ℂ)).natDegree + 1) * (V.map (Int.castRingHom ℂ)).supNorm :=
        mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _
    _ ≤ √(V.natDegree + 1) * B := by
        rw [hdeg]
        gcongr

end NumberField

namespace Polynomial

open NumberField

/-- If `ξ` in a number field `K` is a root of multiplicity `μ` of a non-zero polynomial `V` with
integer coefficients of absolute value at most `B`, then
`H(ξ) ^ μ ≤ (√(deg V + 1) * B) ^ [K : ℚ]` for the multiplicative height `H`. -/
theorem mulHeight₁_pow_rootMultiplicity_le {K : Type*} [Field K] [NumberField K]
    (V : Polynomial ℤ) (hV : V ≠ 0) (ξ : K) (B : ℝ) (hB : ∀ i, |((V.coeff i : ℤ) : ℝ)| ≤ B) :
    Height.mulHeight₁ ξ ^ Polynomial.rootMultiplicity ξ (V.map (Int.castRingHom K)) ≤
      (Real.sqrt (V.natDegree + 1) * B) ^ Module.finrank ℚ K := by
  have hVK : V.map (Int.castRingHom K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hV
  obtain ⟨Q, hQ⟩ := pow_rootMultiplicity_dvd (V.map (Int.castRingHom K)) ξ
  set μ := rootMultiplicity ξ (V.map (Int.castRingHom K))
  have ha : Q.leadingCoeff ≠ 0 := by
    rw [leadingCoeff_ne_zero]
    rintro rfl
    exact hVK (by rw [hQ, mul_zero])
  have hfin₁ : (fun v : FinitePlace K ↦ max (v ξ) 1).HasFiniteMulSupport := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [Function.HasFiniteMulSupport]
    · exact (FinitePlace.hasFiniteMulSupport hξ).max Function.hasFiniteMulSupport_one
  have hfin₂ : (fun v : FinitePlace K ↦ v Q.leadingCoeff).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport ha
  -- the product formula for the leading coefficient of `Q`
  have key : Height.mulHeight₁ ξ ^ μ =
      (∏ w : InfinitePlace K, (max (w ξ) 1 ^ μ * w Q.leadingCoeff) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, max (v ξ) 1 ^ μ * v Q.leadingCoeff := by
    rw [finprod_mul_distrib (hfin₁.fun_pow μ) hfin₂, ← finprod_pow hfin₁]
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, NumberField.mulHeight₁_eq, mul_pow, ← Finset.prod_pow]
    simp_rw [← pow_mul, mul_comm μ]
    rw [mul_mul_mul_comm, NumberField.prod_abs_eq_one ha, mul_one]
  have hF : (∏ᶠ v : FinitePlace K, max (v ξ) 1 ^ μ * v Q.leadingCoeff) ≤ 1 :=
    (finprod_induction (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1) ⟨zero_le_one, le_rfl⟩
      (fun _ _ hx hy ↦ ⟨mul_nonneg hx.1 hy.1, mul_le_one₀ hx.2 hy.1 hy.2⟩)
      (fun v ↦ ⟨by positivity, v.max_pow_mul_apply_leadingCoeff_le_one V ξ μ Q hQ⟩)).2
  have hA : ∀ w : InfinitePlace K, 0 ≤ max (w ξ) 1 ^ μ * w Q.leadingCoeff := fun w ↦ by
    positivity
  calc Height.mulHeight₁ ξ ^ μ
      ≤ ∏ w : InfinitePlace K, (max (w ξ) 1 ^ μ * w Q.leadingCoeff) ^ w.mult := by
        rw [key]
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun w _ ↦ pow_nonneg (hA w) _) hF
    _ ≤ ∏ w : InfinitePlace K, (Real.sqrt (V.natDegree + 1) * B) ^ w.mult :=
        Finset.prod_le_prod (fun w _ ↦ pow_nonneg (hA w) _) fun w _ ↦
          pow_le_pow_left₀ (hA w) (w.max_pow_mul_apply_leadingCoeff_le V ξ μ Q hQ B hB) _
    _ = (Real.sqrt (V.natDegree + 1) * B) ^ Module.finrank ℚ K := by
        rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

end Polynomial
