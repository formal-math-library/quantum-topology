import Canon.NumberTheory.Padics.MazurMeasure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms

open Polynomial

namespace MazurMeasureSanity

/-- `Σ*_{1 ≤ i < 5} i = 1 + 2 + 4 = 7` for `p = 3` (the multiple `3` is left out, the
right end `5` is excluded).
Catalogue: ht-not-sum-over-integers-prime-to-p. -/
theorem sumIcoPrimeTo_three_one_five : Int.sumIcoPrimeTo 3 1 5 (fun i => i) = 7 := by
  decide

/-- Over negative integers: `Σ*_{-3 ≤ i < 3} i² = 4 + 1 + 1 + 4 = 10` for `p = 3`
(`-3` and `0` are multiples of `3`).
Catalogue: ht-not-sum-over-integers-prime-to-p. -/
theorem sumIcoPrimeTo_three_sq : Int.sumIcoPrimeTo 3 (-3) 3 (fun i => i ^ 2) = 10 := by
  decide

/-- `N(2) = (3 - 1)·3² = 18` for `p = 3`.
Catalogue: ht-not-the-quantity-n-r-p-1-p-r. -/
theorem kummerIndex_three_two : Padic.kummerIndex 3 2 = 18 := by
  decide

/-- Agreement: for `p` prime, `N(r) = φ(p^{r+1})`, the order of `(ℤ/p^{r+1})ˣ`.
Catalogue: ht-not-the-quantity-n-r-p-1-p-r. -/
theorem kummerIndex_eq_totient (p r : ℕ) (hp : p.Prime) :
    Padic.kummerIndex p r = Nat.totient (p ^ (r + 1)) := by
  rw [Nat.totient_prime_pow_succ hp, Padic.kummerIndex, mul_comm]

variable {p : ℕ} [Fact p.Prime]

/-- Characterisation: the Euler congruence `cᴺ⁽ʳ⁾ ≡ 1 mod p^{r+1}` for every `c ∈ ℤ_p^×`.
Catalogue: ht-not-the-quantity-n-r-p-1-p-r. -/
theorem pow_kummerIndex_sub_one_dvd (c : ℤ_[p]ˣ) (r : ℕ) :
    (p : ℤ_[p]) ^ (r + 1) ∣ (c : ℤ_[p]) ^ Padic.kummerIndex p r - 1 := by
  have hmem : (c : ℤ_[p]) ^ Padic.kummerIndex p r - 1 ∈
      RingHom.ker (PadicInt.toZModPow (p := p) (r + 1)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_one, sub_eq_zero,
      kummerIndex_eq_totient p r Fact.out]
    have h2 := congrArg Units.val
      (ZMod.pow_totient (Units.map (PadicInt.toZModPow (p := p) (r + 1)).toMonoidHom c))
    simp only [Units.val_pow_eq_pow_val, Units.coe_map, Units.val_one] at h2
    exact h2
  rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem

/-- The Fermat quotient `(x^{p-1} - 1)/p` lies in `A₀`: it is integral at every unit,
though not at `0` (where it is `-1/p`).
Catalogue: ht-def-the-set-an-of-p-adically-integral-polynomials-with-leading-d. -/
theorem fermatQuotient_mem (p : ℕ) [Fact p.Prime] :
    C (p : ℚ_[p])⁻¹ * (X ^ (p - 1) - 1) ∈ Padic.unitIntegralPolynomials p 0 := by
  refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun c => ?_⟩
  obtain ⟨y, hy⟩ := pow_kummerIndex_sub_one_dvd c 0
  simp only [Padic.kummerIndex, pow_zero, mul_one, zero_add, pow_one] at hy
  have hy' := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hy
  simp only [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_one, PadicInt.coe_mul,
    PadicInt.coe_natCast] at hy'
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one, hy', inv_mul_cancel_left₀ hp0]
  exact y.2

/-- Instance and non-instance: `x² ∈ A₂` but `x ∉ A₂` (a coefficient below degree `2`).
Catalogue: ht-def-the-set-an-of-p-adically-integral-polynomials-with-leading-d. -/
theorem X_sq_mem_and_X_not_mem :
    (X ^ 2 : ℚ_[p][X]) ∈ Padic.unitIntegralPolynomials p 2 ∧
      (X : ℚ_[p][X]) ∉ Padic.unitIntegralPolynomials p 2 := by
  refine ⟨⟨fun k hk => ?_, fun c => ?_⟩, fun h => ?_⟩
  · rw [coeff_X_pow, if_neg (by omega)]
  · rw [eval_pow, eval_X]
    exact pow_mem (show ((c : ℤ_[p]) : ℚ_[p]) ∈ PadicInt.subring p from (c : ℤ_[p]).2) 2
  · have h1 := h.1 1 (by norm_num)
    simp at h1

/-- Agreement: `A = A₁` (vanishing at `0` is vanishing of the constant coefficient).
Catalogue: ht-def-the-set-a-of-polynomials-vanishing-at-0-and-integral-on-unit. -/
theorem mazurPolynomials_eq_one :
    Padic.mazurPolynomials p = Padic.unitIntegralPolynomials p 1 := by
  ext h
  simp only [Padic.mazurPolynomials, Padic.unitIntegralPolynomials, Set.mem_ofPred_eq,
    Nat.lt_one_iff, forall_eq, coeff_zero_eq_eval_zero]

/-- Instance and non-instance: `x ∈ A`, but the constant `1 ∉ A` although it is integral on
`ℤ_p^×`.
Catalogue: ht-def-the-set-a-of-polynomials-vanishing-at-0-and-integral-on-unit. -/
theorem X_mem_and_one_not_mem :
    (X : ℚ_[p][X]) ∈ Padic.mazurPolynomials p ∧ (1 : ℚ_[p][X]) ∉ Padic.mazurPolynomials p := by
  refine ⟨⟨eval_X, fun a => ?_⟩, fun h => ?_⟩
  · rw [eval_X]
    exact (a : ℤ_[p]).2
  · have h0 := h.1
    simp at h0

/-- Characterisation: the continuous function of `x ∈ A` is the inclusion `ℤ_p^× → ℤ_p`.
Catalogue: ht-def-the-set-a-of-polynomials-vanishing-at-0-and-integral-on-unit. -/
theorem toContinuousMap_X (a : ℤ_[p]ˣ) :
    Padic.mazurPolynomials.toContinuousMap ⟨X, (X_mem_and_one_not_mem (p := p)).1⟩ a = a := by
  apply PadicInt.ext
  exact eval_X

/-- Instance: the moments `zₖ = uᵏ` of the Dirac measure at a unit `u` satisfy the generalized
Kummer congruences for every `n` (`Σ aₖ uᵏ = h(u)`).
Catalogue: ht-def-generalized-kummer-congruences. -/
theorem generalizedKummerCongruences_unit_pow (u : ℤ_[p]ˣ) (n : ℕ) :
    Padic.GeneralizedKummerCongruences p n fun k => ((u : ℤ_[p]) : ℚ_[p]) ^ k := by
  intro h hh
  have := hh.2 u
  rwa [eval_eq_sum] at this

/-- Non-instance: the moments `zₖ = 0ᵏ` of the Dirac measure at `0` (a non-unit) fail the
generalized Kummer congruences for `n = 0`: on the Fermat quotient they give `-1/p`.
Catalogue: ht-def-generalized-kummer-congruences. -/
theorem not_generalizedKummerCongruences_zero_pow :
    ¬ Padic.GeneralizedKummerCongruences p 0 fun k => (0 : ℚ_[p]) ^ k := by
  intro hK
  have h : eval 0 (C (p : ℚ_[p])⁻¹ * (X ^ (p - 1) - 1)) ∈ PadicInt.subring p := by
    rw [eval_eq_sum]
    exact hK _ (fermatQuotient_mem p)
  have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  rw [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one, zero_pow hp1, zero_sub, mul_neg,
    mul_one] at h
  have h' : ‖-(p : ℚ_[p])⁻¹‖ ≤ 1 := h
  rw [norm_neg, norm_inv, Padic.norm_p, inv_inv] at h'
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  linarith

/-- Test (Example 9.8): the generalized Kummer congruences imply the classical ones: for
`m ≥ n`, `z_{m + jN(r)} ≡ z_m mod p^{r+1}` in `ℤ_p`.
Catalogue: ht-def-generalized-kummer-congruences. -/
theorem GeneralizedKummerCongruences.exists_sub_eq {n : ℕ} {z : ℕ → ℚ_[p]}
    (hz : Padic.GeneralizedKummerCongruences p n z) {m : ℕ} (hm : n ≤ m) (r j : ℕ) :
    ∃ y : ℤ_[p], z (m + j * Padic.kummerIndex p r) - z m = (p : ℚ_[p]) ^ (r + 1) * y := by
  have hq0 : (p : ℚ_[p]) ^ (r + 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hmem : monomial (m + j * Padic.kummerIndex p r) ((p : ℚ_[p]) ^ (r + 1))⁻¹ +
      monomial m (-((p : ℚ_[p]) ^ (r + 1))⁻¹) ∈ Padic.unitIntegralPolynomials p n := by
    refine ⟨fun k hk => ?_, fun c => ?_⟩
    · rw [coeff_add, coeff_monomial, coeff_monomial, if_neg (by omega), if_neg (by omega),
        add_zero]
    · obtain ⟨w, hw⟩ : (p : ℤ_[p]) ^ (r + 1) ∣
          (c : ℤ_[p]) ^ (m + j * Padic.kummerIndex p r) - (c : ℤ_[p]) ^ m := by
        have h1 := (pow_kummerIndex_sub_one_dvd c r).trans (sub_dvd_pow_sub_pow _ 1 j)
        rw [one_pow, ← pow_mul] at h1
        rw [pow_add (c : ℤ_[p]) m, mul_comm j, ← mul_sub_one]
        exact h1.mul_left _
      have hw' := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hw
      simp only [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_mul,
        PadicInt.coe_natCast] at hw'
      rw [eval_add, eval_monomial, eval_monomial, neg_mul, ← sub_eq_add_neg, ← mul_sub, hw',
        inv_mul_cancel_left₀ hq0]
      exact w.2
  have hsum := hz _ hmem
  rw [sum_add_index _ _ _ (fun i => zero_mul _) (fun i a b => add_mul _ _ _),
    sum_monomial_index _ (fun k a => a * z k) (zero_mul _),
    sum_monomial_index _ (fun k a => a * z k) (zero_mul _)] at hsum
  refine ⟨⟨_, hsum⟩, ?_⟩
  change _ = (p : ℚ_[p]) ^ (r + 1) * (((p : ℚ_[p]) ^ (r + 1))⁻¹ * _ +
    -((p : ℚ_[p]) ^ (r + 1))⁻¹ * _)
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_neg, mul_inv_cancel₀ hq0]
  ring

end MazurMeasureSanity
