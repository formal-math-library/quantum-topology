import Mathlib

/-!
# Algebraic integers that are units modulo almost every prime

Elementary divisibility facts in the ring of algebraic integers of `ℂ`, used for the Cauchy
theorem of modular categories: a nonzero algebraic integer that is invertible modulo every
prime not dividing `N` divides a power of `N`.
-/

namespace ModularData

open Polynomial

/-- The value of an integer polynomial at an algebraic integer is an algebraic integer. -/
theorem isIntegral_aeval {a : ℂ} (ha : IsIntegral ℤ a) (q : ℤ[X]) : IsIntegral ℤ (aeval a q) :=
  (Algebra.adjoin_le (S := integralClosure ℤ ℂ) (Set.singleton_subset_iff.mpr ha))
    (aeval_mem_adjoin_singleton ℤ a)

/-- A nonzero algebraic integer divides a nonzero rational integer in the ring of algebraic
integers: the constant coefficient of its minimal polynomial. -/
theorem exists_pos_isIntegral_natCast_div {a : ℂ} (ha : IsIntegral ℤ a) (ha0 : a ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : ℂ) / a) := by
  have hc : (minpoly ℤ a).coeff 0 ≠ 0 := by
    have h1 := minpoly.coeff_zero_ne_zero (A := ℚ) ha.tower_top ha0
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha, coeff_map] at h1
    exact fun h => h1 (by rw [h, map_zero])
  refine ⟨((minpoly ℤ a).coeff 0).natAbs, Int.natAbs_pos.mpr hc, ?_⟩
  have h1 := congrArg (aeval a) (divX_mul_X_add (minpoly ℤ a))
  rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C] at h1
  have h3 : algebraMap ℤ ℂ ((minpoly ℤ a).coeff 0) = (((minpoly ℤ a).coeff 0 : ℤ) : ℂ) := rfl
  rw [h3] at h1
  have h2 : (((minpoly ℤ a).coeff 0 : ℤ) : ℂ) / a = -aeval a (divX (minpoly ℤ a)) := by
    rw [div_eq_iff ha0]
    linear_combination h1
  have h4 : IsIntegral ℤ ((((minpoly ℤ a).coeff 0 : ℤ) : ℂ) / a) := by
    rw [h2]
    exact (isIntegral_aeval ha _).neg
  rw [Nat.cast_natAbs]
  rcases abs_choice ((minpoly ℤ a).coeff 0) with h | h
  · rw [h]
    exact h4
  · rw [h, Int.cast_neg, neg_div]
    exact h4.neg

/-- Stripping a prime: if `a` divides the rational integer `n` and is invertible modulo the
prime `p`, which divides `n`, then `a` divides `n / p`. -/
theorem isIntegral_natCast_div_of_mul_prime {a b : ℂ} {p n : ℕ} (hp : p ≠ 0)
    (hb : IsIntegral ℤ b) (hab : IsIntegral ℤ ((a * b - 1) / (p : ℂ)))
    (hn : IsIntegral ℤ (((p * n : ℕ) : ℂ) / a)) : IsIntegral ℤ ((n : ℂ) / a) := by
  by_cases ha0 : a = 0
  · rw [ha0, div_zero]
    exact isIntegral_zero
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h1 : (n : ℂ) / a = (n : ℂ) * b - ((p * n : ℕ) : ℂ) / a * ((a * b - 1) / (p : ℂ)) := by
    push_cast
    field_simp
    ring
  rw [h1]
  exact ((isIntegral_algebraMap (R := ℤ) (x := (n : ℤ))).mul hb |>.sub (hn.mul hab) :)

/-- **Units modulo almost all primes divide a power.** A nonzero algebraic integer `a` that is
invertible modulo every prime not dividing `N`, in the ring of algebraic integers, divides a
power of `N` there. -/
theorem exists_isIntegral_natCast_pow_div {a : ℂ} (ha : IsIntegral ℤ a) (ha0 : a ≠ 0) {N : ℕ}
    (h : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ∃ b : ℂ, IsIntegral ℤ b ∧ IsIntegral ℤ ((a * b - 1) / (p : ℂ))) :
    ∃ e : ℕ, IsIntegral ℤ ((N : ℂ) ^ e / a) := by
  obtain ⟨n, hn, hna⟩ := exists_pos_isIntegral_natCast_div ha ha0
  have key : ∀ n : ℕ, 0 < n → ∀ j : ℕ, IsIntegral ℤ ((((N ^ j * n : ℕ) : ℂ)) / a) →
      ∃ e : ℕ, IsIntegral ℤ ((N : ℂ) ^ e / a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn j hj
      rcases Nat.lt_or_ge 1 n with h1 | h1
      · have hp := Nat.minFac_prime (by omega : n ≠ 1)
        obtain ⟨n', hn'⟩ := Nat.minFac_dvd n
        have hn'pos : 0 < n' := by
          rcases Nat.eq_zero_or_pos n' with h0 | h0
          · rw [h0, Nat.mul_zero] at hn'
            omega
          · exact h0
        have hlt : n' < n := by
          have h2 := hp.two_le
          nlinarith
        by_cases hpN : n.minFac ∣ N
        · obtain ⟨N', hN'⟩ := hpN
          refine ih n' hlt hn'pos (j + 1) ?_
          have h3 : (((N ^ (j + 1) * n' : ℕ) : ℂ)) / a =
              (N' : ℂ) * ((((N ^ j * n : ℕ) : ℂ)) / a) := by
            have h4 : N ^ (j + 1) * n' = N' * (N ^ j * n) := by
              have e1 : N ^ j * N = N ^ j * (n.minFac * N') := congrArg (N ^ j * ·) hN'
              have e2 : N ^ j * n = N ^ j * (n.minFac * n') := congrArg (N ^ j * ·) hn'
              rw [pow_succ, e1, e2]
              ring
            rw [h4]
            push_cast
            ring
          rw [h3]
          exact (isIntegral_algebraMap (R := ℤ) (x := (N' : ℤ))).mul hj
        · obtain ⟨b, hb, hab⟩ := h _ hp hpN
          refine ih n' hlt hn'pos j ?_
          refine isIntegral_natCast_div_of_mul_prime hp.ne_zero hb hab ?_
          have h4 : n.minFac * (N ^ j * n') = N ^ j * n := by
            have e2 : N ^ j * n = N ^ j * (n.minFac * n') := congrArg (N ^ j * ·) hn'
            rw [e2]
            ring
          rw [h4]
          exact hj
      · have h2 : n = 1 := by omega
        subst h2
        refine ⟨j, ?_⟩
        have h3 : (N : ℂ) ^ j / a = (((N ^ j * 1 : ℕ) : ℂ)) / a := by
          push_cast
          ring
        rw [h3]
        exact hj
  refine key n hn 0 ?_
  have h3 : (((N ^ 0 * n : ℕ) : ℂ)) / a = (n : ℂ) / a := by
    push_cast
    ring
  rw [h3]
  exact hna

/-- A prime `p` is the product of the numbers `1 - μ` over the primitive `p`-th roots of unity
`μ`. -/
theorem natCast_prime_eq_prod_one_sub {p : ℕ} (hp : p.Prime) :
    (p : ℂ) = ∏ μ ∈ primitiveRoots p ℂ, (1 - μ) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := Polynomial.eval_one_cyclotomic_prime (R := ℂ) (p := p)
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots
    (Complex.isPrimitiveRoot_exp p hp.ne_zero), Polynomial.eval_prod] at h2
  rw [← h2]
  refine Finset.prod_congr rfl fun μ _ => ?_
  simp

/-- For a primitive `p`-th root of unity `ζ`, with `p` prime, the prime `p` is `1 - ζ` times an
algebraic integer. -/
theorem isIntegral_prime_div_one_sub {p : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) : IsIntegral ℤ ((p : ℂ) / (1 - ζ)) := by
  have hζ1 : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.one_lt).symm
  have hmem : ζ ∈ primitiveRoots p ℂ := (mem_primitiveRoots hp.pos).mpr hζ
  rw [natCast_prime_eq_prod_one_sub hp, ← Finset.mul_prod_erase _ _ hmem,
    mul_div_cancel_left₀ _ hζ1]
  refine IsIntegral.prod _ fun μ hμ => ?_
  exact isIntegral_one.sub
    (((mem_primitiveRoots hp.pos).mp (Finset.mem_of_mem_erase hμ)).isIntegral hp.pos)

/-- For a primitive `p`-th root of unity `ζ`, with `p` prime, the number `(1 - ζ) ^ (p - 1)`
is `p` times an algebraic integer. -/
theorem isIntegral_one_sub_pow_div_prime {p : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) : IsIntegral ℤ ((1 - ζ) ^ (p - 1) / (p : ℂ)) := by
  have h1 := natCast_prime_eq_prod_one_sub hp
  have hcard : (primitiveRoots p ℂ).card = p - 1 := by
    rw [Complex.card_primitiveRoots, Nat.totient_prime hp]
  rw [h1, ← hcard, ← Finset.prod_const, ← Finset.prod_div_distrib]
  refine IsIntegral.prod _ fun μ hμ => ?_
  have hμ' : IsPrimitiveRoot μ p := (mem_primitiveRoots hp.pos).mp hμ
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i, -, rfl⟩ := hμ'.eq_pow_of_pow_eq_one hζ.pow_eq_one
  have hμ1 : (1 : ℂ) - μ ≠ 0 := sub_ne_zero.mpr (hμ'.ne_one hp.one_lt).symm
  have h3 : (1 - μ ^ i) / (1 - μ) = ∑ j ∈ Finset.range i, μ ^ j := by
    rw [div_eq_iff hμ1]
    exact (geom_sum_mul_neg μ i).symm
  rw [h3]
  exact IsIntegral.sum _ fun j _ => (hμ'.isIntegral hp.pos).pow j

/-- **Invertibility modulo a prime from a cycle of integral quotients.** Let `a 0, a 1, …` be
nonzero complex numbers with `a (m + 1) = a 0`, `a 0` an algebraic integer and all the quotients
`a (i + 1) / a i` algebraic integers, and let `ζ` be a primitive `p`-th root of unity for a
prime `p`. If `a 1 / a 0` is congruent to `a 0 ^ (p - 1)` modulo `1 - ζ`, then `a 0` is
invertible modulo `p`: some algebraic integer `b` has `a 0 * b - 1` divisible by `p`. -/
theorem exists_isIntegral_mul_sub_one_div_prime {p : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {m : ℕ} (a : ℕ → ℂ) (ha : IsIntegral ℤ (a 0))
    (ha0 : ∀ i, a i ≠ 0) (hm : a (m + 1) = a 0) (hE : ∀ i, IsIntegral ℤ (a (i + 1) / a i))
    (hcong : IsIntegral ℤ ((a 1 / a 0 - a 0 ^ (p - 1)) / (1 - ζ))) :
    ∃ b : ℂ, IsIntegral ℤ b ∧ IsIntegral ℤ ((a 0 * b - 1) / (p : ℂ)) := by
  have hprod : ∀ n : ℕ, ∏ i ∈ Finset.range n, a (i + 1) / a i = a n / a 0 := by
    intro n
    induction n with
    | zero => rw [Finset.prod_range_zero, div_self (ha0 0)]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have := ha0 n
      have := ha0 0
      field_simp
  have hF : IsIntegral ℤ (a 0 / a 1) := by
    have h1 := hprod (m + 1)
    rw [hm, div_self (ha0 0), Finset.prod_range_succ'] at h1
    have h2 : a 0 / a 1 = ∏ i ∈ Finset.range m, a (i + 1 + 1) / a (i + 1) := by
      have := ha0 1
      have := ha0 0
      rw [← mul_one (a 0 / a 1), ← h1]
      field_simp
    rw [h2]
    exact IsIntegral.prod _ fun i _ => hE (i + 1)
  have hζ1 : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.one_lt).symm
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  set w : ℂ := (a 1 / a 0 - a 0 ^ (p - 1)) / (1 - ζ) with hw
  set x : ℂ := (1 - ζ) * (w * (a 0 / a 1)) with hx
  have hx1 : 1 - x = a 0 * (a 0 ^ q * (a 0 / a 1)) := by
    have := ha0 1
    have := ha0 0
    have hp1 : p - 1 = q + 1 := by omega
    rw [hx, hw, hp1]
    field_simp
    ring
  refine ⟨a 0 ^ q * (a 0 / a 1) * ∑ j ∈ Finset.range (p - 1), x ^ j,
    ((ha.pow q).mul hF).mul (IsIntegral.sum _ fun j _ => ?_), ?_⟩
  · exact (((isIntegral_one.sub (hζ.isIntegral hp.pos)).mul (hcong.mul hF)).pow j :)
  · have h1 : a 0 * (a 0 ^ q * (a 0 / a 1) * ∑ j ∈ Finset.range (p - 1), x ^ j) - 1 =
        -x ^ (p - 1) := by
      rw [← mul_assoc, ← hx1, mul_comm, geom_sum_mul_neg]
      ring
    have h2 : -x ^ (p - 1) / (p : ℂ) =
        -((1 - ζ) ^ (p - 1) / (p : ℂ)) * (w * (a 0 / a 1)) ^ (p - 1) := by
      rw [hx, mul_pow]
      ring
    rw [h1, h2]
    exact ((isIntegral_one_sub_pow_div_prime hp hζ).neg.mul ((hcong.mul hF).pow _) :)

end ModularData
