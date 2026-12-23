/-
Rational sequences determined by congruences at roots of unity of large prime order.
-/
import Canon.Lemmas.HabiroRing.AdicValue
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp

/-!
# Congruences in `ℤ_(p)[ζ]` modulo powers of `ζ - 1`

The Ohtsuki series of a rational homology sphere has rational coefficients, and is tied to the
quantum invariants by congruences in `ℤ_(p)[ζ]`, `ζ` a root of unity of prime order `p`, modulo
powers of `ζ - 1`. A congruence `x ≡ 0 mod (ζ - 1)^n` in that ring is written out as: some integer
multiple `d x`, with `p ∤ d`, is `(ζ - 1)^n` times an element of `ℤ[ζ]`.

* `exists_congruence_of_le`: a congruence for a long partial sum gives those for the shorter
  ones, when the coefficients left out are `p`-integral;
* `ratSeq_ext`: two rational sequences congruent to common numbers for arbitrarily large primes,
  in every degree, are equal.
-/

namespace CyclotomicAdic

/-- A congruence modulo `(ζ - 1)^N` for the `N`-th partial sum of a rational sequence gives the
one modulo `(ζ - 1)^n` for the `n`-th, `n ≤ N`, if the coefficients of the indices in `[n, N)`
have denominators prime to `p`. -/
theorem exists_congruence_of_le {p : ℕ} (hp : p.Prime) {ζ t : ℂ} (a : ℕ → ℚ) {n N : ℕ}
    (hnN : n ≤ N) (ha : ∀ k, n ≤ k → k < N → ¬ p ∣ (a k).den)
    (h : ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∃ c ∈ Algebra.adjoin ℤ {ζ},
      (d : ℂ) * (t - ∑ k ∈ Finset.range N, (a k : ℂ) * (ζ - 1) ^ k) = (ζ - 1) ^ N * c) :
    ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∃ c ∈ Algebra.adjoin ℤ {ζ},
      (d : ℂ) * (t - ∑ k ∈ Finset.range n, (a k : ℂ) * (ζ - 1) ^ k) = (ζ - 1) ^ n * c := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hz : ζ - 1 ∈ Algebra.adjoin ℤ {ζ} :=
    Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) (one_mem _)
  induction N, hnN using Nat.le_induction with
  | base => exact h
  | succ N hN ih =>
    obtain ⟨d, hd, c, hc, hdc⟩ := h
    refine ih (fun k hk hkN => ha k hk (Nat.lt_succ_of_lt hkN))
      ⟨d * (a N).den, hp'.not_dvd_mul hd (by exact_mod_cast ha N hN (Nat.lt_succ_self N)),
        ((a N).den : ℤ) • ((ζ - 1) * c) + (d * (a N).num) • 1,
        Subalgebra.add_mem _ (Subalgebra.zsmul_mem _ (Subalgebra.mul_mem _ hz hc) _)
          (Subalgebra.zsmul_mem _ (one_mem _) _), ?_⟩
    have hcast : ((a N : ℚ) : ℂ) * ((a N).den : ℂ) = ((a N).num : ℂ) := by
      exact_mod_cast (a N).mul_den_eq_num
    rw [Finset.sum_range_succ] at hdc
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_one]
    linear_combination ((a N).den : ℂ) * hdc + (d : ℂ) * (ζ - 1) ^ N * hcast

/-- Two rational sequences are equal when, for every `n`, there are arbitrarily large primes `p`
with a root of unity `ζ` of order `p` and a number `t` to which the partial sums up to the index
`n` of both sequences, taken at `ζ - 1`, are congruent modulo `(ζ - 1)^(n + 1)` in `ℤ_(p)[ζ]`. -/
theorem ratSeq_ext {a b : ℕ → ℚ}
    (h : ∀ n N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ ∃ ζ t : ℂ, IsPrimitiveRoot ζ p ∧
      (∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∃ c ∈ Algebra.adjoin ℤ {ζ},
        (d : ℂ) * (t - ∑ k ∈ Finset.range (n + 1), (a k : ℂ) * (ζ - 1) ^ k) =
          (ζ - 1) ^ (n + 1) * c) ∧
      ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ ∃ c ∈ Algebra.adjoin ℤ {ζ},
        (d : ℂ) * (t - ∑ k ∈ Finset.range (n + 1), (b k : ℂ) * (ζ - 1) ^ k) =
          (ζ - 1) ^ (n + 1) * c) :
    a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    set q : ℚ := a n - b n with hq
    obtain ⟨p, hNp, hp, ζ, t, hζ, ⟨d₁, hd₁, c₁, hc₁, h₁⟩, d₂, hd₂, c₂, hc₂, h₂⟩ := h n q.num.natAbs
    have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.one_lt)
    have hsum : ∑ k ∈ Finset.range n, (a k : ℂ) * (ζ - 1) ^ k =
        ∑ k ∈ Finset.range n, (b k : ℂ) * (ζ - 1) ^ k :=
      Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
    rw [Finset.sum_range_succ] at h₁ h₂
    have hcast : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by exact_mod_cast q.mul_den_eq_num
    have hqc : (q : ℂ) = (a n : ℂ) - (b n : ℂ) := by rw [hq]; push_cast; rfl
    have key : ((d₁ * d₂ * q.num : ℤ) : ℂ) =
        (ζ - 1) * ((q.den : ℤ) • (d₁ • c₂ - d₂ • c₁)) := by
      refine mul_left_cancel₀ (pow_ne_zero n hζ1) ?_
      simp only [zsmul_eq_mul, Int.cast_natCast]
      push_cast
      rw [← hcast, hqc]
      linear_combination ((d₁ : ℂ) * (q.den : ℂ)) * h₂ - ((d₂ : ℂ) * (q.den : ℂ)) * h₁
        - ((d₁ : ℂ) * (d₂ : ℂ) * (q.den : ℂ)) * hsum
    have hdvd : (p : ℤ) ∣ d₁ * d₂ * q.num :=
      natCast_dvd_of_eq_sub_one_mul hp one_ne_zero (by simpa using hζ)
        (Subalgebra.zsmul_mem _ (Subalgebra.sub_mem _ (Subalgebra.zsmul_mem _ hc₂ _)
          (Subalgebra.zsmul_mem _ hc₁ _)) _) key
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have hnum : q.num = 0 := Int.eq_zero_of_abs_lt_dvd
      ((hp'.dvd_or_dvd hdvd).resolve_left (hp'.not_dvd_mul hd₁ hd₂)) (by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hNp)
    exact sub_eq_zero.mp (Rat.num_eq_zero.mp hnum)

/-- A form of `ratSeq_ext` with the source's range: two rational sequences are equal when, for
all large primes `p`, their coefficients of index at most `(p - 3) / 2` are `p`-integral and both
partial sums to that index are congruent to one number modulo `(ζ - 1)^((p - 1) / 2)`. -/
theorem ratSeq_ext_of_half {a b : ℕ → ℚ} {P : ℕ}
    (h : ∀ p : ℕ, P < p → p.Prime → ∃ ζ t : ℂ, IsPrimitiveRoot ζ p ∧
      ((∀ k < (p - 1) / 2, ¬ p ∣ (a k).den) ∧ ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧
        ∃ c ∈ Algebra.adjoin ℤ {ζ},
          (d : ℂ) * (t - ∑ k ∈ Finset.range ((p - 1) / 2), (a k : ℂ) * (ζ - 1) ^ k) =
            (ζ - 1) ^ ((p - 1) / 2) * c) ∧
      (∀ k < (p - 1) / 2, ¬ p ∣ (b k).den) ∧ ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧
        ∃ c ∈ Algebra.adjoin ℤ {ζ},
          (d : ℂ) * (t - ∑ k ∈ Finset.range ((p - 1) / 2), (b k : ℂ) * (ζ - 1) ^ k) =
            (ζ - 1) ^ ((p - 1) / 2) * c) :
    a = b := by
  refine ratSeq_ext fun n N => ?_
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (max P N) (2 * n + 3) + 1)
  obtain ⟨ζ, t, hζ, ⟨hai, ha⟩, hbi, hb⟩ := h p (by omega) hp
  exact ⟨p, by omega, hp, ζ, t, hζ,
    exists_congruence_of_le hp a (by omega) (fun k _ hk => hai k hk) ha,
    exists_congruence_of_le hp b (by omega) (fun k _ hk => hbi k hk) hb⟩

end CyclotomicAdic
