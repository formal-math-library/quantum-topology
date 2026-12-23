/-
Roots of unity are congruent to binomial series.
-/
import Canon.Published3.WRT.OhtsukiCongruence
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Congruences at a root of unity of prime order

For a prime `p`, a root of unity `ζ ≠ 1` of order `p` and a rational number `r` whose denominator is
prime to `p`, the power of `ζ` with exponent `r` modulo `p` is congruent to the series `q ^ r` in
`q - 1` modulo every power of `ζ - 1`.

## Main statement

* `Published3.Links.OhtsukiCongruence.pow_congruent`: powers of `ζ` and binomial series.
-/

open PowerSeries Finset

namespace Published3.Links.OhtsukiCongruence

section Polynomial

/-- The value of an integral polynomial at `ζ - 1` lies in `ℤ[ζ]`. -/
theorem aeval_mem (f : Polynomial ℤ) (ζ : ℂ) :
    Polynomial.aeval (ζ - 1) f ∈ Algebra.adjoin ℤ {ζ} := by
  have h : ζ - 1 ∈ Algebra.adjoin ℤ {ζ} := sub_mem (Algebra.subset_adjoin rfl) (one_mem _)
  simpa using (Polynomial.aeval (⟨ζ - 1, h⟩ : Algebra.adjoin ℤ {ζ}) f).2

/-- The value of an integral polynomial at `ζ - 1` differs from the sum of its first `N` terms by a
multiple of `(ζ - 1) ^ N` in `ℤ[ζ]`. -/
theorem exists_aeval_sub_eq (f : Polynomial ℤ) (N : ℕ) (ζ : ℂ) :
    ∃ c ∈ Algebra.adjoin ℤ {ζ}, Polynomial.aeval (ζ - 1) f -
      ∑ n ∈ range N, (f.coeff n : ℂ) * (ζ - 1) ^ n = (ζ - 1) ^ N * c := by
  induction N generalizing f with
  | zero => exact ⟨_, aeval_mem f ζ, by simp⟩
  | succ N ih =>
    obtain ⟨c, hc, h⟩ := ih f.divX
    refine ⟨c, hc, ?_⟩
    have hf : Polynomial.aeval (ζ - 1) f =
        (ζ - 1) * Polynomial.aeval (ζ - 1) f.divX + f.coeff 0 := by
      conv_lhs => rw [← f.X_mul_divX_add]
      simp
    rw [sum_range_succ', pow_succ', mul_assoc, ← h, hf, mul_sub, mul_sum]
    simp only [Polynomial.coeff_divX, pow_succ']
    simp [mul_left_comm]

/-- The prime `p` is a multiple of `ζ - 1` in `ℤ[ζ]`. -/
theorem exists_prime_eq {p : ℕ} {ζ : ℂ} (h : ζ ^ p = 1) (h1 : ζ ≠ 1) :
    ∃ d ∈ Algebra.adjoin ℤ {ζ}, (p : ℂ) = (ζ - 1) * d := by
  obtain ⟨c, hc, hf⟩ := exists_aeval_sub_eq (∑ j ∈ range p, (1 + Polynomial.X) ^ j) 1 ζ
  have h0 : ∑ j ∈ range p, ζ ^ j = 0 := by
    rw [geom_sum_eq h1, h, sub_self, zero_div]
  refine ⟨-c, neg_mem hc, ?_⟩
  simp only [map_sum, map_pow, map_add, map_one, Polynomial.aeval_X, add_sub_cancel, h0, range_one,
    sum_singleton, Polynomial.finsetSum_coeff, Polynomial.coeff_one_add_X_pow, pow_zero, pow_one,
    Nat.choose_zero_right] at hf
  simp only [Nat.cast_one, sum_const, card_range, nsmul_eq_mul, mul_one, zero_sub] at hf
  rw [mul_neg, ← hf]
  simp

end Polynomial

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- A rational number of `p`-adic norm at most one has a denominator prime to `p`. -/
theorem coprime_den {r : ℚ} (h : ‖(r : ℚ_[p])‖ ≤ 1) : r.den.Coprime p := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Fact.out]
  simpa [Nat.Prime.coprime_iff_not_dvd Fact.out] using
    PadicInt.isUnit_iff.1 (PadicInt.isUnit_den r h)

/-- A rational number of `p`-adic norm at most `p ^ (-N)` is `p ^ N` times a fraction whose
denominator is prime to `p`. -/
theorem exists_eq_of_norm_le {r : ℚ} {N : ℕ} (h : ‖(r : ℚ_[p])‖ ≤ (p : ℝ) ^ (-N : ℤ)) :
    ∃ a : ℤ, ∃ m : ℕ, m.Coprime p ∧ r = p ^ N * (a / m) := by
  have hp : p.Prime := Fact.out
  have h2 : ‖((r / p ^ N : ℚ) : ℚ_[p])‖ ≤ 1 := by
    push_cast
    rw [norm_div, norm_pow, Padic.norm_p,
      div_le_one (pow_pos (inv_pos.2 (Nat.cast_pos.2 hp.pos)) N)]
    simpa using h
  refine ⟨(r / p ^ N).num, _, coprime_den h2, ?_⟩
  rw [Rat.num_div_den, mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))]

/-- The binomial coefficients of a `p`-adic integer that is a rational number. -/
theorem coe_choose {r : ℚ} {s : ℤ_[p]} (hs : (s : ℚ_[p]) = r) (n : ℕ) :
    ((Ring.choose s n : ℤ_[p]) : ℚ_[p]) = ((Ring.choose r n : ℚ) : ℚ_[p]) := by
  refine (Ring.map_choose PadicInt.Coe.ringHom s n).trans ?_
  rw [show PadicInt.Coe.ringHom s = (r : ℚ_[p]) from hs]
  exact (Ring.map_choose (Rat.castHom ℚ_[p]) r n).symm

/-- A rational number whose denominator is prime to `p` can be replaced by a natural number, up to
multiples of `p ^ N` in the first `N` binomial coefficients. -/
theorem exists_nat {r : ℚ} {s : ℤ_[p]} (hs : (s : ℚ_[p]) = r) (N : ℕ) :
    ∃ M : ℕ, (r.den * M : ℤ) ≡ r.num [ZMOD p] ∧
      ∀ n < N, ‖((M.choose n - Ring.choose r n : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-N : ℤ) := by
  have hp : p.Prime := Fact.out
  have hev : ∀ᶠ x : ℤ_[p] in nhds s, ‖x - s‖ < 1 ∧ ∀ n ∈ range N,
      ‖Ring.choose x n - Ring.choose s n‖ < (p : ℝ) ^ (-N : ℤ) := by
    refine Filter.Eventually.and ?_ ((Filter.eventually_all_finset _).2 fun n _ => ?_)
    · filter_upwards [Metric.ball_mem_nhds s one_pos] with x hx
      rwa [Metric.mem_ball, dist_eq_norm] at hx
    · filter_upwards [((PadicInt.continuous_choose n).tendsto s).eventually
        (Metric.ball_mem_nhds _ (zpow_pos (Nat.cast_pos.2 hp.pos) (-N : ℤ)))] with x hx
      rwa [← dist_eq_norm]
  obtain ⟨_, ⟨M, rfl⟩, h1, h2⟩ := PadicInt.denseRange_natCast.inter_nhds_nonempty hev
  refine ⟨M, (Int.modEq_iff_dvd.2 ?_).symm, fun n hn => ?_⟩
  · have h3 : ((r.den * M - r.num : ℤ) : ℚ_[p]) = r.den * ((M - s : ℤ_[p]) : ℚ_[p]) := by
      rw [PadicInt.coe_sub, hs, PadicInt.coe_natCast, mul_sub]
      push_cast
      congr 1
      exact_mod_cast (Rat.den_mul_eq_num r).symm
    rw [← Padic.norm_intCast_lt_one_iff, h3, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mod_cast Padic.norm_int_le_one r.den)).trans_lt h1
  · have h3 := (h2 n (mem_range.2 hn)).le
    rw [Ring.choose_natCast, PadicInt.norm_def, PadicInt.coe_sub, coe_choose hs,
      PadicInt.coe_natCast] at h3
    push_cast
    exact h3

end Padic

/-- The sum of two multiples of `(ζ - 1) ^ N` in `ℤ_(p)[ζ]`. -/
theorem exists_add {p N : ℕ} (hp : p.Prime) {ζ y z : ℂ}
    (hy : ∃ c ∈ Algebra.adjoin ℤ {ζ}, ∃ m : ℕ, m.Coprime p ∧ y = (ζ - 1) ^ N * (c / m))
    (hz : ∃ c ∈ Algebra.adjoin ℤ {ζ}, ∃ m : ℕ, m.Coprime p ∧ z = (ζ - 1) ^ N * (c / m)) :
    ∃ c ∈ Algebra.adjoin ℤ {ζ}, ∃ m : ℕ, m.Coprime p ∧ y + z = (ζ - 1) ^ N * (c / m) := by
  obtain ⟨c, hc, m, hm, rfl⟩ := hy
  obtain ⟨d, hd, n, hn, rfl⟩ := hz
  have h0 : ∀ {l : ℕ}, l.Coprime p → (l : ℂ) ≠ 0 := fun {l} h h0 => by
    rw [Nat.cast_eq_zero.1 h0, Nat.coprime_zero_left] at h
    exact hp.one_lt.ne' h
  refine ⟨c * n + m * d, add_mem (mul_mem hc (natCast_mem _ n)) (mul_mem (natCast_mem _ m) hd),
    m * n, hm.mul_left hn, ?_⟩
  rw [Nat.cast_mul, ← div_add_div _ _ (h0 hm) (h0 hn), mul_add]

/-- A sum of multiples of `(ζ - 1) ^ N` in `ℤ_(p)[ζ]`. -/
theorem exists_sum {p N : ℕ} (hp : p.Prime) {ζ : ℂ} (s : Finset ℕ) (y : ℕ → ℂ)
    (hy : ∀ i ∈ s, ∃ c ∈ Algebra.adjoin ℤ {ζ}, ∃ m : ℕ, m.Coprime p ∧
      y i = (ζ - 1) ^ N * (c / m)) :
    ∃ c ∈ Algebra.adjoin ℤ {ζ}, ∃ m : ℕ, m.Coprime p ∧ ∑ i ∈ s, y i = (ζ - 1) ^ N * (c / m) :=
  Finset.sum_induction y (fun z => ∃ c ∈ Algebra.adjoin ℤ {ζ}, ∃ m : ℕ, m.Coprime p ∧
    z = (ζ - 1) ^ N * (c / m)) (fun _ _ => exists_add hp)
    ⟨0, zero_mem _, 1, Nat.coprime_one_left p, by simp⟩ hy

/-- **Powers of `q` with rational exponents.** Let `ζ ≠ 1` be a root of unity of prime order `p`,
and let `r` be a rational number whose denominator is prime to `p`. If `k` is equal to `r` modulo
`p`, then `ζ ^ k` is congruent to the binomial series `q ^ r` modulo every power of `ζ - 1`. -/
theorem pow_congruent {p : ℕ} [Fact p.Prime] {ζ : ℂ} (h : ζ ^ p = 1) (h1 : ζ ≠ 1) {r : ℚ}
    (hr : r.den.Coprime p) {k : ℕ} (hk : (r.den * k : ℤ) ≡ r.num [ZMOD p]) (N : ℕ) :
    IsOhtsukiCongruent p N ζ (binomialSeries ℚ r) (ζ ^ k) := by
  have hp : p.Prime := Fact.out
  obtain ⟨s, hs⟩ : ∃ s : ℤ_[p], (s : ℚ_[p]) = r := ⟨⟨r, Padic.norm_rat_le_one
    ((Nat.Prime.coprime_iff_not_dvd hp).1 hr.symm)⟩, rfl⟩
  refine ⟨fun n _ => ?_, ?_⟩
  · rw [binomialSeries_coeff, smul_eq_mul, mul_one]
    exact coprime_den (coe_choose hs n ▸ (Ring.choose s n).2)
  obtain ⟨M, hM, hMn⟩ := exists_nat hs N
  obtain ⟨d, hd, hpd⟩ := exists_prime_eq h h1
  obtain ⟨c, hc, hcM⟩ := exists_aeval_sub_eq ((1 + Polynomial.X) ^ M) N ζ
  have hkM : ζ ^ k = ζ ^ M := by
    have h2 := Int.modEq_iff_dvd.1 (hk.trans hM.symm)
    rw [← mul_sub] at h2
    have h3 := Int.modEq_iff_dvd.2 ((Nat.isCoprime_iff_coprime.2 hr).symm.dvd_of_dvd_mul_left h2)
    rw [pow_eq_pow_mod k h, pow_eq_pow_mod M h, (Int.natCast_modEq_iff.1 h3 : k % p = M % p)]
  have hz : ζ - 1 ∈ Algebra.adjoin ℤ {ζ} := sub_mem (Algebra.subset_adjoin rfl) (one_mem _)
  have h2 := exists_sum (N := N) hp (ζ := ζ) (range N)
    (fun n => ((M.choose n - Ring.choose r n : ℚ) : ℂ) * (ζ - 1) ^ n) fun n hn => by
      obtain ⟨a, m, hm, ha⟩ := exists_eq_of_norm_le (hMn n (mem_range.1 hn))
      refine ⟨d ^ N * ((a : ℂ) * (ζ - 1) ^ n), ?_, m, hm, ?_⟩
      · exact mul_mem (pow_mem hd N) (mul_mem (intCast_mem (Algebra.adjoin ℤ {ζ}) a) (pow_mem hz n))
      · have ha' : ((M.choose n - Ring.choose r n : ℚ) : ℂ) = (p : ℂ) ^ N * (a / m) := by
          rw [ha]
          push_cast
          rfl
        rw [ha', hpd, mul_pow]
        ring
  obtain ⟨e, he, m, hm, h3⟩ :=
    exists_add hp ⟨c, hc, 1, Nat.coprime_one_left p, by simpa using hcM⟩ h2
  refine ⟨e, he, m, hm, h3 ▸ ?_⟩
  simp [hkM, Polynomial.coeff_one_add_X_pow, sub_mul]

end Published3.Links.OhtsukiCongruence
