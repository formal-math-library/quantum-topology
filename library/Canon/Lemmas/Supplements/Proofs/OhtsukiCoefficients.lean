import Canon.Lemmas.FurtherNotions.Proofs.OhtsukiInfinitelyManyPrimes

/-!
# The coefficients of the Ohtsuki series modulo primes

For a prime `p` and `ζ = exp(2πi/p)` the quantum `SO(3)` invariant of a rational homology sphere at
`p` is a polynomial in `ζ - 1`. Ohtsuki characterises his series by the congruence of its
coefficients, modulo `p` and up to a sign, to those of this polynomial, for infinitely many primes.
The congruences modulo powers of `ζ - 1` in `WRT.IsPerturbativePSUSeries` say the same: below the
degree `p - 1` a polynomial in `ζ - 1` determines its coefficients modulo `p`.

## Main statements

* `Supplements.OhtsukiCoefficients.isCongruentToPartialSum_iff_coeff`: a congruence to a partial
  sum, coefficient by coefficient.
* `Supplements.OhtsukiCoefficients.isPerturbativePSUSeries_iff_coeff`: the characterisation of the
  perturbative `PSU(n)` invariant by its coefficients modulo infinitely many primes.
-/

open scoped Manifold ContDiff
open Polynomial CyclotomicAdic

namespace Supplements.OhtsukiCoefficients

open WRT

variable {p k : ℕ} {ζ : ℂ} {x : PowerSeries ℚ}

/-- A `p`-integral number that is a multiple of `ζ - 1` in `ℤ_(p)[ζ]` is divisible by `p`. -/
theorem dvd_num_of_eq_mul [hp : Fact p.Prime] (hζ : IsPrimitiveRoot ζ p) {b : ℚ} {w : ℂ}
    (hw : w ∈ localAdjoin p ζ) (h : (b : ℂ) = (ζ - 1) * w) : (p : ℤ) ∣ b.num := by
  obtain ⟨d, hd, hc⟩ := hw
  refine ((Nat.prime_iff_prime_int.1 hp.out).dvd_or_dvd ?_).resolve_left hd
  refine natCast_dvd_of_eq_sub_one_mul hp.out one_ne_zero (by simpa using hζ)
    (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ b.den) hc) ?_
  have hb : (b.num : ℂ) = b * b.den := by exact_mod_cast b.mul_den_eq_num.symm
  push_cast
  rw [hb, h]
  ring

/-- A `p`-integral number that is divisible by `p` is a multiple of `(ζ - 1)^(p - 1)` in
`ℤ_(p)[ζ]`. -/
theorem exists_eq_pow_mul [hp : Fact p.Prime] (hζ : IsPrimitiveRoot ζ p) {b : ℚ}
    (hb : IsPIntegral p b) (h : (p : ℤ) ∣ b.num) :
    ∃ w ∈ localAdjoin p ζ, (b : ℂ) = (ζ - 1) ^ (p - 1) * w := by
  obtain ⟨u, hu, hpu⟩ := exists_natCast_eq_sub_one_pow_mul hζ
  obtain ⟨c, hc⟩ := h
  have hi : IsPIntegral p (b.den : ℚ)⁻¹ := isPIntegral_inv (by
    rw [Rat.num_natCast]
    exact_mod_cast hb)
  refine ⟨u * (((b.den : ℚ)⁻¹ * c : ℚ) : ℂ), mul_mem (adjoin_le_localAdjoin hu)
    (ratCast_mem (hi.mul (isPIntegral_intCast c))), ?_⟩
  have hb' : (b : ℂ) = (b.den : ℂ)⁻¹ * (b.num : ℂ) := by
    rw [eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast b.den_ne_zero), mul_comm]
    exact_mod_cast b.mul_den_eq_num
  rw [hb', hc]
  push_cast
  linear_combination (b.den : ℂ)⁻¹ * c * hpu

/-- If `∑_{i < k} bᵢ (ζ - 1)^i` is a multiple of `(ζ - 1)^k` in `ℤ_(p)[ζ]`, for `k < p` and
`p`-integral `bᵢ`, then the `bᵢ` are divisible by `p`. -/
theorem forall_dvd_of_sum_eq [hp : Fact p.Prime] (hζ : IsPrimitiveRoot ζ p) (hk : k < p)
    {b : ℕ → ℚ} (hb : ∀ i < k, IsPIntegral p (b i)) {y : ℂ} (hy : y ∈ localAdjoin p ζ)
    (h : ∑ i ∈ Finset.range k, (b i : ℂ) * (ζ - 1) ^ i = (ζ - 1) ^ k * y) :
    ∀ i < k, (p : ℤ) ∣ (b i).num := by
  induction k generalizing b y with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    have hz : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.out.one_lt)
    have hs : ∑ i ∈ Finset.range k, (b (i + 1) : ℂ) * (ζ - 1) ^ (i + 1) =
        (ζ - 1) * ∑ i ∈ Finset.range k, (b (i + 1) : ℂ) * (ζ - 1) ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_range_succ', hs, pow_zero, mul_one] at h
    have hmem : ∑ i ∈ Finset.range k, (b (i + 1) : ℂ) * (ζ - 1) ^ i ∈ localAdjoin p ζ :=
      sum_mem fun i hi => mul_mem (ratCast_mem (hb _ (Nat.succ_lt_succ (Finset.mem_range.1 hi))))
        (pow_mem self_sub_one_mem _)
    have h0 : (p : ℤ) ∣ (b 0).num :=
      dvd_num_of_eq_mul hζ (sub_mem (mul_mem (pow_mem self_sub_one_mem k) hy) hmem)
        (by linear_combination h)
    obtain ⟨w, hw, hbw⟩ := exists_eq_pow_mul hζ (hb 0 k.succ_pos) h0
    obtain ⟨l, rfl⟩ : ∃ l, p = k + l + 2 := ⟨p - k - 2, by omega⟩
    rintro (_ | i) hi
    · exact h0
    · refine ih (by omega) (b := fun i => b (i + 1)) (fun i hi => hb _ (Nat.succ_lt_succ hi))
        (y := y - (ζ - 1) ^ l * w) (sub_mem hy (mul_mem (pow_mem self_sub_one_mem l) hw))
        (mul_left_cancel₀ hz ?_) i (Nat.lt_of_succ_lt_succ hi)
      rw [show k + l + 2 - 1 = k + l + 1 by omega] at hbw
      linear_combination h - hbw

/-- The elements of `ℤ_(p)[ζ]` are the polynomials in `ζ - 1` with `p`-integral coefficients. -/
theorem exists_eq_aeval [hp : Fact p.Prime] {y : ℂ} (hy : y ∈ localAdjoin p ζ) :
    ∃ a : ℚ[X], (∀ i, IsPIntegral p (a.coeff i)) ∧ y = aeval (ζ - 1) a := by
  obtain ⟨d, hd, hc⟩ := hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
  obtain ⟨g, hg⟩ := hc
  have hd0 : (d : ℂ) ≠ 0 := by
    rintro h
    exact hd (by simp [Int.cast_eq_zero.1 h])
  refine ⟨C (d : ℚ)⁻¹ * (g.comp (X + 1)).map (Int.castRingHom ℚ), fun i => ?_, ?_⟩
  · rw [coeff_C_mul, coeff_map]
    exact (isPIntegral_inv (by rwa [Rat.num_intCast])).mul (isPIntegral_intCast _)
  · have h : aeval (ζ - 1) ((g.comp (X + 1)).map (Int.castRingHom ℚ)) = d * y := by
      rw [← hg, ← algebraMap_int_eq, aeval_map_algebraMap, aeval_comp]
      simp
    rw [map_mul, h, aeval_C]
    simp [hd0]

/-- The terms of degree below `k` of a polynomial in `ζ - 1`, and the rest. -/
theorem exists_aeval_eq_sum_add [hp : Fact p.Prime] {a : ℚ[X]}
    (ha : ∀ i, IsPIntegral p (a.coeff i)) (k : ℕ) :
    ∃ y ∈ localAdjoin p ζ, aeval (ζ - 1) a =
      ∑ i ∈ Finset.range k, ((a.coeff i : ℚ) : ℂ) * (ζ - 1) ^ i + (ζ - 1) ^ k * y := by
  refine ⟨∑ i ∈ Finset.range (a.natDegree + 1), ((a.coeff (k + i) : ℚ) : ℂ) * (ζ - 1) ^ i,
    sum_mem fun i _ => mul_mem (ratCast_mem (ha _)) (pow_mem self_sub_one_mem i), ?_⟩
  rw [aeval_eq_sum_range' (show a.natDegree < k + (a.natDegree + 1) by omega),
    Finset.sum_range_add, Finset.mul_sum]
  simp only [Rat.smul_def, pow_add]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)

/-- A polynomial in `ζ - 1` with `p`-integral coefficients is congruent to the partial sum
`∑_{i < k} xᵢ (ζ - 1)^i` modulo `(ζ - 1)^k`, for `k < p`, exactly when its coefficients below the
degree `k` are congruent to the `xᵢ` modulo `p`. -/
theorem isCongruentToPartialSum_iff_coeff (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p) (hk : k < p)
    {a : ℚ[X]} (ha : ∀ i, ¬ p ∣ (a.coeff i).den) :
    IsCongruentToPartialSum p ζ (aeval (ζ - 1) a) x k ↔
      ∀ i < k, ¬ p ∣ (PowerSeries.coeff i x).den ∧
        (p : ℤ) ∣ (a.coeff i - PowerSeries.coeff i x).num := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy, hay⟩ := exists_aeval_eq_sum_add (ζ := ζ) ha k
  have hsum : ∑ i ∈ Finset.range k, ((a.coeff i - PowerSeries.coeff i x : ℚ) : ℂ) * (ζ - 1) ^ i =
      ∑ i ∈ Finset.range k, ((a.coeff i : ℚ) : ℂ) * (ζ - 1) ^ i -
        ∑ i ∈ Finset.range k, ((PowerSeries.coeff i x : ℚ) : ℂ) * (ζ - 1) ^ i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  constructor
  · rintro ⟨hx, m, hm, c, hc, he⟩
    have hm0 : (m : ℂ) ≠ 0 := by
      rintro h
      exact hm (by simp [Int.cast_eq_zero.1 h])
    have hw : c / m ∈ localAdjoin p ζ := ⟨m, hm, by rwa [mul_div_cancel₀ _ hm0]⟩
    have h := forall_dvd_of_sum_eq hζ hk (b := fun i => a.coeff i - PowerSeries.coeff i x)
      (fun i hi => IsPIntegral.sub (ha i) (hx i hi)) (sub_mem hw hy) (by
        rw [hsum]
        rw [hay] at he
        field_simp
        linear_combination he)
    exact fun i hi => ⟨hx i hi, h i hi⟩
  · intro h
    choose! w hw hbw using fun i (hi : i < k) =>
      exists_eq_pow_mul hζ (IsPIntegral.sub (ha i) (h i hi).1) (h i hi).2
    refine IsCongr.exists_congruence ⟨fun i hi => (h i hi).1,
      ∑ i ∈ Finset.range k, (ζ - 1) ^ (p - 1 - k + i) * w i + y,
      add_mem (sum_mem fun i hi => mul_mem (pow_mem self_sub_one_mem _)
        (hw i (Finset.mem_range.1 hi))) hy, ?_⟩
    rw [partialSum, hay, mul_add, Finset.mul_sum, add_sub_right_comm, ← hsum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
    rw [hbw i (Finset.mem_range.1 hi), show p - 1 = k + (p - 1 - k) by omega]
    simp only [pow_add, Nat.add_sub_cancel_left]
    ring

/-- The number `t` is a polynomial in `ζ - 1` with rational coefficients whose denominators are
prime to `p`, and up to the degree `k` these coefficients are congruent modulo `p` to those of the
series `x`. -/
def HasCoefficientsModulo (p : ℕ) (ζ t : ℂ) (x : PowerSeries ℚ) (k : ℕ) : Prop :=
  ∃ a : ℚ[X], (∀ i, ¬ p ∣ (a.coeff i).den) ∧ t = aeval (ζ - 1) a ∧
    ∀ i ≤ k, ¬ p ∣ (PowerSeries.coeff i x).den ∧
      (p : ℤ) ∣ (a.coeff i - PowerSeries.coeff i x).num

/-- The congruence modulo `(ζ - 1)^(k + 1)` is the congruence of the coefficients up to the degree
`k` modulo `p`. -/
theorem isCongruentToPartialSum_iff (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p) (hk : k + 1 < p)
    {t : ℂ} : IsCongruentToPartialSum p ζ t x (k + 1) ↔ HasCoefficientsModulo p ζ t x k := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun h => ?_, fun ⟨a, ha, hta, h⟩ => ?_⟩
  · obtain ⟨hx, m, hm, c, hc, he⟩ := id h
    have hm0 : (m : ℂ) ≠ 0 := by
      rintro h
      exact hm (by simp [Int.cast_eq_zero.1 h])
    have ht : t ∈ localAdjoin p ζ := IsCongr.mem (F := x) (N := k + 1) ⟨hx, c / m,
      ⟨m, hm, by rwa [mul_div_cancel₀ _ hm0]⟩, by
        rw [partialSum]
        field_simp
        linear_combination he⟩
    obtain ⟨a, ha, rfl⟩ := exists_eq_aeval ht
    exact ⟨a, ha, rfl, fun i hi =>
      (isCongruentToPartialSum_iff_coeff hp hζ hk ha).1 h i (Nat.lt_succ_of_le hi)⟩
  · subst hta
    exact (isCongruentToPartialSum_iff_coeff hp hζ hk ha).2 fun i hi => h i (Nat.le_of_lt_succ hi)

/-- **The perturbative `PSU(n)` invariant by its coefficients.** The series `∑ λᵢ (q - 1)^i` is the
perturbative `PSU(n)` invariant of a rational homology sphere `M` exactly when for every `k` there
are infinitely many primes `p` such that the quantum `PSU(n)` invariant of `M` at `p`, multiplied by
the sign `(h/p)^(n - 1)` for `h = |H₁(M; ℤ)|`, is a polynomial in `ζ - 1` whose coefficients are
congruent to `λ₀, …, λ_k` modulo `p`. -/
theorem isPerturbativePSUSeries_iff_coeff {n : ℕ} (hn : 2 ≤ n)
    {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    IsPerturbativePSUSeries n M.carrier M.orientation x ↔
      ∀ k, {p : ℕ | p.Prime ∧ Odd p ∧ ∃ t : ℂ,
        (∀ s, IsPSUValue n p M.carrier M.orientation s ↔ s = t) ∧
          HasCoefficientsModulo p (Complex.exp (2 * Real.pi * Complex.I / p))
            ((jacobiSym (Manifold3.firstHomologyOrder M.carrier) p : ℂ) ^ (n - 1) * t)
            x k}.Infinite := by
  rw [FurtherNotions.isPerturbativePSUSeries_iff_forall_infinite hn hM]
  have key (k : ℕ) {p : ℕ} (hp : p.Prime) (hk : k + 1 < p) (t : ℂ) :=
    isCongruentToPartialSum_iff (x := x) (t := t) hp (Complex.isPrimitiveRoot_exp p hp.ne_zero) hk
  refine forall_congr' fun k => ⟨fun h => ?_, fun h => ?_⟩ <;>
    refine Set.infinite_of_forall_exists_gt fun N => ?_ <;>
    obtain ⟨p, ⟨hp, ho, t, ht, hc⟩, hN⟩ := h.exists_gt (max N (k + 1))
  · exact ⟨p, ⟨hp, ho, t, ht, (key k hp (by omega) _).1 hc⟩, by omega⟩
  · exact ⟨p, ⟨hp, ho, t, ht, (key k hp (by omega) _).2 hc⟩, by omega⟩

end Supplements.OhtsukiCoefficients
