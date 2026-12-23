import Canon.NumberTheory.SmoothNumbers.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Simproc.Factors

open Filter Real

namespace SmoothNumbersSanity

/-- Agreement with the sources' prose: `m` is `y`-smooth iff every prime divisor of `m` is at
most `y` (for `m = 0`, which every prime divides, this fails).
Catalogue: nt-def-smooth-number. -/
theorem isSmooth_iff_forall_prime_dvd (y : ℝ) (m : ℕ) :
    Nat.IsSmooth y m ↔ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) ≤ y := by
  rw [Nat.IsSmooth, Nat.mem_smoothNumbers']
  refine forall_congr' fun p => forall_congr' fun hp => imp_congr_right fun _ => ?_
  rw [Nat.lt_add_one_iff]
  exact Nat.le_floor_iff' hp.ne_zero

/-- `1` is `y`-smooth for every real `y` (it has no prime divisors).
Catalogue: nt-def-smooth-number. -/
theorem isSmooth_one (y : ℝ) : Nat.IsSmooth y 1 := by
  rw [Nat.IsSmooth, Nat.mem_smoothNumbers']
  intro p hp h
  exact (hp.ne_one (Nat.dvd_one.mp h)).elim

/-- A prime `q` is `y`-smooth exactly when `q ≤ y`.
Catalogue: nt-def-smooth-number. -/
theorem isSmooth_prime_iff {q : ℕ} (hq : q.Prime) (y : ℝ) : Nat.IsSmooth y q ↔ (q : ℝ) ≤ y := by
  rw [Nat.IsSmooth, Nat.mem_smoothNumbers']
  constructor
  · intro h
    exact (Nat.le_floor_iff' hq.ne_zero).1 (Nat.lt_add_one_iff.1 (h q hq dvd_rfl))
  · intro h p hp hpq
    rw [(Nat.prime_dvd_prime_iff_eq hp hq).1 hpq]
    exact Nat.lt_add_one_iff.2 ((Nat.le_floor_iff' hq.ne_zero).2 h)

/-- Non-instance: `0` is not `y`-smooth for any `y` (smooth numbers are positive integers).
Catalogue: nt-def-smooth-number. -/
theorem not_isSmooth_zero (y : ℝ) : ¬Nat.IsSmooth y 0 :=
  fun h => Nat.ne_zero_of_mem_smoothNumbers h rfl

/-- `Ψ(2, 8) = 4`: the `2`-smooth integers up to `8` are `1, 2, 4, 8` (the endpoints `y = 2` and
`x = 8` both count).
Catalogue: nt-not-de-bruijn-s-psi-function. -/
theorem deBruijnPsi_two_eight : Nat.deBruijnPsi 2 8 = 4 := by
  simp only [Nat.deBruijnPsi, Nat.floor_ofNat]
  decide +kernel

/-- `Ψ(5/2, 10) = 4`: a non-integral bound counts the primes below it, here `1, 2, 4, 8`.
Catalogue: nt-not-de-bruijn-s-psi-function. -/
theorem deBruijnPsi_five_halves_ten : Nat.deBruijnPsi (5 / 2) 10 = 4 := by
  have h : ⌊(5 / 2 : ℝ)⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  simp only [Nat.deBruijnPsi, Nat.floor_ofNat, h]
  decide +kernel

/-- `Ψ(3, 10) = 7`: the `3`-smooth integers up to `10` are `1, 2, 3, 4, 6, 8, 9`.
Catalogue: nt-not-de-bruijn-s-psi-function. -/
theorem deBruijnPsi_three_ten : Nat.deBruijnPsi 3 10 = 7 := by
  simp only [Nat.deBruijnPsi, Nat.floor_ofNat]
  decide +kernel

/-- Degenerate case `y ≥ x`: every integer in `{1, …, 10}` is `10`-smooth, so `Ψ(10, 10) = 10`.
Catalogue: nt-not-de-bruijn-s-psi-function. -/
theorem deBruijnPsi_ten_ten : Nat.deBruijnPsi 10 10 = 10 := by
  simp only [Nat.deBruijnPsi, Nat.floor_ofNat]
  decide +kernel

/-- The prime factors of `12 = 2² · 3`. -/
theorem primeFactors_twelve : Nat.primeFactors 12 = {2, 3} := by
  simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]

/-- The prime factors of `60 = 2² · 3 · 5`. -/
theorem primeFactors_sixty : Nat.primeFactors 60 = {2, 3, 5} := by
  simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]

/-- The exponents of `2` in `12` and of `2` and `3` in `60`. -/
theorem factorization_twelve_sixty :
    Nat.factorization 12 2 = 2 ∧ Nat.factorization 60 2 = 2 ∧ Nat.factorization 60 3 = 1 := by
  have h12 : Nat.factorization 12 = Nat.factorization (2 ^ 2) + Nat.factorization 3 := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]
    exact Nat.factorization_mul (by norm_num) (by norm_num)
  have h60 : Nat.factorization 60 = Nat.factorization (2 ^ 2 * 3) + Nat.factorization 5 := by
    rw [show (60 : ℕ) = 2 ^ 2 * 3 * 5 by norm_num]
    exact Nat.factorization_mul (by norm_num) (by norm_num)
  rw [h12, h60, Nat.factorization_mul (a := 2 ^ 2) (b := 3) (by norm_num) (by norm_num),
    Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization, (by norm_num : Nat.Prime 5).factorization]
  simp

/-- `Q_13(2) = 4`: `13 − 1 = 2² · 3`, and the prime power `2²` is taken with its multiplicity.
Catalogue: nt-not-qp-y-product-of-small-prime-power-factors-of-p-1. -/
theorem smoothPart_two_thirteen : Nat.smoothPart 2 (13 - 1) = 4 := by
  show Nat.smoothPart 2 12 = 4
  norm_num [Nat.smoothPart, primeFactors_twelve, Finset.filter_insert, Finset.filter_singleton,
    factorization_twelve_sixty.1]

/-- `Q_61(3) = 12`: `61 − 1 = 2² · 3 · 5` and the prime powers with prime `≤ 3` are `2²` and `3`.
Catalogue: nt-not-qp-y-product-of-small-prime-power-factors-of-p-1. -/
theorem smoothPart_three_sixtyOne : Nat.smoothPart 3 (61 - 1) = 12 := by
  show Nat.smoothPart 3 60 = 12
  norm_num [Nat.smoothPart, primeFactors_sixty, Finset.filter_insert, Finset.filter_singleton,
    factorization_twelve_sixty.2.1, factorization_twelve_sixty.2.2]

/-- `Q_p(y)` divides `p − 1`; in general the `y`-smooth part of `n` divides `n`.
Catalogue: nt-not-qp-y-product-of-small-prime-power-factors-of-p-1. -/
theorem smoothPart_dvd (y : ℝ) (n : ℕ) : Nat.smoothPart y n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · calc Nat.smoothPart y n ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/-- Degenerate case `y < 2`: no prime is `≤ y`, so the `y`-smooth part of every `n` is `1`.
Catalogue: nt-not-qp-y-product-of-small-prime-power-factors-of-p-1. -/
theorem smoothPart_of_lt_two (n : ℕ) {y : ℝ} (hy : y < 2) :
    Nat.smoothPart y n = 1 := by
  refine Finset.prod_eq_one fun q hq => ?_
  obtain ⟨hq, hqy⟩ := Finset.mem_filter.1 hq
  have h2 : (2 : ℝ) ≤ q := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
  exact absurd (hqy.trans_lt hy) (not_lt.2 h2)

/-- `Q′_13(2) = 2`: the prime `2` is taken once, although `2² ∣ 12`.
Catalogue: nt-not-q-p-y-product-of-small-prime-factors-of-p-1-without-multipli. -/
theorem smoothRadical_two_thirteen : Nat.smoothRadical 2 (13 - 1) = 2 := by
  show Nat.smoothRadical 2 12 = 2
  norm_num [Nat.smoothRadical, primeFactors_twelve, Finset.filter_insert, Finset.filter_singleton]

/-- `Q′_61(3) = 6`: the primes `≤ 3` dividing `60` are `2` and `3`.
Catalogue: nt-not-q-p-y-product-of-small-prime-factors-of-p-1-without-multipli. -/
theorem smoothRadical_three_sixtyOne : Nat.smoothRadical 3 (61 - 1) = 6 := by
  show Nat.smoothRadical 3 60 = 6
  norm_num [Nat.smoothRadical, primeFactors_sixty, Finset.filter_insert, Finset.filter_singleton]

/-- Shoup's remark `Q′_p(y) ∣ Q_p(y)`, for every `n` in place of `p − 1`.
Catalogue: nt-not-q-p-y-product-of-small-prime-factors-of-p-1-without-multipli. -/
theorem smoothRadical_dvd_smoothPart (y : ℝ) (n : ℕ) :
    Nat.smoothRadical y n ∣ Nat.smoothPart y n := by
  refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.1 (Finset.mem_filter.1 hq).1
  exact dvd_pow_self q (hp.factorization_pos_of_dvd hn hd).ne'

/-- Degenerate case `n = 0`: Mathlib's `primeFactors 0` is empty, so `Nat.smoothRadical y 0 = 1`.
Catalogue: nt-not-q-p-y-product-of-small-prime-factors-of-p-1-without-multipli. -/
theorem smoothRadical_zero (y : ℝ) : Nat.smoothRadical y 0 = 1 := by
  simp only [Nat.smoothRadical, Nat.primeFactors_zero, Finset.filter_empty,
    Finset.prod_empty]

/-- `P(12) = 3`.
Catalogue: nt-not-greatest-prime-divisor-p-m. -/
theorem greatestPrimeFactor_twelve : Nat.greatestPrimeFactor 12 = 3 := by
  rw [Nat.greatestPrimeFactor, primeFactors_twelve]
  decide

/-- Degenerate case: `P(1) = 1`.
Catalogue: nt-not-greatest-prime-divisor-p-m. -/
theorem greatestPrimeFactor_one : Nat.greatestPrimeFactor 1 = 1 := by
  simp [Nat.greatestPrimeFactor]

/-- For `m ≥ 2`, `P(m)` is a prime dividing `m`, and no prime divisor of `m` exceeds it.
Catalogue: nt-not-greatest-prime-divisor-p-m. -/
theorem greatestPrimeFactor_prime_dvd {m : ℕ} (hm : 2 ≤ m) :
    (Nat.greatestPrimeFactor m).Prime ∧ Nat.greatestPrimeFactor m ∣ m ∧
      ∀ p : ℕ, p.Prime → p ∣ m → p ≤ Nat.greatestPrimeFactor m := by
  obtain ⟨q, hq, hsup⟩ := Finset.exists_mem_eq_sup _ (Nat.nonempty_primeFactors.2 hm) id
  obtain ⟨hqp, hqd, hm0⟩ := Nat.mem_primeFactors.1 hq
  have hP : Nat.greatestPrimeFactor m = q := by
    simp only [Nat.greatestPrimeFactor, hsup, id_eq]
    exact max_eq_right hqp.one_le
  refine ⟨hP ▸ hqp, hP ▸ hqd, fun p hp hpd => ?_⟩
  rw [hP, ← id_eq q, ← hsup]
  exact Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpd, hm0⟩)

/-- Every positive `m` is `P(m)`-smooth (for `m = 1` by the convention `P(1) = 1`).
Catalogue: nt-not-greatest-prime-divisor-p-m. -/
theorem isSmooth_greatestPrimeFactor {m : ℕ} (hm : m ≠ 0) :
    Nat.IsSmooth (Nat.greatestPrimeFactor m) m := by
  rw [isSmooth_iff_forall_prime_dvd]
  intro p hp hpd
  have h : p ≤ Nat.greatestPrimeFactor m :=
    (Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpd, hm⟩)).trans (le_max_right _ _)
  exact_mod_cast h

/-- `L(e^{e⁴}) = e^{2e²}`: here `log x = e⁴`, `log log x = 4`, and `√(4e⁴) = 2e²`.
Catalogue: nt-not-l-notation-subexponential-complexity-function. -/
theorem subexponentialL_exp_exp_four : subexponentialL (exp (exp 4)) = exp (2 * exp 2) := by
  have h2 : exp 2 ^ 2 = exp 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h : exp 4 * 4 = (2 * exp 2) ^ 2 := by
    rw [mul_pow, h2]
    ring
  rw [subexponentialL, Real.log_exp, Real.log_exp, h, Real.sqrt_sq (by positivity)]

/-- Degenerate case `1 ≤ x ≤ e`: the radicand `log x · log log x` is `≤ 0`, `Real.sqrt` truncates
it to `0`, and `L(x) = 1`.
Catalogue: nt-not-l-notation-subexponential-complexity-function. -/
theorem subexponentialL_eq_one {x : ℝ} (h1 : 1 ≤ x) (he : x ≤ exp 1) :
    subexponentialL x = 1 := by
  have hl0 : 0 ≤ log x := log_nonneg h1
  have hl1 : log x ≤ 1 := by
    rw [← log_exp 1]; exact log_le_log (by linarith) he
  have hll : log (log x) ≤ 0 := log_nonpos hl0 hl1
  rw [subexponentialL,
    sqrt_eq_zero'.2 (mul_nonpos_of_nonneg_of_nonpos hl0 hll), exp_zero]

/-- `L(x)` grows faster than every power of `log x`: for each `k`, eventually
`(log x)^k ≤ L(x)`.
Catalogue: nt-not-l-notation-subexponential-complexity-function. -/
theorem eventually_log_pow_le_subexponentialL (k : ℕ) :
    ∀ᶠ x in atTop, log x ^ k ≤ subexponentialL x := by
  have hc : (0 : ℝ) < 1 / ((k : ℝ) ^ 2 + 1) := by positivity
  have h1 := Real.isLittleO_log_id_atTop.bound hc
  filter_upwards [Real.tendsto_log_atTop.eventually (h1.and (eventually_ge_atTop 1))]
    with x ⟨hb, hu⟩
  have hu0 : 0 < log x := by linarith
  have hv : 0 ≤ log (log x) := Real.log_nonneg hu
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hv, abs_of_pos hu0] at hb
  have hb' : ((k : ℝ) ^ 2 + 1) * log (log x) ≤ log x := by
    have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2 + 1)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  have key : (k : ℝ) * log (log x) ≤ √(log x * log (log x)) := by
    rw [Real.le_sqrt (mul_nonneg (Nat.cast_nonneg k) hv) (mul_nonneg hu0.le hv)]
    nlinarith [mul_le_mul_of_nonneg_right hb' hv, sq_nonneg (log (log x))]
  calc log x ^ k = exp (k * log (log x)) := by rw [Real.exp_nat_mul, Real.exp_log hu0]
    _ ≤ exp (√(log x * log (log x))) := Real.exp_le_exp.2 key
    _ = subexponentialL x := rfl

/-- `L(x)` grows slower than every positive power of `x`: for each `ε > 0`, eventually
`L(x) ≤ x^ε`.
Catalogue: nt-not-l-notation-subexponential-complexity-function. -/
theorem eventually_subexponentialL_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, subexponentialL x ≤ x ^ ε := by
  have h1 := Real.isLittleO_log_id_atTop.bound (pow_pos hε 2)
  filter_upwards [Real.tendsto_log_atTop.eventually (h1.and (eventually_ge_atTop 1)),
    eventually_gt_atTop 0] with x ⟨hb, hu⟩ hx
  have hu0 : 0 < log x := by linarith
  have hv : 0 ≤ log (log x) := Real.log_nonneg hu
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hv, abs_of_pos hu0] at hb
  have key : √(log x * log (log x)) ≤ ε * log x := by
    rw [Real.sqrt_le_left (mul_pos hε hu0).le]
    nlinarith [mul_le_mul_of_nonneg_left hb hu0.le]
  rw [Real.rpow_def_of_pos hx, mul_comm (log x) ε]
  exact Real.exp_le_exp.2 key

end SmoothNumbersSanity
