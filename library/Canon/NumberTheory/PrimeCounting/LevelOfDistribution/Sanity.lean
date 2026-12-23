import Canon.NumberTheory.PrimeCounting.LevelOfDistribution

open Asymptotics Filter

namespace Real

/-- Modulo `1` every prime is in the class, so `π(x; 1, a) = π(x)`. -/
theorem primeCountingAP_modulus_one (x : ℝ) (a : ℤ) : primeCountingAP x 1 a = primeCounting x := by
  unfold primeCountingAP primeCounting
  rw [Finset.filter_true_of_mem fun p _ => by simp [Int.modEq_one],
    Nat.primesLE_card_eq_primeCounting]

/-- For a residue `0 ≤ b < q` and `x < q`, the only prime that can be `≡ b (mod q)` and `≤ x` is
`b` itself. -/
theorem primeCountingAP_natCast_of_lt {x : ℝ} {q b : ℕ} (hxq : ⌊x⌋₊ < q) (hb : b < q) :
    primeCountingAP x q b = if b ∈ Nat.primesLE ⌊x⌋₊ then 1 else 0 := by
  unfold primeCountingAP
  rw [Finset.filter_congr (q := fun p : ℕ => p = b) ?_, Finset.filter_eq']
  · split_ifs <;> simp
  · intro p hp
    rw [Nat.mem_primesLE] at hp
    rw [Int.natCast_modEq_iff]
    constructor
    · intro h
      have h' : p % q = b % q := h
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at h'
    · rintro rfl
      rfl

/-- `π(10) = 4`. -/
theorem primeCounting_ten : primeCounting 10 = 4 := by
  simp only [primeCounting, Nat.floor_ofNat]
  rw [← Nat.primesLE_card_eq_primeCounting]
  decide

/-- `π(10; 2, 1) = 3` (`3, 5, 7`), `π(10; 3, 1) = 1` (`7`), `π(10; 3, 2) = 2` (`2, 5`). -/
theorem primeCountingAP_ten_values :
    primeCountingAP 10 2 1 = 3 ∧ primeCountingAP 10 3 1 = 1 ∧ primeCountingAP 10 3 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [primeCountingAP, Nat.floor_ofNat] <;> decide

/-- For odd `q > x ≥ 2` the maximum over the residues coprime to `q` is at least `1/2`: the class
of `1` contains no prime `≤ x` and the class of `2` contains exactly one, so with
`r = π(x)/φ(q)` the maximum is at least `max(|0 - r|, |1 - r|) ≥ 1/2`. -/
theorem one_half_le_sup_of_odd {x : ℝ} (hx : 2 ≤ x) {q : ℕ} (hq : Odd q) (hxq : ⌊x⌋₊ < q) :
    (1 / 2 : ℝ) ≤ ((((Finset.range q).filter fun a : ℕ => a.Coprime q).sup fun a : ℕ =>
      nnabs ((primeCountingAP x q a : ℝ) - (primeCounting x : ℝ) / (q.totient : ℝ)) : NNReal) :
        ℝ) := by
  have h2x : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  set r : ℝ := (primeCounting x : ℝ) / (q.totient : ℝ)
  have hmem1 : 1 ∈ (Finset.range q).filter fun a : ℕ => a.Coprime q :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.coprime_one_left q⟩
  have hmem2 : 2 ∈ (Finset.range q).filter fun a : ℕ => a.Coprime q :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.coprime_two_left.2 hq⟩
  have hAP1 : primeCountingAP x q 1 = 0 := by
    have := primeCountingAP_natCast_of_lt (b := 1) hxq (by omega)
    rw [Nat.cast_one, if_neg (fun h => Nat.not_prime_one (Nat.mem_primesLE.1 h).2)] at this
    exact this
  have hAP2 : primeCountingAP x q 2 = 1 := by
    have := primeCountingAP_natCast_of_lt (b := 2) hxq (by omega)
    rw [Nat.cast_ofNat, if_pos (Nat.mem_primesLE.2 ⟨h2x, Nat.prime_two⟩)] at this
    exact this
  have le1 := NNReal.coe_le_coe.2
    (Finset.le_sup (f := fun a : ℕ => nnabs ((primeCountingAP x q a : ℝ) - r)) hmem1)
  have le2 := NNReal.coe_le_coe.2
    (Finset.le_sup (f := fun a : ℕ => nnabs ((primeCountingAP x q a : ℝ) - r)) hmem2)
  simp only [Nat.cast_one, Nat.cast_ofNat, hAP1, hAP2, coe_nnabs, Nat.cast_zero, zero_sub,
    abs_neg] at le1 le2
  have h := abs_add_le r (1 - r)
  rw [add_sub_cancel, abs_one] at h
  linarith

/-- At `x = 10`, `Q = 3` the error sum is `0 + 1 + 1 = 2`: the term `q = 1` vanishes,
`q = 2` gives `|π(10; 2, 1) - 4| = |3 - 4|`, and `q = 3` gives
`max(|1 - 4/2|, |2 - 4/2|) = 1`.
Catalogue: nt-def-level-of-distribution-of-the-primes. -/
theorem primeCountingAPErrorSum_ten_three : primeCountingAPErrorSum 10 3 = 2 := by
  have hI : Finset.Icc 1 ⌊(3 : ℝ)⌋₊ = {1, 2, 3} := by rw [Nat.floor_ofNat]; decide
  have h1 : (Finset.range 1).filter (fun a : ℕ => a.Coprime 1) = {0} := by decide
  have h2 : (Finset.range 2).filter (fun a : ℕ => a.Coprime 2) = {1} := by decide
  have h3 : (Finset.range 3).filter (fun a : ℕ => a.Coprime 3) = {1, 2} := by decide
  obtain ⟨v21, v31, v32⟩ := primeCountingAP_ten_values
  unfold primeCountingAPErrorSum
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h1,
    h2, h3]
  simp only [Finset.sup_singleton, Finset.sup_insert, Nat.cast_one, Nat.cast_ofNat,
    primeCountingAP_modulus_one, primeCounting_ten, v21, v31, v32, Nat.totient_one,
    Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three, NNReal.coe_max,
    coe_nnabs]
  norm_num [max_def]

/-- Degenerate case: the term `q = 1` is `|π(x; 1, 0) - π(x)/φ(1)| = 0`, so the error sum up to
`Q = 1` vanishes for every `x`.
Catalogue: nt-def-level-of-distribution-of-the-primes. -/
theorem primeCountingAPErrorSum_one (x : ℝ) : primeCountingAPErrorSum x 1 = 0 := by
  have h0 : (Finset.range 1).filter (fun a : ℕ => a.Coprime 1) = {0} := by decide
  simp only [primeCountingAPErrorSum, Nat.floor_one, Finset.Icc_self, Finset.sum_singleton, h0,
    Finset.sup_singleton, primeCountingAP_modulus_one, Nat.totient_one,
    Nat.cast_one, div_one, sub_self, map_zero, NNReal.coe_zero]

/-- Below `Q = 2` only the term `q = 1` can occur, so the error sum vanishes.
Catalogue: nt-def-level-of-distribution-of-the-primes. -/
theorem primeCountingAPErrorSum_of_lt_two (x Q : ℝ) (hQ : Q < 2) :
    primeCountingAPErrorSum x Q = 0 := by
  have hfl : ⌊Q⌋₊ < 2 := (Nat.floor_lt' two_ne_zero).2 (by exact_mod_cast hQ)
  rcases (by omega : ⌊Q⌋₊ = 0 ∨ ⌊Q⌋₊ = 1) with h0 | h1
  · simp [primeCountingAPErrorSum, h0]
  · rw [← primeCountingAPErrorSum_one x]
    unfold primeCountingAPErrorSum
    rw [h1, Nat.floor_one]

/-- The error sum is non-negative.
Catalogue: nt-def-level-of-distribution-of-the-primes. -/
theorem primeCountingAPErrorSum_nonneg (x Q : ℝ) : 0 ≤ primeCountingAPErrorSum x Q :=
  Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _

/-- The error sum is monotone in the cutoff `Q` (a sum of non-negative terms over more `q`).
Catalogue: nt-def-level-of-distribution-of-the-primes. -/
theorem primeCountingAPErrorSum_mono (x : ℝ) {Q Q' : ℝ} (h : Q' ≤ Q) :
    primeCountingAPErrorSum x Q' ≤ primeCountingAPErrorSum x Q :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono h))
    fun _ _ _ => NNReal.coe_nonneg _

/-- Characterisation (growth): for `x ≥ 2` the error sum up to `Q` is at least half the number of
odd `q = 2k + 1` with `⌊x⌋ ≤ k < ⌊Q⌋/2`, since each such term is at least `1/2`.
Catalogue: nt-def-level-of-distribution-of-the-primes. -/
theorem primeCountingAPErrorSum_ge {x : ℝ} (hx : 2 ≤ x) (Q : ℝ) :
    ((⌊Q⌋₊ / 2 - ⌊x⌋₊ : ℕ) : ℝ) / 2 ≤ primeCountingAPErrorSum x Q := by
  unfold primeCountingAPErrorSum
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (s := (Finset.Ico ⌊x⌋₊ (⌊Q⌋₊ / 2)).image fun k : ℕ => 2 * k + 1) ?_
    fun _ _ _ => NNReal.coe_nonneg _)
  · rw [Finset.sum_image fun a _ b _ h => by
      have h' : 2 * a + 1 = 2 * b + 1 := h
      omega]
    refine le_trans ?_ (Finset.sum_le_sum fun k hk =>
      one_half_le_sup_of_odd hx (odd_two_mul_add_one k) ?_)
    · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      linarith
    · rw [Finset.mem_Ico] at hk
      omega
  · intro q hq
    simp only [Finset.mem_image, Finset.mem_Ico] at hq
    obtain ⟨k, ⟨_, hk⟩, rfl⟩ := hq
    rw [Finset.mem_Icc]
    omega

end Real

/-- Degenerate case: for `θ ≤ 0` and `x ≥ 1` the cutoff `x^θ` is at most `1`, so the error sum
vanishes and the primes have level of distribution `θ`.
Catalogue: nt-def-level-of-distribution-of-the-primes. -/
theorem primesHaveLevelOfDistribution_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) :
    PrimesHaveLevelOfDistribution θ := by
  intro A _
  refine (isBigO_zero (fun x : ℝ => x / Real.log x ^ A) atTop).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (Real.primeCountingAPErrorSum_of_lt_two x _
    ((Real.rpow_le_one_of_one_le_of_nonpos hx hθ).trans_lt one_lt_two)).symm

/-- Non-instance: the primes do NOT have level of distribution `2`. Each odd `q ∈ (x, x²]`
contributes at least `1/2`, so the sum is `≥ (x² - 2x - 1)/4`, which is not `O(x / log x)`.
Catalogue: nt-def-level-of-distribution-of-the-primes. -/
theorem not_primesHaveLevelOfDistribution_two : ¬ PrimesHaveLevelOfDistribution 2 := by
  intro h
  obtain ⟨c, hc⟩ := (h 1 one_pos).bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hc
  obtain ⟨n, hn⟩ := exists_nat_ge (max N (max (4 * |c| + 3) (Real.exp 1)))
  have hnN : N ≤ (n : ℝ) := le_trans (le_max_left _ _) hn
  have hnc : 4 * |c| + 3 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hne : Real.exp 1 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn3 : (3 : ℝ) ≤ n := by linarith [abs_nonneg c]
  have hn3' : 3 ≤ n := by exact_mod_cast hn3
  have hlog : 1 ≤ Real.log n := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hne
  have hg : ‖(n : ℝ) / Real.log n ^ (1 : ℝ)‖ ≤ n := by
    rw [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) hlog
  have hE : Real.primeCountingAPErrorSum n ((n : ℝ) ^ (2 : ℝ)) ≤ |c| * n :=
    calc Real.primeCountingAPErrorSum n ((n : ℝ) ^ (2 : ℝ))
        ≤ ‖Real.primeCountingAPErrorSum n ((n : ℝ) ^ (2 : ℝ))‖ := Real.le_norm_self _
      _ ≤ c * ‖(n : ℝ) / Real.log n ^ (1 : ℝ)‖ := hN n hnN
      _ ≤ |c| * ‖(n : ℝ) / Real.log n ^ (1 : ℝ)‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _)
      _ ≤ |c| * n := mul_le_mul_of_nonneg_left hg (abs_nonneg c)
  have hlow := Real.primeCountingAPErrorSum_ge (x := (n : ℝ)) (by linarith) ((n : ℝ) ^ (2 : ℝ))
  have hfl : ⌊(n : ℝ) ^ (2 : ℝ)⌋₊ = n ^ 2 := by
    rw [Real.rpow_two, ← Nat.cast_pow, Nat.floor_natCast]
  rw [hfl, Nat.floor_natCast] at hlow
  have hnat : n ^ 2 ≤ 2 * (n ^ 2 / 2 - n) + 2 * n + 1 := by
    have h2 : 2 * n ≤ n ^ 2 := by nlinarith
    generalize n ^ 2 = s at h2 ⊢
    omega
  have hreal : (n : ℝ) ^ 2 ≤ 2 * ((n ^ 2 / 2 - n : ℕ) : ℝ) + 2 * n + 1 := by exact_mod_cast hnat
  nlinarith [mul_le_mul_of_nonneg_right hnc (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- Characterisation: level of distribution is downward closed in `θ`.
Catalogue: nt-def-level-of-distribution-of-the-primes. -/
theorem PrimesHaveLevelOfDistribution.mono {θ θ' : ℝ} (hθ : θ' ≤ θ)
    (h : PrimesHaveLevelOfDistribution θ) : PrimesHaveLevelOfDistribution θ' := by
  intro A hA
  refine IsBigO.trans ?_ (h A hA)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  show ‖Real.primeCountingAPErrorSum x (x ^ θ')‖ ≤ 1 * ‖Real.primeCountingAPErrorSum x (x ^ θ)‖
  rw [Real.norm_of_nonneg (Real.primeCountingAPErrorSum_nonneg _ _),
    Real.norm_of_nonneg (Real.primeCountingAPErrorSum_nonneg _ _), one_mul]
  exact Real.primeCountingAPErrorSum_mono x (Real.rpow_le_rpow_of_exponent_le hx hθ)

/-- Characterisation: the conjecture is equivalent to Maynard's formulation, which asks for
level of distribution `θ` only for `0 < θ < 1` (his standing assumption `θ > 0`); the values
`θ ≤ 0` hold anyway.
Catalogue: nt-def-elliott-halberstam-hypothesis. -/
theorem elliottHalberstamConjecture_iff_pos :
    ElliottHalberstamConjecture ↔ ∀ θ : ℝ, 0 < θ → θ < 1 → PrimesHaveLevelOfDistribution θ := by
  refine ⟨fun h θ _ hθ => h θ hθ, fun h θ hθ => ?_⟩
  rcases le_or_gt θ 0 with h0 | h0
  · exact primesHaveLevelOfDistribution_of_nonpos h0
  · exact h θ h0 hθ

/-- Characterisation: the conjecture is equivalent to level `1 - 1/(n + 1)` for every `n`; the
endpoint `θ = 1` is not part of it.
Catalogue: nt-def-elliott-halberstam-hypothesis. -/
theorem elliottHalberstamConjecture_iff_forall_nat :
    ElliottHalberstamConjecture ↔ ∀ n : ℕ, PrimesHaveLevelOfDistribution (1 - 1 / (n + 1)) := by
  refine ⟨fun h n => h _ (sub_lt_self 1 (by positivity)), fun h θ hθ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hθ)
  exact (h n).mono (by linarith)

