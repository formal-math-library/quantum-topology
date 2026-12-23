import Canon.NumberTheory.PrimalityTest.RandomPrime
import Mathlib.Data.Nat.Size

open scoped ENNReal
open Computability Computability.ProbabilisticExecution

namespace PrimalityTestRandomPrimeSanity

/-- The exact primality test, one declared step, answering whether `n` is prime. -/
noncomputable def exactTest (n : ℕ) : ProbabilisticExecution Bool :=
  deterministic 1 (decide n.Prime)

/-- Algorithm RP′ with `IsPrime := MR(·, k)`. -/
noncomputable abbrev rpMR (k ℓ : ℕ) : ProbabilisticExecution ℕ :=
  Nat.randomBitPrime (fun n => Nat.millerRabinRepeated n k) ℓ

/-- A point of the sample space runs to its running time and output. -/
theorem run_val {β : Type} (p : ProbabilisticExecution β) (ω : p.sampleSpace) :
    p.run ω = some (p.runningTime ω, p.output ω) :=
  (Option.some_get ω.2).symm

/-- `firstSplit` splits off a path of `r`. -/
theorem firstSplit_eq_some {γ : Type} {r : List Bool → Option γ} {σ : List Bool} {g : γ}
    {rest : List Bool} (h : firstSplit r σ = some (g, rest)) :
    ∃ ω, σ = ω ++ rest ∧ r ω = some g := by
  induction σ generalizing r with
  | nil =>
    simp only [firstSplit] at h
    obtain ⟨g', hg', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨[], rfl, hg'⟩
  | cons b σ ih =>
    simp only [firstSplit] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, by assumption⟩
    · obtain ⟨ω, rfl, hω⟩ := ih h
      exact ⟨b :: ω, rfl, hω⟩

/-- A table with no path splits nothing off. -/
theorem firstSplit_eq_none {γ : Type} {r : List Bool → Option γ} (hr : ∀ ω, r ω = none)
    (σ : List Bool) : firstSplit r σ = none := by
  induction σ generalizing r with
  | nil => simp only [firstSplit, hr, Option.map_none]
  | cons b σ ih =>
    simp only [firstSplit, hr]
    exact ih fun _ => rfl

/-- Generate-and-test from a generator with no halting path never halts. -/
theorem rejectionSampling_run_of_none {α : Type} (A : ProbabilisticExecution α)
    (B : α → ProbabilisticExecution Bool) (hA : ∀ ω, A.run ω = none) (σ : List Bool) :
    (rejectionSampling A B).run σ = none := by
  show rejectionLoop A B (σ.length + 1) σ = none
  cases σ.length <;> simp only [rejectionLoop, firstSplit_eq_none hA, Option.bind_none]

/-- An output of generate-and-test is an output of the generator that the test accepts on
some path. -/
theorem rejectionLoop_output {α : Type} (A : ProbabilisticExecution α)
    (B : α → ProbabilisticExecution Bool) (n : ℕ) :
    ∀ σ t y, rejectionLoop A B n σ = some (t, y) →
      (∃ ω t', A.run ω = some (t', y)) ∧ ∃ ω t', (B y).run ω = some (t', true) := by
  induction n with
  | zero => intro σ t y h; simp only [rejectionLoop, reduceCtorEq] at h
  | succ n ih =>
    intro σ t y h
    simp only [rejectionLoop] at h
    obtain ⟨⟨⟨t₁, y₁⟩, σ₁⟩, hA, h₁⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h₁
    obtain ⟨⟨⟨t₂, acc⟩, σ₂⟩, hB, h₂⟩ := Option.bind_eq_some_iff.mp h₁
    dsimp only at h₂
    obtain ⟨ωA, -, hωA⟩ := firstSplit_eq_some hA
    obtain ⟨ωB, -, hωB⟩ := firstSplit_eq_some hB
    cases acc with
    | true =>
      simp only [cond_true] at h₂
      split at h₂
      · simp only [Option.some.injEq, Prod.mk.injEq] at h₂
        obtain ⟨-, rfl⟩ := h₂
        exact ⟨⟨ωA, t₁, hωA⟩, ωB, t₂, hωB⟩
      · cases h₂
    | false =>
      simp only [cond_false] at h₂
      obtain ⟨⟨t₃, y₃⟩, hr, he⟩ := Option.map_eq_some_iff.mp h₂
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact ih σ₂ t₃ y₃ hr

/-- Algorithm RN on `m` outputs an integer below `m`. -/
theorem uniformBelow_output_lt {m : ℕ} {σ : List Bool} {t y : ℕ}
    (h : (uniformBelow m).run σ = some (t, y)) : y < m := by
  have h' : rejectionLoop ((uniformBits (Nat.clog 2 m)).map bitStringValue)
      (fun y => deterministic 1 (decide (y < m))) (σ.length + 1) σ = some (t, y) := h
  obtain ⟨-, ω, t', hB⟩ := rejectionLoop_output _ _ _ σ t y h'
  simp only [deterministic] at hB
  split at hB
  · simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at hB
    exact hB.2
  · cases hB

/-- Algorithm RN on `0` never halts. -/
theorem uniformBelow_zero_run (σ : List Bool) : (uniformBelow 0).run σ = none := by
  cases h : (uniformBelow 0).run σ with
  | none => rfl
  | some r => exact absurd (uniformBelow_output_lt (t := r.1) (y := r.2) h) (Nat.not_lt_zero _)

/-- The only path of a deterministic execution is the empty one. -/
theorem mem_sampleSpace_deterministic {β : Type} {t : ℕ} {y : β} {ω : List Bool} :
    ω ∈ (deterministic t y).sampleSpace ↔ ω = [] := by
  by_cases h : ω = [] <;> simp [sampleSpace, deterministic, h]

/-- A deterministic execution outputs its value. -/
theorem output_deterministic {β : Type} {t : ℕ} {y : β} (ω : (deterministic t y).sampleSpace) :
    (deterministic t y).output ω = y := by
  obtain ⟨ω, h⟩ := ω
  obtain rfl := mem_sampleSpace_deterministic.1 h
  rfl

/-- A sum over the sample space of a deterministic execution is its value at `[]`. -/
theorem tsum_deterministic {β : Type} (t : ℕ) (y : β)
    (f : (deterministic t y).sampleSpace → ℝ≥0∞) :
    ∑' ω, f ω = f ⟨[], mem_sampleSpace_deterministic.2 rfl⟩ := by
  refine tsum_eq_single _ fun ω hω => absurd ?_ hω
  exact Subtype.ext (mem_sampleSpace_deterministic.1 ω.2)

/-- A deterministic execution halts with probability `1`. -/
theorem haltingProb_deterministic {β : Type} (t : ℕ) (y : β) :
    (deterministic t y).haltingProb = 1 := by
  rw [haltingProb, tsum_deterministic]
  simp [pathProb]

/-- Test, concrete: `2` and `3` are `2`-bit primes (the interval `[2, 4)` includes its lower
end `2^(ℓ−1)`).
Catalogue: nt-def-bit-prime. -/
theorem isBitPrime_two_two_three : Nat.IsBitPrime 2 2 ∧ Nat.IsBitPrime 2 3 := by
  unfold Nat.IsBitPrime
  decide

/-- Non-instances: `3` is not a `3`-bit prime (below `2^2`), `5` is not a `2`-bit prime (not below
`2^2`), and `9` is not a `4`-bit prime (composite, though a `4`-bit integer).
Catalogue: nt-def-bit-prime. -/
theorem not_isBitPrime_three_five_nine :
    ¬Nat.IsBitPrime 3 3 ∧ ¬Nat.IsBitPrime 2 5 ∧ ¬Nat.IsBitPrime 4 9 := by
  unfold Nat.IsBitPrime
  decide

/-- Degenerate case: there are no `0`-bit and no `1`-bit primes.
Catalogue: nt-def-bit-prime. -/
theorem not_isBitPrime_zero_one (n : ℕ) : ¬Nat.IsBitPrime 0 n ∧ ¬Nat.IsBitPrime 1 n := by
  refine ⟨fun ⟨hp, _, h2⟩ => ?_, fun ⟨hp, _, h2⟩ => ?_⟩ <;>
  · have := hp.two_le
    norm_num at h2
    omega

/-- Agreement with Mathlib's bit length: the `ℓ`-bit primes are the primes `n` with
`Nat.size n = ℓ`.
Catalogue: nt-def-bit-prime. -/
theorem isBitPrime_iff_size (ℓ n : ℕ) : Nat.IsBitPrime ℓ n ↔ n.Prime ∧ n.size = ℓ := by
  constructor
  · rintro ⟨hp, h1, h2⟩
    refine ⟨hp, le_antisymm (Nat.size_le.2 h2) ?_⟩
    have hℓ : ℓ ≠ 0 := by
      rintro rfl
      have := hp.two_le
      norm_num at h2
      omega
    have := Nat.lt_size.2 h1
    omega
  · rintro ⟨hp, rfl⟩
    refine ⟨hp, Nat.lt_size.1 ?_, Nat.size_le.1 le_rfl⟩
    have := Nat.size_pos.2 hp.pos
    omega

/-- Test, concrete path: Algorithm RP on `m = 10` with the exact test draws from `{2, …, 10}`
by Algorithm RN on `9` (`4` bits per draw). The bits `0010` give `2 + 2 = 4`, which is rejected;
then `0001` give `2 + 1 = 3`, which is output. Steps: two draws of `4 + 1` and two tests of `1`.
Catalogue: nt-con-rejection-sampling-of-a-random-prime. -/
theorem randomPrimeLE_ten_path :
    (Nat.randomPrimeLE exactTest 10).run [false, false, true, false, false, false, false, true] =
      some (12, 3) := by
  decide

/-- Degenerate case `m = 2`: `{2, …, 2} = {2}`, so Algorithm RP reads no bit and outputs `2`
after one comparison and one test.
Catalogue: nt-con-rejection-sampling-of-a-random-prime. -/
theorem randomPrimeLE_two : (Nat.randomPrimeLE exactTest 2).run [] = some (2, 2) := by
  decide

/-- Degenerate case outside the source's `m ≥ 2`: `{2, …, m}` is empty and Algorithm RP never
halts, whatever the test.
Catalogue: nt-con-rejection-sampling-of-a-random-prime. -/
theorem randomPrimeLE_run_of_lt_two (isPrime : ℕ → ProbabilisticExecution Bool) {m : ℕ}
    (hm : m < 2) (σ : List Bool) : (Nat.randomPrimeLE isPrime m).run σ = none := by
  refine rejectionSampling_run_of_none _ _ (fun ω => ?_) σ
  have h0 : ((m : ℤ) - 2 + 1).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
  simp only [uniformIcc, ProbabilisticExecution.map, h0, uniformBelow_zero_run, Option.map_none]

/-- Test, concrete path: Algorithm RP′ on `ℓ = 3` with the exact test draws from `{4, …, 7}`
(`2` bits per draw). The bits `00` give `4`, rejected; then `01` give `5`, output.
Catalogue: nt-con-algorithm-rp-random-bit-prime-generation. -/
theorem randomBitPrime_three_path :
    (Nat.randomBitPrime exactTest 3).run [false, false, false, true] = some (8, 5) := by
  decide

/-- Test, concrete path: Algorithm RP′ on `ℓ = 2` with `MR(·, 1)` draws `2` from `{2, 3}`
(`1` bit, one comparison) and `MR(2, 1)` accepts it in one step.
Catalogue: nt-con-algorithm-rp-random-bit-prime-generation. -/
theorem randomBitPrime_two_millerRabin : (rpMR 1 2).run [false] = some (3, 2) := by
  decide

/-- Characterisation, general: every output `y` of Algorithm RP′ on `ℓ` is an `ℓ`-bit integer,
`2^(ℓ−1) ≤ y < 2^ℓ`, that the test accepts along some path.
Catalogue: nt-con-algorithm-rp-random-bit-prime-generation. -/
theorem randomBitPrime_output (isPrime : ℕ → ProbabilisticExecution Bool) (ℓ : ℕ)
    {σ : List Bool} {t y : ℕ} (h : (Nat.randomBitPrime isPrime ℓ).run σ = some (t, y)) :
    2 ^ (ℓ - 1) ≤ y ∧ y < 2 ^ ℓ ∧ ∃ ω t', (isPrime y).run ω = some (t', true) := by
  obtain ⟨⟨ω, t', hA⟩, hB⟩ := rejectionLoop_output _ _ _ σ t y h
  simp only [uniformIcc, ProbabilisticExecution.map] at hA
  obtain ⟨⟨t₁, w⟩, hw, he₁⟩ := Option.map_eq_some_iff.mp hA
  obtain ⟨⟨t₀, z⟩, hz, he₀⟩ := Option.map_eq_some_iff.mp hw
  simp only [Prod.mk.injEq] at he₁ he₀
  obtain ⟨-, rfl⟩ := he₀
  obtain ⟨-, rfl⟩ := he₁
  have hlt := uniformBelow_output_lt hz
  have h1 : (1 : ℕ) ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have h2 : 2 ^ (ℓ - 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le ℓ 1)
  have ea : (2 : ℤ) ^ (ℓ - 1) = ((2 ^ (ℓ - 1) : ℕ) : ℤ) := by push_cast; rfl
  have eb : (2 : ℤ) ^ ℓ = ((2 ^ ℓ : ℕ) : ℤ) := by push_cast; rfl
  rw [ea, eb] at hlt
  refine ⟨?_, ?_, hB⟩ <;> rw [ea] <;>
  · generalize 2 ^ (ℓ - 1) = a at hlt h2 ⊢
    generalize 2 ^ ℓ = b at hlt h1 h2 ⊢
    omega

/-- Degenerate case outside the source's `ℓ ≥ 2`: for `ℓ = 0` the interval
`{2^(ℓ−1), …, 2^ℓ − 1} = {1, …, 0}` is empty and Algorithm RP′ never halts, whatever the test.
Catalogue: nt-con-algorithm-rp-random-bit-prime-generation. -/
theorem randomBitPrime_run_zero (isPrime : ℕ → ProbabilisticExecution Bool) (σ : List Bool) :
    (Nat.randomBitPrime isPrime 0).run σ = none := by
  cases h : (Nat.randomBitPrime isPrime 0).run σ with
  | none => rfl
  | some r =>
    obtain ⟨h₁, h₂, -⟩ := randomBitPrime_output isPrime 0 (t := r.1) (y := r.2) h
    norm_num at h₁ h₂
    omega

/-- Degenerate case outside the source's `ℓ ≥ 2`: for `ℓ = 1` the interval is `{1}`, and the
exact test rejects `1` (not prime), so Algorithm RP′ with the exact test never halts.
Catalogue: nt-con-algorithm-rp-random-bit-prime-generation. -/
theorem randomBitPrime_exactTest_run_one (σ : List Bool) :
    (Nat.randomBitPrime exactTest 1).run σ = none := by
  cases h : (Nat.randomBitPrime exactTest 1).run σ with
  | none => rfl
  | some r =>
    obtain ⟨h₁, h₂, ω, t', hB⟩ := randomBitPrime_output exactTest 1 (t := r.1) (y := r.2) h
    have hy : r.2 = 1 := by
      norm_num at h₁ h₂
      omega
    rw [hy] at hB
    simp only [exactTest, deterministic] at hB
    split at hB
    · simp only [Option.some.injEq, Prod.mk.injEq] at hB
      exact absurd hB.2 (by decide)
    · cases hB

/-- Degenerate case `ℓ = 2`: the `2`-bit integers `2` and `3` are both prime, so RP′ never
outputs a composite and `γ′(2, k) = 0` for every `k`.
Catalogue: nt-def-error-probability-of-algorithm-rp. -/
theorem randomBitPrimeErrorProb_two (k : ℕ) : Nat.randomBitPrimeErrorProb 2 k = 0 := by
  show (∑' ω : (rpMR k 2).sampleSpace,
    if 1 < (rpMR k 2).output ω ∧ ¬((rpMR k 2).output ω).Prime then pathProb ω else 0) = 0
  refine ENNReal.tsum_eq_zero.mpr fun ω => if_neg ?_
  obtain ⟨h1, h2, -⟩ := randomBitPrime_output _ 2 (run_val _ ω)
  have : (rpMR k 2).output ω = 2 ∨ (rpMR k 2).output ω = 3 := by
    norm_num at h1 h2
    omega
  rcases this with h | h <;> rw [h] <;> decide

/-- Test, concrete: `γ′(4, 1) > 0`. On the bits `001` RP′ draws `8 + 1 = 9` (composite), and on
`0001` one Miller–Rabin round draws the liar `1 ∈ Z⁺_9`, so RP′ outputs `9` on a path of
positive probability.
Catalogue: nt-def-error-probability-of-algorithm-rp. -/
theorem randomBitPrimeErrorProb_four_one_pos : 0 < Nat.randomBitPrimeErrorProb 4 1 := by
  have h : ((rpMR 1 4).run [false, false, true, false, false, false, true]).map Prod.snd =
      some 9 := by
    decide +kernel
  obtain ⟨r, hr, h9⟩ := Option.map_eq_some_iff.mp h
  have hmem : [false, false, true, false, false, false, true] ∈ (rpMR 1 4).sampleSpace := by
    show ((rpMR 1 4).run [false, false, true, false, false, false, true]).isSome = true
    rw [hr]
    rfl
  let ω : (rpMR 1 4).sampleSpace := ⟨_, hmem⟩
  have ho : (rpMR 1 4).output ω = 9 := by
    have hr' := Option.some.inj (hr.symm.trans (run_val (rpMR 1 4) ω))
    rw [hr'] at h9
    exact h9
  show 0 < ∑' ω : (rpMR 1 4).sampleSpace,
    if 1 < (rpMR 1 4).output ω ∧ ¬((rpMR 1 4).output ω).Prime then pathProb ω else 0
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum ω)
  rw [ho, if_pos (by decide)]
  exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _

/-- A test with one-sided error halts on the prime `2` with probability `1` and answers
`true` with probability exactly `1` (never `false`).
Catalogue: nt-def-one-sided-error. -/
theorem hasOneSidedError_two {isPrime : ℕ → ProbabilisticExecution Bool} {ε : ℝ≥0∞}
    (h : Nat.HasOneSidedError isPrime ε) :
    ∃ hh : (isPrime 2).haltingProb = 1, (isPrime 2).outputDistribution hh true = 1 := by
  obtain ⟨hh, hout⟩ := h.1 2 Nat.prime_two
  refine ⟨hh, ?_⟩
  rw [outputDistribution, PMF.map_apply]
  exact (tsum_congr fun ω => if_pos (hout ω).symm).trans (PMF.tsum_coe _)

/-- Instance: the exact (deterministic, always correct) test has one-sided error `0`.
Catalogue: nt-def-one-sided-error. -/
theorem hasOneSidedError_exactTest : Nat.HasOneSidedError exactTest 0 := by
  refine ⟨fun n hn => ⟨haltingProb_deterministic _ _, fun ω => ?_⟩, fun n _ hn => ?_⟩
  · exact (output_deterministic ω).trans (decide_eq_true hn)
  · refine le_of_eq ((tsum_deterministic 1 (decide n.Prime) _).trans ?_)
    show (if decide n.Prime = true then pathProb [] else 0) = 0
    exact if_neg (by simpa using hn)

/-- Non-instance: the test that always answers `true` has no one-sided error `ε < 1` (it accepts
the composite `4` with probability `1`).
Catalogue: nt-def-one-sided-error. -/
theorem not_hasOneSidedError_const_true {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬Nat.HasOneSidedError (fun _ => deterministic 1 true) ε := by
  intro h
  have h4 := (tsum_deterministic 1 true _).symm.trans_le (h.2 4 (by norm_num) (by decide))
  have e : (if (deterministic 1 true).output ⟨[], mem_sampleSpace_deterministic.2 rfl⟩ = true
      then pathProb [] else 0) = 1 := by
    show (if true = true then pathProb [] else 0) = 1
    simp [pathProb]
  exact absurd (e.symm.trans_le h4) (not_le.mpr hε)

end PrimalityTestRandomPrimeSanity
