import Canon.Computability.Probabilistic.Basic
import Canon.Data.ZMod.Elementary
import Canon.NumberTheory.PrimalityTest

open Computability Computability.ProbabilisticExecution

namespace ZMod

/-- The set `Z⁺_n` of non-zero residues modulo `n`. It has `n − 1` elements for `n ≥ 1`. When `n`
is prime it is the unit group `Z*_n`; when `n` is composite it is strictly larger.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.2, unnumbered.
Catalogue: nt-not-z-n-non-zero-elements-of-z-n. -/
def nonzeros (n : ℕ) : Set (ZMod n) := {α | α ≠ 0}

/-- The set `L_n = {α ∈ Z⁺_n : α^(n−1) = 1}` of *Fermat liars* modulo `n`. The *Fermat witnesses*
are the elements of `Z⁺_n ∖ L_n`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.2, unnumbered.
Catalogue: nt-def-fermat-liars-fermat-witnesses. -/
def fermatLiars (n : ℕ) : Set (ZMod n) := {α ∈ nonzeros n | α ^ (n - 1) = 1}

/-- The set `L'_n` of *Miller–Rabin (strong) liars* modulo `n`. Write `n − 1 = t · 2^h` with `t`
odd. Then `α ∈ Z⁺_n` is in `L'_n` when `α^(t 2^h) = 1` and, for every `j < h`,
`α^(t 2^(j+1)) = 1` implies `α^(t 2^j) = ±1`. The *Miller–Rabin witnesses* are the elements of
`Z⁺_n ∖ L'_n`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.2, unnumbered
(introducing the Miller–Rabin test).
Catalogue: nt-def-miller-rabin-witnesses-strong-probable-prime-set. -/
def millerRabinLiars (n : ℕ) : Set (ZMod n) :=
  let t := Nat.divMaxPow (n - 1) 2
  let h := padicValNat 2 (n - 1)
  {α ∈ nonzeros n | α ^ (t * 2 ^ h) = 1 ∧
    ∀ j < h, α ^ (t * 2 ^ (j + 1)) = 1 → α ^ (t * 2 ^ j) = 1 ∨ α ^ (t * 2 ^ j) = -1}

/-- The Miller–Rabin witness check on `α` modulo `n`, with `n − 1 = t · 2^h`. Set `β ← α^t`; if
`β = 1`, return `true`. Then for `j = 0, …, h − 1`: if `β = −1`, return `true`; if `β = 1`,
return `false`; otherwise set `β ← β²`. If the loop completes, return `false`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.2, unnumbered
procedure.
Catalogue: nt-con-miller-rabin-primality-test-witness-check-subroutine. -/
def millerRabinCheck (n : ℕ) (α : ZMod n) : Bool :=
  let β := α ^ Nat.divMaxPow (n - 1) 2
  if β = 1 then true else loop (padicValNat 2 (n - 1)) β
where
  /-- The loop of the witness check, given the number of passes still to run and the current
  `β`.
  See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.2, unnumbered
  procedure.
  Catalogue: nt-con-miller-rabin-primality-test-witness-check-subroutine. -/
  loop : ℕ → ZMod n → Bool
    | 0, _ => false
    | j + 1, β => if β = -1 then true else if β = 1 then false else loop j (β ^ 2)

/-- `α ← Z⁺_n`: repeat `α ← ℤ_n` (Algorithm RN, the carrier's `uniformZMod n`) until `α ≠ 0`, one
step per test `α ≠ 0`. For `n ≤ 1` the set `Z⁺_n` is empty and the execution never halts.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.2, unnumbered
(the step `α ← Z⁺_n`).
Catalogue: nt-con-generic-witness-set-probabilistic-primality-test. -/
noncomputable def uniformNonzero (n : ℕ) : ProbabilisticExecution (ZMod n) :=
  rejectionSampling (uniformZMod n) fun α => deterministic 1 (decide (α ≠ 0))

end ZMod

namespace Nat

/-- The run table of at most `k` rounds of the witness-set test, each costing `c` steps for the
membership test after the draw: on the bits `σ` it returns (steps, rounds performed, answer).
A round draws `α ← Z⁺_n` and stops with `false` if `accepts α = false`; after `k` accepted rounds
the answer is `true`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.2, unnumbered.
Catalogue: nt-con-generic-witness-set-probabilistic-primality-test. -/
noncomputable def witnessSetLoop (n : ℕ) (accepts : ZMod n → Bool) (c : ℕ) :
    ℕ → List Bool → Option (ℕ × ℕ × Bool)
  | 0, σ => if σ = [] then some (0, 0, true) else none
  | k + 1, σ => (firstSplit (ZMod.uniformNonzero n).run σ).bind fun a =>
      if accepts a.1.2 then
        (witnessSetLoop n accepts c k a.2).map fun r => (a.1.1 + c + r.1, r.2.1 + 1, r.2.2)
      else if a.2 = [] then some (a.1.1 + c, 1, false) else none

/-- The generic `k`-fold witness-set test on `n`, as an execution whose output is the pair
(number of rounds performed, answer), after `t₀` steps already spent. The test `accepts` decides
membership in a set `L_n ⊆ Z⁺_n` (the source's property (i)) in `c` declared steps. Each round
draws `α ← Z⁺_n` (`ZMod.uniformNonzero`), independently of the other rounds, and stops with
`false` if `α` is rejected; after `k` accepted rounds the answer is `true`. The properties (ii)
and (iii) of `L_n` are hypotheses of the statements about the test, not part of it.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.2, unnumbered.
Catalogue: nt-con-generic-witness-set-probabilistic-primality-test. -/
noncomputable def witnessSetRounds (n : ℕ) (accepts : ZMod n → Bool) (c t₀ k : ℕ) :
    ProbabilisticExecution (ℕ × Bool) where
  run σ := (witnessSetLoop n accepts c k σ).map fun r => (t₀ + r.1, r.2)
  prefix_free := by
    have L1 : ∀ {γ : Type} (σ : List Bool) (r : List Bool → Option γ) (g : γ) (rest : List Bool),
        firstSplit r σ = some (g, rest) → ∃ ω, σ = ω ++ rest ∧ r ω = some g := by
      intro γ σ
      induction σ with
      | nil =>
        intro r g rest h
        simp only [firstSplit] at h
        obtain ⟨g', hg', he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨[], rfl, hg'⟩
      | cons b σ ih =>
        intro r g rest h
        simp only [firstSplit] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], rfl, by assumption⟩
        · obtain ⟨ω, rfl, hω⟩ := ih _ g rest h
          exact ⟨b :: ω, rfl, hω⟩
    have L2 : ∀ {γ : Type} (ω : List Bool) (r : List Bool → Option γ),
        (∀ ω τ g g', r ω = some g → r (ω ++ τ) = some g' → τ = []) →
        ∀ g rest, r ω = some g → firstSplit r (ω ++ rest) = some (g, rest) := by
      intro γ ω
      induction ω with
      | nil =>
        intro r _ g rest hg
        cases rest with
        | nil => simp only [List.append_nil, firstSplit, hg, Option.map_some]
        | cons b σ => simp only [List.nil_append, firstSplit, hg]
      | cons b ω ih =>
        intro r hpf g rest hg
        have h0 : r [] = none := by
          cases h : r [] with
          | none => rfl
          | some g₀ => exact absurd (hpf [] (b :: ω) g₀ g h hg) (List.cons_ne_nil b ω)
        have := ih (fun τ => r (b :: τ)) (fun ω' τ g₁ g₂ h₁ h₂ => hpf (b :: ω') τ g₁ g₂ h₁ h₂) g
          rest hg
        simp only [List.cons_append, firstSplit, h0]
        exact this
    have key : ∀ (k : ℕ) (ω τ : List Bool) (r r' : ℕ × ℕ × Bool),
        witnessSetLoop n accepts c k ω = some r →
        witnessSetLoop n accepts c k (ω ++ τ) = some r' → τ = [] := by
      intro k
      induction k with
      | zero =>
        intro ω τ r r' h h'
        simp only [witnessSetLoop] at h h'
        by_cases hω : ω = []
        · subst hω
          by_cases hτ : τ = []
          · exact hτ
          · rw [List.nil_append, if_neg hτ] at h'
            cases h'
        · rw [if_neg hω] at h
          cases h
      | succ k ih =>
        intro ω τ r r' h h'
        simp only [witnessSetLoop] at h h'
        obtain ⟨⟨⟨t₁, α⟩, ω₁⟩, hD, h₁⟩ := Option.bind_eq_some_iff.mp h
        clear h
        obtain ⟨α₁, rfl, hα⟩ := L1 _ _ (t₁, α) ω₁ hD
        rw [List.append_assoc, L2 α₁ _ (ZMod.uniformNonzero n).prefix_free (t₁, α) (ω₁ ++ τ) hα,
          Option.bind_some] at h'
        dsimp only at h₁ h'
        by_cases hacc : accepts α = true
        · rw [if_pos hacc] at h₁ h'
          obtain ⟨_, hr, -⟩ := Option.map_eq_some_iff.mp h₁
          obtain ⟨_, hr', -⟩ := Option.map_eq_some_iff.mp h'
          exact ih ω₁ τ _ _ hr hr'
        · rw [if_neg hacc] at h₁ h'
          by_cases h0 : ω₁ = []
          · subst h0
            by_cases hτ : τ = []
            · exact hτ
            · rw [List.nil_append, if_neg hτ] at h'
              cases h'
          · rw [if_neg h0] at h₁
            cases h₁
    intro ω τ r r' h h'
    obtain ⟨_, hr, -⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, hr', -⟩ := Option.map_eq_some_iff.mp h'
    exact key k ω τ _ _ hr hr'
  length_le := by
    have L1 : ∀ {γ : Type} (σ : List Bool) (r : List Bool → Option γ) (g : γ) (rest : List Bool),
        firstSplit r σ = some (g, rest) → ∃ ω, σ = ω ++ rest ∧ r ω = some g := by
      intro γ σ
      induction σ with
      | nil =>
        intro r g rest h
        simp only [firstSplit] at h
        obtain ⟨g', hg', he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨[], rfl, hg'⟩
      | cons b σ ih =>
        intro r g rest h
        simp only [firstSplit] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], rfl, by assumption⟩
        · obtain ⟨ω, rfl, hω⟩ := ih _ g rest h
          exact ⟨b :: ω, rfl, hω⟩
    have key : ∀ (k : ℕ) (ω : List Bool) (t : ℕ) (y : ℕ × Bool),
        witnessSetLoop n accepts c k ω = some (t, y) → ω.length ≤ t := by
      intro k
      induction k with
      | zero =>
        intro ω t y h
        simp only [witnessSetLoop] at h
        by_cases hω : ω = []
        · rw [hω]
          exact Nat.zero_le _
        · rw [if_neg hω] at h
          cases h
      | succ k ih =>
        intro ω t y h
        simp only [witnessSetLoop] at h
        obtain ⟨⟨⟨t₁, α⟩, ω₁⟩, hD, h₁⟩ := Option.bind_eq_some_iff.mp h
        clear h
        obtain ⟨α₁, rfl, hα⟩ := L1 _ _ (t₁, α) ω₁ hD
        have hl := (ZMod.uniformNonzero n).length_le α₁ t₁ α hα
        dsimp only at h₁
        rw [List.length_append]
        by_cases hacc : accepts α = true
        · rw [if_pos hacc] at h₁
          obtain ⟨⟨t₃, y₃⟩, hr, he⟩ := Option.map_eq_some_iff.mp h₁
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, -⟩ := he
          have := ih ω₁ t₃ y₃ hr
          omega
        · rw [if_neg hacc] at h₁
          by_cases h0 : ω₁ = []
          · subst h0
            rw [if_pos rfl] at h₁
            simp only [Option.some.injEq, Prod.mk.injEq] at h₁
            obtain ⟨rfl, -⟩ := h₁
            simp only [List.length_nil]
            omega
          · rw [if_neg h0] at h₁
            cases h₁
    intro ω t y h
    obtain ⟨⟨t', y'⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    have := key k ω t' y' hr
    omega

/-- The generic `k`-fold witness-set test on `n`: the answer of `Nat.witnessSetRounds` started
with no steps spent. Each round draws `α ← Z⁺_n` uniformly and independently of the other rounds
and returns `false` if `accepts α = false`; after `k` accepted rounds the test returns `true`.
With `k = 0` it returns `true`; for `n ≤ 1` and `k ≥ 1` it never halts (`Z⁺_n = ∅`).
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.2, unnumbered.
Catalogue: nt-con-generic-witness-set-probabilistic-primality-test. -/
noncomputable def witnessSetTest (n : ℕ) (accepts : ZMod n → Bool) (c k : ℕ) :
    ProbabilisticExecution Bool :=
  (witnessSetRounds n accepts c 0 k).map Prod.snd

/-- Algorithm MR on `n` with repetition parameter `k`, with output (number of rounds performed,
answer). If `n = 2`, return `true`; if `n` is even (and `n ≠ 2`), return `false` (one step, no
round). Otherwise run `k` rounds: draw `α ← Z⁺_n`, and if `α ∉ L'_n` (decided by the witness
check `ZMod.millerRabinCheck`, `Nat.size n ^ 3` steps) return `false`. If every round passes,
return `true`. Junk value: for `n ≤ 1`, outside the source's `n > 1`, return `false` in one step.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.3.1, Algorithm MR.
Catalogue: nt-con-miller-rabin-primality-test-full-algorithm-with-repetition-p. -/
noncomputable def millerRabinRounds (n k : ℕ) : ProbabilisticExecution (ℕ × Bool) :=
  if n ≤ 1 then deterministic 1 (0, false)
  else if n = 2 then deterministic 1 (0, true)
  else if Even n then deterministic 1 (0, false)
  else witnessSetRounds n (ZMod.millerRabinCheck n) (size n ^ 3) 1 k

/-- Algorithm MR on `n` with repetition parameter `k`: the answer of `Nat.millerRabinRounds`.
Defined for every `n`, with the junk value `false` for `n ≤ 1`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.3.1, Algorithm MR.
Catalogue: nt-con-miller-rabin-primality-test-full-algorithm-with-repetition-p. -/
noncomputable def millerRabinRepeated (n k : ℕ) : ProbabilisticExecution Bool :=
  (millerRabinRounds n k).map Prod.snd

/-- The number of trial divisions the first phase of Algorithm MRS performs on `n` with bound `s`.
The primes `p ≤ s` are tried in increasing order, and the phase stops at the first `p` with
`p ∣ n` (that division counted) or when the primes up to `s` are exhausted.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.3.2, unnumbered,
prose.
Catalogue: nt-def-expected-number-of-trial-divisions. -/
def trialDivisionCount (s n : ℕ) : ℕ :=
  let ps := (List.range (s + 1)).filter fun p => decide p.Prime
  match ps.findIdx? (fun p => decide (p ∣ n)) with
  | some i => i + 1
  | none => ps.length

/-- Algorithm MRS on `n` with parameters `k` and `s`, with output (number of Miller–Rabin rounds
performed, answer). For each prime `p ≤ s` in increasing order, test whether `p ∣ n`
(`Nat.size n` steps per division); at the first such `p`, return whether `p = n`. If no prime
`p ≤ s` divides `n`, run `k` rounds of the Miller–Rabin test: draw `α ← Z⁺_n`, and if `α ∉ L'_n`
return `false`. If every round passes, return `true`. Junk value: for `n ≤ 1`, outside the
source's `n > 1`, return `false` in one step.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.3.2, Algorithm MRS.
Catalogue: nt-con-algorithm-mrs-miller-rabin-test-preceded-by-trial-division. -/
noncomputable def millerRabinTrialDivisionRounds (n k s : ℕ) :
    ProbabilisticExecution (ℕ × Bool) :=
  if n ≤ 1 then deterministic 1 (0, false) else
  match ((List.range (s + 1)).filter fun p => decide p.Prime).find? (fun p => decide (p ∣ n)) with
  | some p => deterministic (trialDivisionCount s n * size n) (0, decide (p = n))
  | none => witnessSetRounds n (ZMod.millerRabinCheck n) (size n ^ 3)
      (trialDivisionCount s n * size n) k

/-- Algorithm MRS on `n` with parameters `k` and `s`: the answer of
`Nat.millerRabinTrialDivisionRounds`. Defined for every `n`, with the junk value `false` for
`n ≤ 1`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.3.2, Algorithm MRS.
Catalogue: nt-con-algorithm-mrs-miller-rabin-test-preceded-by-trial-division. -/
noncomputable def millerRabinTrialDivision (n k s : ℕ) : ProbabilisticExecution Bool :=
  (millerRabinTrialDivisionRounds n k s).map Prod.snd

/-- `κ(m, s)`: the expected number of trial divisions by the primes up to `s` that the first phase
of Algorithm MRS performs on an integer drawn uniformly from `{2, …, m}`. This is the average of
`Nat.trialDivisionCount s n` over `2 ≤ n ≤ m`. For `m < 2` the sum is empty and the value is `0`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §10.3.2, unnumbered,
prose.
Catalogue: nt-def-expected-number-of-trial-divisions. -/
noncomputable def expectedTrialDivisions (m s : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 m, (trialDivisionCount s n : ℝ)) / ((m : ℝ) - 1)

end Nat
