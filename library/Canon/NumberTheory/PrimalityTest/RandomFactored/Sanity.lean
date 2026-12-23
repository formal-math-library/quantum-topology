import Canon.NumberTheory.PrimalityTest.RandomFactored
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

open Computability Computability.ProbabilisticExecution Polynomial

namespace PrimalityTestRandomFactoredSanity

/-- The exact primality test, as a `Bool`-valued function. -/
def exactPrime (n : ℕ) : Bool := decide n.Prime

/-- Algorithm RFN with the exact primality test, at no declared cost. -/
noncomputable abbrev rfn (m : ℕ) : ProbabilisticExecution (List ℕ) :=
  Nat.randomFactored exactPrime (fun _ => 0) m

/-- RS on `m = 2`: `[0]` gives `(1)`, `[1, 0]` gives `(2, 1)`, and `[1, 1]` is no path. -/
theorem randomNonIncreasingSeq_two :
    ((Nat.randomNonIncreasingSeq 2).run [false]).map Prod.snd = some [1] ∧
      ((Nat.randomNonIncreasingSeq 2).run [true, false]).map Prod.snd = some [2, 1] ∧
      ((Nat.randomNonIncreasingSeq 2).run [true, true]).isNone := by
  decide

/-- RS on `m = 4`: the bits `10` give `n_1 = 3`; the next draw is from `{1, 2, 3}`, so `11` is
rejected and `00` gives `n_2 = 1`: the output is `(3, 1)`. -/
theorem randomNonIncreasingSeq_four_path :
    ((Nat.randomNonIncreasingSeq 4).run [true, false, true, true, false, false]).map Prod.snd =
      some [3, 1] := by
  decide

/-- RS on `m = 1` outputs `(1)` reading no bit. -/
theorem randomNonIncreasingSeq_one :
    ((Nat.randomNonIncreasingSeq 1).run []).map Prod.snd = some [1] := by
  decide

/-- RFN on `m = 2`: RS gives `(1)`, so `y = 1`; `x = 1` accepts (output `()`), `x = 2` rejects and
the loop repeats; RS giving `(2, 1)` yields `y = 2`, accepted on `x = 2` (output `(2)`). -/
theorem randomFactored_two :
    ((rfn 2).run [false, false]).map Prod.snd = some [] ∧
      ((rfn 2).run [false, true]).isNone ∧
      ((rfn 2).run [false, true, false, false]).map Prod.snd = some [] ∧
      ((rfn 2).run [true, false, true]).map Prod.snd = some [2] := by
  decide

/-- RFN on `m = 4`: RS giving `(4, 1)` yields `y = 1` (`4` is not prime), output `()` on `x = 1`,
rejection on `x = 4`; RS giving `(3, 1)` yields `y = 3`, accepted on `x = 3`, output `(3)`. -/
theorem randomFactored_four :
    ((rfn 4).run [true, true, false, false, false, false]).map Prod.snd = some [] ∧
      ((rfn 4).run [true, true, false, false, true, true]).isNone ∧
      ((rfn 4).run [true, false, false, false, true, false]).map Prod.snd = some [3] := by
  decide

/-- RFN on `m = 1` outputs the empty factorisation reading no bit. -/
theorem randomFactored_one : ((rfn 1).run []).map Prod.snd = some [] := by
  decide

/-- When `1 < n ≤ 4 len(n)^2 + 1`, no `r` below the least prime factor of `n` has order
exceeding `4 len(n)^2`, so step (2) of AKS returns the least prime factor. -/
theorem aksModulus_eq_minFac {n : ℕ} (h1 : 1 < n) (h : n ≤ 4 * n.size ^ 2 + 1) :
    Nat.aksModulus n = n.minFac := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  rw [Nat.aksModulus, dif_pos h1, Nat.find_eq_iff]
  refine ⟨⟨hp.one_lt, Or.inl ?_⟩, ?_⟩
  · rw [Nat.gcd_eq_right (Nat.minFac_dvd n)]; exact hp.one_lt
  · rintro r hr ⟨hr1, hc⟩
    have hcop : n.gcd r = 1 := Nat.coprime_of_lt_minFac (by omega) hr
    have hle := Nat.minFac_le (show 0 < n by omega)
    rcases hc with hc | ⟨-, hc⟩
    · omega
    · have : NeZero r := ⟨by omega⟩
      have ho := orderOf_le_card_univ (x := (n : ZMod r))
      rw [ZMod.card] at ho
      generalize n.size ^ 2 = s at h hc
      omega

/-- When `1 < n ≤ 4 len(n)^2 + 1`, Algorithm AKS accepts `n` exactly when `n` is prime. -/
theorem aksTest_iff_prime_of_le {n : ℕ} (h1 : 1 < n) (h : n ≤ 4 * n.size ^ 2 + 1) :
    Nat.aksTest n = true ↔ n.Prime := by
  have hm := aksModulus_eq_minFac h1 h
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  unfold Nat.aksTest
  rw [if_neg (show ¬n ≤ 1 by omega), hm]
  by_cases hpp : ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a ^ b = n
  · rw [if_pos hpp]
    obtain ⟨a, b, -, hb, rfl⟩ := hpp
    simp only [Bool.false_eq_true, false_iff]
    intro hab
    have := Nat.Prime.eq_one_of_pow hab
    omega
  · rw [if_neg hpp]
    by_cases hmn : n.minFac = n
    · rw [if_pos hmn]
      simp only [true_iff]
      exact Nat.prime_def_minFac.2 ⟨h1, hmn⟩
    · rw [if_neg hmn, if_pos (by rw [Nat.gcd_eq_right (Nat.minFac_dvd n)]; exact hp.one_lt)]
      simp only [Bool.false_eq_true, false_iff]
      exact fun hn => hmn hn.minFac_eq

/-- Every `n` with `2 ≤ n ≤ 17` satisfies `n ≤ 4 len(n)^2 + 1` (as `len(n) ≥ 2`). -/
theorem le_four_size_sq {n : ℕ} (h2 : 2 ≤ n) (h : n ≤ 17) : n ≤ 4 * n.size ^ 2 + 1 := by
  have hs : 1 < n.size := Nat.lt_size.2 (by simpa using h2)
  have : 2 ^ 2 ≤ n.size ^ 2 := Nat.pow_le_pow_left hs 2
  generalize n.size ^ 2 = s at this ⊢
  omega

/-- AKS returns `true` on `2, 3, 5, 7, 11` and `false` on
`4, 6, 8, 9, 15`. -/
theorem aksTest_test :
    (Nat.aksTest 2 = true ∧ Nat.aksTest 3 = true ∧ Nat.aksTest 5 = true ∧
        Nat.aksTest 7 = true ∧ Nat.aksTest 11 = true) ∧
      (Nat.aksTest 4 = false ∧ Nat.aksTest 6 = false ∧ Nat.aksTest 8 = false ∧
        Nat.aksTest 9 = false ∧ Nat.aksTest 15 = false) := by
  have T : ∀ n, 2 ≤ n → n ≤ 17 → n.Prime → Nat.aksTest n = true := fun n h2 h hp =>
    (aksTest_iff_prime_of_le h2 (le_four_size_sq h2 h)).2 hp
  have F : ∀ n, 2 ≤ n → n ≤ 17 → ¬n.Prime → Nat.aksTest n = false := fun n h2 h hp => by
    rw [← Bool.not_eq_true, aksTest_iff_prime_of_le h2 (le_four_size_sq h2 h)]; exact hp
  exact ⟨⟨T 2 (by decide) (by decide) (by decide), T 3 (by decide) (by decide) (by decide),
    T 5 (by decide) (by decide) (by decide), T 7 (by decide) (by decide) (by decide),
    T 11 (by decide) (by decide) (by decide)⟩,
    ⟨F 4 (by decide) (by decide) (by decide), F 6 (by decide) (by decide) (by decide),
    F 8 (by decide) (by decide) (by decide), F 9 (by decide) (by decide) (by decide),
    F 15 (by decide) (by decide) (by decide)⟩⟩

/-- Degenerate inputs: AKS rejects `0` and `1` (neither is prime). -/
theorem aksTest_zero_one : Nat.aksTest 0 = false ∧ Nat.aksTest 1 = false := by
  simp [Nat.aksTest]

/-- The congruence of step (5) holds for every prime `n = p`, every `r` and every `j`:
`(X + j)^p = X^p + j^p = X^p + j` in `ℤ_p[X]`. -/
theorem aksCongruence_of_prime {p : ℕ} (hp : p.Prime) (r j : ℕ) : Nat.AKSCongruence p r j := by
  have := Fact.mk hp
  unfold Nat.AKSCongruence
  rw [add_pow_char, ← C_pow, ZMod.pow_card, sub_self]
  exact dvd_zero _

end PrimalityTestRandomFactoredSanity
