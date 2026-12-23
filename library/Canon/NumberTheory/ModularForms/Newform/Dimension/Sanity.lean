import Canon.NumberTheory.ModularForms.Newform.Dimension
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Simproc.Factors

namespace ArithmeticFunction

/-- `µ(0) = 0` (`p³ ∣ 0`) and `µ(1) = 1` (the empty product).
Catalogue: nt-def-the-function-r-used-in-the-new-old-subspace-dimension-formul. -/
theorem newSubspaceMu_zero_one : newSubspaceMu 0 = 0 ∧ newSubspaceMu 1 = 1 := by
  refine ⟨map_zero, ?_⟩
  simp only [newSubspaceMu, coe_mk, Nat.primeFactors_one]
  decide

/-- At a prime `p`: `µ(p) = -2`, `µ(p²) = 1`, and `µ(pᵏ) = 0` for every `k ≥ 3`.
Catalogue: nt-def-the-function-r-used-in-the-new-old-subspace-dimension-formul. -/
theorem newSubspaceMu_prime_pow {p : ℕ} (hp : p.Prime) :
    newSubspaceMu p = -2 ∧ newSubspaceMu (p ^ 2) = 1 ∧
      ∀ k : ℕ, 3 ≤ k → newSubspaceMu (p ^ k) = 0 := by
  have hdvd : ∀ m k : ℕ, p ^ m ∣ p ^ k ↔ m ≤ k := fun m k =>
    pow_dvd_pow_iff hp.ne_zero (Nat.isUnit_iff.not.mpr hp.one_lt.ne')
  have key : ∀ k : ℕ, k ≠ 0 →
      newSubspaceMu (p ^ k) = if 3 ≤ k then 0 else if k < 2 then -2 else 1 := by
    intro k hk
    simp only [newSubspaceMu, coe_mk, pow_ne_zero k hp.ne_zero, if_false,
      Nat.primeFactors_prime_pow hk hp, Finset.mem_singleton, exists_eq_left, hdvd,
      Finset.filter_singleton]
    split_ifs <;> first | rfl | omega
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · simpa using key 1 one_ne_zero
  · simpa using key 2 two_ne_zero
  · rw [key k (by omega), if_pos hk]

/-- Mixed values: `µ(12) = µ(2² · 3) = -2`, `µ(30) = (-2)³ = -8`, `µ(24) = µ(2³ · 3) = 0`.
Catalogue: nt-def-the-function-r-used-in-the-new-old-subspace-dimension-formul. -/
theorem newSubspaceMu_twelve_thirty_twentyFour :
    newSubspaceMu 12 = -2 ∧ newSubspaceMu 30 = -8 ∧ newSubspaceMu 24 = 0 := by
  have h12 : Nat.primeFactors 12 = {2, 3} := by
    simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat]; decide
  have h30 : Nat.primeFactors 30 = {2, 3, 5} := by
    simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat]; decide
  have h24 : Nat.primeFactors 24 = {2, 3} := by
    simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat]; decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [newSubspaceMu, coe_mk, h12]; decide
  · simp only [newSubspaceMu, coe_mk, h30]; decide
  · simp only [newSubspaceMu, coe_mk, h24]; decide

/-- Stein's `µ` is not the Möbius function: `µ(4) = 1` while the Möbius function vanishes at `4`.
Catalogue: nt-def-the-function-r-used-in-the-new-old-subspace-dimension-formul. -/
theorem newSubspaceMu_ne_moebius : newSubspaceMu ≠ moebius := by
  intro h
  have h4 : Nat.primeFactors 4 = {2} := by
    simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat]; decide
  have hmu : newSubspaceMu 4 = 1 := by
    simp only [newSubspaceMu, coe_mk, h4]; decide
  have hmo : moebius 4 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, moebius_apply_prime_pow Nat.prime_two two_ne_zero]
    decide
  rw [h, hmo] at hmu
  exact zero_ne_one hmu

/-- `µ(-R) = µ(R)` for every integer `R`.
Catalogue: nt-def-the-function-r-used-in-the-new-old-subspace-dimension-formul. -/
theorem newSubspaceMuInt_neg (R : ℤ) : newSubspaceMuInt (-R) = newSubspaceMuInt R := by
  simp only [newSubspaceMuInt, Int.natAbs_neg]

/-- `µ(-2) = -2`, `µ(-12) = -2` and `µ(0) = 0` for the integer version.
Catalogue: nt-def-the-function-r-used-in-the-new-old-subspace-dimension-formul. -/
theorem newSubspaceMuInt_values :
    newSubspaceMuInt (-2) = -2 ∧ newSubspaceMuInt (-12) = -2 ∧ newSubspaceMuInt 0 = 0 := by
  have h2 : Nat.primeFactors 2 = {2} := Nat.prime_two.primeFactors
  have h12 : Nat.primeFactors 12 = {2, 3} := by
    simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat]; decide
  refine ⟨?_, ?_, ?_⟩
  · show newSubspaceMu 2 = -2
    simp only [newSubspaceMu, coe_mk, h2]; decide
  · show newSubspaceMu 12 = -2
    simp only [newSubspaceMu, coe_mk, h12]; decide
  · show newSubspaceMu (Int.natAbs 0) = 0
    simp only [Int.natAbs_zero, map_zero]

end ArithmeticFunction
