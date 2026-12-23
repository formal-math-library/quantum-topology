import Canon.NumberTheory.PrimeCounting.Elementary

namespace Real

/-- `π(1) = 0`, `π(2) = 1`, `π(7.5) = 4` and `π(6) = #{2, 3, 5} = 3`.
Catalogue: nt-def-prime-counting-function. -/
theorem primeCounting_test :
    primeCounting 1 = 0 ∧ primeCounting 2 = 1 ∧ primeCounting 7.5 = 4 ∧
      primeCounting 6 = 3 := by
  have h75 : ⌊(7.5 : ℝ)⌋₊ = 7 :=
    (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [primeCounting, h75, Nat.floor_one, Nat.floor_ofNat] <;> decide

/-- Degenerate range: there is no prime `p ≤ x` when `x < 2`, so `π(x) = 0`; this includes every
negative `x` and `x = 1` (one is not prime).
Catalogue: nt-def-prime-counting-function. -/
theorem primeCounting_eq_zero_of_lt_two (x : ℝ) (hx : x < 2) : primeCounting x = 0 := by
  have h : ⌊x⌋₊ < 2 := (Nat.floor_lt' two_ne_zero).2 (by exact_mod_cast hx)
  unfold primeCounting
  rcases (by omega : ⌊x⌋₊ = 0 ∨ ⌊x⌋₊ = 1) with h' | h' <;> rw [h'] <;> decide

/-- Step shape: `π` is constant on each interval `[n, n + 1)`, where it equals the number of primes
`p ≤ n` (right-continuity: a prime is counted from `x = p` on, not before).
Catalogue: nt-def-prime-counting-function. -/
theorem primeCounting_eq_of_mem_Ico (n : ℕ) (x : ℝ) (h₀ : (n : ℝ) ≤ x) (h₁ : x < n + 1) :
    primeCounting x = Nat.primeCounting n := by
  unfold primeCounting
  rw [(Nat.floor_eq_iff ((Nat.cast_nonneg n).trans h₀)).2 ⟨h₀, h₁⟩]

/-- Agreement with Mathlib: at a natural number `n`, `π(n)` is Mathlib's `Nat.primeCounting n`
(primes `p ≤ n`, not Mathlib's strict `Nat.primeCounting'`).
Catalogue: nt-def-prime-counting-function. -/
theorem primeCounting_natCast (n : ℕ) : primeCounting (n : ℝ) = Nat.primeCounting n := by
  unfold primeCounting
  rw [Nat.floor_natCast]

end Real
