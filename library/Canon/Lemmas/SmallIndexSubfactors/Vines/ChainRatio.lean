/-
Linear relations between consecutive chain weights at modulus `√5`.
-/
import Canon.Lemmas.PrincipalGraph.GapArithmetic
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Consecutive chain weights at modulus `√5`

A finite graph glued to the end of a chain fixes a linear relation `σ * s (n + 1) = τ * s n`
between the last weight `s n` of the chain and the following Chebyshev value. For fixed `σ`, `τ`
in `ℤ√5` the difference `s (n + 1) * σ - s n * τ` satisfies the recursion of the weights at
`√5`; once two consecutive values `a`, `b` have `0 < a ≤ φ * b`, where `φ = (1 + √5) / 2`, all
later values stay positive. So a check on finitely many terms finds every `n` with the relation.

* `SmallIndexSubfactors.Vines.mem_chainZeros`: the lengths with the relation are among those
  found by the finite check.
-/

open GapArithmetic

namespace SmallIndexSubfactors.Vines

/-- The value in `ℝ` of an element of `ℤ√5`, with the positive square root. -/
noncomputable abbrev value : Zsqrtd ((5 : ℕ) : ℤ) →+* ℝ :=
  Zsqrtd.toReal (Int.natCast_nonneg 5)

/-- The value of an element of `ℤ√5` in terms of its two coordinates. -/
theorem value_apply (a : Zsqrtd ((5 : ℕ) : ℤ)) : value a = a.re + a.im * √5 := by
  simp [value]

/-- The value of the square root of five. -/
theorem value_sqrtd : value Zsqrtd.sqrtd = √5 := by
  simp

/-- A nonnegative element of `ℤ√5` has a nonnegative value. -/
theorem value_nonneg {a : Zsqrtd ((5 : ℕ) : ℤ)} (h : Zsqrtd.Nonneg a) : 0 ≤ value a := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
  obtain ⟨x, y, rfl | rfl | rfl⟩ := Zsqrtd.nonneg_cases h
  · rw [value_apply]
    push_cast
    positivity
  · have hle : Zsqrtd.SqLe y 5 x 1 := Zsqrtd.nonnegg_pos_neg.1 h
    unfold Zsqrtd.SqLe at hle
    have hle' : (5 : ℝ) * y * y ≤ 1 * x * x := by exact_mod_cast hle
    rw [value_apply]
    push_cast
    have hsq : (√5 * y) * (√5 * y) ≤ (x : ℝ) * x := by
      calc (√5 * y) * (√5 * y) = √5 * √5 * y * y := by ring
        _ ≤ (x : ℝ) * x := by rw [h5]; linarith
    nlinarith [mul_nonneg hs (Nat.cast_nonneg y : (0 : ℝ) ≤ y), sq_nonneg ((x : ℝ) - √5 * y)]
  · have hle : Zsqrtd.SqLe x 1 y 5 := Zsqrtd.nonnegg_neg_pos.1 h
    unfold Zsqrtd.SqLe at hle
    have hle' : (1 : ℝ) * x * x ≤ 5 * y * y := by exact_mod_cast hle
    rw [value_apply]
    push_cast
    have hsq : (x : ℝ) * x ≤ (√5 * y) * (√5 * y) := by
      calc (x : ℝ) * x ≤ √5 * √5 * y * y := by rw [h5]; linarith
        _ = (√5 * y) * (√5 * y) := by ring
    nlinarith [mul_nonneg hs (Nat.cast_nonneg y : (0 : ℝ) ≤ y), sq_nonneg ((x : ℝ) - √5 * y)]

/-- The value map is injective, five not being a square. -/
theorem value_injective : Function.Injective value := by
  refine Zsqrtd.toReal_injective (Int.natCast_nonneg 5) fun n hn => ?_
  have h2 : n.natAbs * n.natAbs = 5 := (congrArg Int.natAbs hn).trans (Int.natAbs_mul n n) |>.symm
  have h3 : n.natAbs < 3 := by nlinarith
  interval_cases n.natAbs <;> omega

/-- A nonzero nonnegative element of `ℤ√5` has a positive value. -/
theorem value_pos {a : Zsqrtd ((5 : ℕ) : ℤ)} (h : Zsqrtd.Nonneg a) (h0 : a ≠ 0) :
    0 < value a := by
  refine lt_of_le_of_ne (value_nonneg h) fun he => h0 ?_
  exact value_injective (he.symm.trans (map_zero value).symm)

/-- The differences `σ * s (k + 1) - τ * s k` of the chain weights at `√5`, with the next one. -/
def chainPair (σ τ : Zsqrtd ((5 : ℕ) : ℤ)) :
    ℕ → Zsqrtd ((5 : ℕ) : ℤ) × Zsqrtd ((5 : ℕ) : ℤ)
  | 0 => (σ * Zsqrtd.sqrtd - τ, 4 * σ - τ * Zsqrtd.sqrtd)
  | k + 1 =>
    let p := chainPair σ τ k
    (p.2, Zsqrtd.sqrtd * p.2 - p.1)

/-- The test that two consecutive differences `a`, `b` satisfy `0 < a ≤ φ * b`. -/
def staysPositive (p : Zsqrtd ((5 : ℕ) : ℤ) × Zsqrtd ((5 : ℕ) : ℤ)) : Bool :=
  decide (Zsqrtd.Nonneg p.1 ∧ p.1 ≠ 0 ∧ Zsqrtd.Nonneg ((1 + Zsqrtd.sqrtd) * p.2 - 2 * p.1))

/-- The test that from step `N` on all differences are nonzero of the same sign. -/
def noZeroFrom (σ τ : Zsqrtd ((5 : ℕ) : ℤ)) (N : ℕ) : Bool :=
  staysPositive (chainPair σ τ N) ||
    staysPositive (-(chainPair σ τ N).1, -(chainPair σ τ N).2)

/-- The steps below `N` at which the difference vanishes. -/
def chainZeros (σ τ : Zsqrtd ((5 : ℕ) : ℤ)) (N : ℕ) : List ℕ :=
  (List.range N).filter fun k => decide ((chainPair σ τ k).1 = 0)

/-- The entries of `chainPair` are the differences of the chain weights. -/
theorem value_chainPair (σ τ : Zsqrtd ((5 : ℕ) : ℤ)) (k : ℕ) :
    value (chainPair σ τ k).1 = value σ * cheb (√5) (k + 1) - value τ * cheb (√5) k ∧
      value (chainPair σ τ k).2 =
        value σ * cheb (√5) (k + 2) - value τ * cheb (√5) (k + 1) := by
  induction k with
  | zero =>
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    constructor
    · simp only [chainPair, map_sub, map_mul, value_sqrtd, cheb_one, cheb_zero, zero_add, mul_one]
    · simp only [chainPair, map_sub, map_mul, map_ofNat, value_sqrtd, cheb_two, cheb_one,
        zero_add, h5]
      ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [chainPair, map_sub, map_mul, value_sqrtd, ih.1, ih.2]
    rw [show k + 1 + 2 = k + 1 + 1 + 1 by rfl, cheb_add_two (√5) (k + 1), cheb_add_two (√5) k]
    ring

/-- A sequence with the recursion of the chain weights at `√5` stays positive once two
consecutive values `a`, `b` have `0 < a ≤ φ * b`. -/
theorem pos_of_recursion (u : ℕ → ℝ) (hu : ∀ k, u (k + 2) = √5 * u (k + 1) - u k)
    (h0 : 0 < u 0) (h1 : 2 * u 0 ≤ (1 + √5) * u 1) (j : ℕ) :
    0 < u j ∧ 2 * u j ≤ (1 + √5) * u (j + 1) := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs : (0 : ℝ) ≤ √5 := Real.sqrt_nonneg 5
  induction j with
  | zero => exact ⟨h0, h1⟩
  | succ j ih =>
    have hpos : 0 < u (j + 1) := by
      by_contra hle
      nlinarith [ih.1, ih.2, not_lt.1 hle]
    refine ⟨hpos, ?_⟩
    rw [hu j]
    nlinarith [ih.2, hpos, h5, mul_le_mul_of_nonneg_left ih.2 (show (0 : ℝ) ≤ 1 + √5 by linarith)]

/-- After a successful test at step `N` a sequence of differences has no zero from `N` on. -/
theorem ne_zero_of_staysPositive {σ τ : Zsqrtd ((5 : ℕ) : ℤ)} {N : ℕ}
    (h : staysPositive (chainPair σ τ N) = true) {k : ℕ} (hk : N ≤ k) :
    value σ * cheb (√5) (k + 1) - value τ * cheb (√5) k ≠ 0 := by
  simp only [staysPositive, decide_eq_true_eq] at h
  obtain ⟨ha, ha0, hab⟩ := h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ((pos_of_recursion
    (fun i => value σ * cheb (√5) (N + i + 1) - value τ * cheb (√5) (N + i)) (fun i => ?_) ?_ ?_
    j).1).ne'
  · show value σ * _ - value τ * _ = _
    rw [show N + (i + 2) = N + i + 2 by rfl, show N + (i + 1) = N + i + 1 by rfl,
      show N + i + 2 + 1 = N + i + 1 + 2 by rfl, cheb_add_two (√5) (N + i + 1),
      cheb_add_two (√5) (N + i)]
    ring
  · change 0 < value σ * cheb (√5) (N + 1) - value τ * cheb (√5) N
    rw [← (value_chainPair σ τ N).1]
    exact value_pos ha ha0
  · change 2 * (value σ * cheb (√5) (N + 1) - value τ * cheb (√5) N) ≤
      (1 + √5) * (value σ * cheb (√5) (N + 2) - value τ * cheb (√5) (N + 1))
    rw [← (value_chainPair σ τ N).1, ← (value_chainPair σ τ N).2]
    have := value_nonneg hab
    simp only [map_sub, map_mul, map_add, map_one, map_ofNat, value_sqrtd] at this
    linarith

/-- Negating both coefficients negates the differences. -/
theorem chainPair_neg (σ τ : Zsqrtd ((5 : ℕ) : ℤ)) (k : ℕ) :
    chainPair (-σ) (-τ) k = (-(chainPair σ τ k).1, -(chainPair σ τ k).2) := by
  induction k with
  | zero => simp only [chainPair, Prod.mk.injEq]; constructor <;> ring
  | succ k ih => simp only [chainPair, ih, Prod.mk.injEq]; exact ⟨trivial, by ring⟩

/-- **The lengths of the chain for a fixed relation.** If the finite check succeeds at `N`, every
`k` with `σ * cheb √5 (k + 1) = τ * cheb √5 k` is one of the zeros found below `N`. -/
theorem mem_chainZeros {σ τ : Zsqrtd ((5 : ℕ) : ℤ)} {N : ℕ} (hN : noZeroFrom σ τ N = true)
    {k : ℕ} (hk : value σ * cheb (√5) (k + 1) = value τ * cheb (√5) k) :
    k ∈ chainZeros σ τ N := by
  have hzero : (chainPair σ τ k).1 = 0 := by
    refine value_injective ?_
    rw [(value_chainPair σ τ k).1, hk, sub_self, map_zero]
  refine List.mem_filter.2 ⟨List.mem_range.2 (Nat.lt_of_not_le fun hle => ?_), by
    simpa using hzero⟩
  rcases (Bool.or_eq_true _ _).mp hN with h | h
  · exact ne_zero_of_staysPositive h hle (by linarith)
  · rw [← chainPair_neg] at h
    refine ne_zero_of_staysPositive h hle ?_
    rw [map_neg, map_neg]
    linarith

end SmallIndexSubfactors.Vines
