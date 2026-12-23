/-
The boundary cycles of faces cut out by spanning arcs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Counting
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Cycles of a shift

Spanning arcs of a cabling annulus of index `α` join its `N = α n` end points on one edge to those
on the other by a shift, and around the fibre the ends are joined again by a shift on each side.
So the boundary cycles of the faces of one side are the cycles of one shift `s` of `ℤ/N`: `d` of
them, with `k` arcs each and `k d = N`, and the winding of one is `q j + t k` where `s = d j`.

## Main results

* `Manifold3.SeifertIsotopy.exists_shiftCycle`: the numbers `k`, `d`, `j`.
* `Manifold3.SeifertIsotopy.IsShiftCycle.eq_of_winding_eq_zero`: a meridional cycle has `q` arcs.
* `Manifold3.SeifertIsotopy.IsShiftCycle.dvd_half`: it has a divisor of `N / 2` of them.
* `Manifold3.SeifertIsotopy.euler_eq_zero_of_meridional`: not both sides are meridional.
* `Manifold3.SeifertIsotopy.spanning_meridional_cases`: the configurations of small genus.
-/

namespace Manifold3.SeifertIsotopy

/-- The shift by `s` of `ℤ/N` has `d` cycles of `k` points, and goes `j` times round in one. -/
structure IsShiftCycle (N : ℕ) (s : ℤ) (k d : ℕ) (j : ℤ) : Prop where
  mul_eq : k * d = N
  eq_mul : s = d * j
  isCoprime : IsCoprime j (k : ℤ)

/-- Every shift has its numbers. -/
theorem exists_shiftCycle {N : ℕ} (hN : 0 < N) (s : ℤ) :
    ∃ (k d : ℕ) (j : ℤ), 0 < k ∧ 0 < d ∧ IsShiftCycle N s k d j := by
  have hd : 0 < Int.gcd s N := Int.gcd_pos_iff.2 (Or.inr (by exact_mod_cast hN.ne'))
  obtain ⟨j, hj⟩ := Int.gcd_dvd_left s (N : ℤ)
  obtain ⟨k, hk⟩ : Int.gcd s N ∣ N := by exact_mod_cast Int.gcd_dvd_right s (N : ℤ)
  refine ⟨k, Int.gcd s N, j, Nat.pos_of_ne_zero fun h => ?_, hd,
    (Nat.mul_comm _ _).trans hk.symm, hj, ?_⟩
  · rw [h, mul_zero] at hk
    omega
  · have h1 : Int.gcd s N * Int.gcd j k = Int.gcd s N := by
      calc Int.gcd s N * Int.gcd j k
          = Int.gcd ((Int.gcd s N : ℤ) * j) ((Int.gcd s N : ℤ) * k) := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
        _ = Int.gcd s N := by
            rw [← hj, ← Nat.cast_mul, ← hk]
    exact Int.isCoprime_iff_gcd_eq_one.2 (Nat.eq_of_mul_eq_mul_left hd (h1.trans (mul_one _).symm))

variable {N : ℕ} {s : ℤ} {k d : ℕ} {j : ℤ}

/-- A meridional cycle has as many arcs as the winding of the core of the annulus. -/
theorem IsShiftCycle.eq_of_winding_eq_zero (h : IsShiftCycle N s k d j) (hk : 0 < k) {q : ℕ}
    {t : ℤ} (hq : 0 < q) (hqt : IsCoprime (q : ℤ) t) (hw : q * j + t * k = 0) :
    k = q ∧ j = -t := by
  have h1 : (k : ℤ) ∣ q := h.isCoprime.symm.dvd_of_dvd_mul_right ⟨-t, by linarith⟩
  have h2 : (q : ℤ) ∣ k := hqt.dvd_of_dvd_mul_left ⟨-j, by linarith⟩
  obtain rfl : k = q := Nat.dvd_antisymm (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨rfl, mul_left_cancel₀ (show (k : ℤ) ≠ 0 by positivity) ?_⟩
  linarith

/-- An even shift has cycles whose length divides half the points. -/
theorem IsShiftCycle.dvd_half (h : IsShiftCycle (2 * N) s k d j) (hs : Even s) : k ∣ N := by
  rcases Nat.even_or_odd d with ⟨e, rfl⟩ | hd
  · exact ⟨e, by have := h.mul_eq; rw [Nat.mul_add] at this; omega⟩
  · have hj : (2 : ℤ) ∣ j := by
      rcases Int.even_mul.1 (h.eq_mul ▸ hs) with h' | h'
      · exact absurd (by exact_mod_cast h' : Even d) (Nat.not_even_iff_odd.2 hd)
      · exact even_iff_two_dvd.1 h'
    have hk : (2 : ℤ) ∣ k := by
      have h2 : 2 ∣ k := (Nat.Coprime.dvd_mul_right
        (Nat.coprime_two_left.2 hd)).1 ⟨N, h.mul_eq⟩
      exact_mod_cast h2
    have := Int.isUnit_iff.1 (h.isCoprime.isUnit_of_dvd' hj hk)
    omega

/-- The shifts of the two sides differ by that of the fibre, so if cycles of both are meridional
then the Euler number vanishes. -/
theorem euler_eq_zero_of_meridional {α n : ℕ} {τ c c' : ℤ} (hn : 0 < n) {k' d' : ℕ} {j' : ℤ}
    (h : IsShiftCycle (α * n) (τ + n * c) k d j) (h' : IsShiftCycle (α * n) (τ + n * c') k' d' j')
    (hk : 0 < k) (hk' : 0 < k') {q r : ℕ} {t t' : ℤ} (hq : 0 < q) (hr : 0 < r)
    (hqt : IsCoprime (q : ℤ) t) (hrt : IsCoprime (r : ℤ) t') (hw : q * j + t * k = 0)
    (hw' : r * j' + t' * k' = 0) :
    (c - c') * q * r + α * (t * r - t' * q) = 0 := by
  obtain ⟨rfl, rfl⟩ := h.eq_of_winding_eq_zero hk hq hqt hw
  obtain ⟨rfl, rfl⟩ := h'.eq_of_winding_eq_zero hk' hr hrt hw'
  have e : ((k : ℤ) * d = α * n) := by exact_mod_cast h.mul_eq
  have e' : ((k' : ℤ) * d' = α * n) := by exact_mod_cast h'.mul_eq
  refine mul_left_cancel₀ (show (n : ℤ) ≠ 0 by positivity) ?_
  linear_combination (k : ℤ) * k' * h.eq_mul - (k : ℤ) * k' * h'.eq_mul - k' * t * e + k * t' * e'

/-- **The configurations of genus at most two.** With `D` faces that are discs, each owning a
cycle of the meridional side, the index and the numbers of arcs and points are one of three, and
every cycle of that side has its disc. -/
theorem spanning_meridional_cases {α m D : ℕ} {χ : ℤ} (hα : 3 ≤ α) (hm : 0 < m)
    (h : IsShiftCycle (α * (2 * m)) s k d j) (hs : Even s) (hk : 2 ≤ k) (hD : D ≤ d)
    (hχ : (-2 : ℤ) ≤ χ) (hle : χ ≤ 2 * m - α * (2 * m) + D) :
    ((α = 4 ∧ k = 2 ∧ m = 1) ∨ (α = 3 ∧ k = 2 ∧ m = 2) ∨ (α = 3 ∧ k = 3 ∧ m = 1)) ∧
      D = d ∧ χ = -2 ∧ (2 * m - α * (2 * m) + D : ℤ) = -2 := by
  have hkD : k * D ≤ α * (2 * m) := (Nat.mul_le_mul_left k hD).trans h.mul_eq.le
  have h2 : IsShiftCycle (2 * (α * m)) s k d j := by rwa [Nat.mul_left_comm] at h
  obtain ⟨hc, he⟩ := spanning_cases_of_neg_two_le hα hk hm (h2.dvd_half hs) hkD
    (hχ.trans hle)
  refine ⟨hc, le_antisymm hD ?_, by omega, he⟩
  have hd := h.mul_eq
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> push_cast at he <;> omega

end Manifold3.SeifertIsotopy
