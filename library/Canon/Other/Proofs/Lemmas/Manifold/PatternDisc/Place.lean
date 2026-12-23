import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Rim
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Weights
import Mathlib.Algebra.Order.Field.Power

/-!
# The places of the points of a pattern

A point of a pattern is placed on its edge in barycentric coordinates, with odds a power of two
given by its number. So the order along every edge is kept, in every tetrahedron at the edge at
once.

## Main definitions

* `Canon.TetraComplex.place`: the barycentric coordinates of a point.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V]

/-- The barycentric coordinates of the `k`-th place on an edge: the odds of the greater end are
`2 ^ k`. -/
noncomputable def place (y : Finset V × ℤ) (v : V) : ℝ :=
  if v ∈ y.1 then (if ∀ u ∈ y.1, v ≤ u then 1 else (2 : ℝ) ^ y.2) / (1 + (2 : ℝ) ^ y.2) else 0

/-- A coordinate off the edge vanishes. -/
theorem place_of_notMem {y : Finset V × ℤ} {v : V} (h : v ∉ y.1) : place y v = 0 := if_neg h

/-- A coordinate on the edge is positive. -/
theorem place_pos {y : Finset V × ℤ} {v : V} (h : v ∈ y.1) : 0 < place y v := by
  have h2 : (0 : ℝ) < 2 ^ y.2 := zpow_pos two_pos _
  rw [place, if_pos h]
  split_ifs <;> positivity

/-- Coordinates are nonnegative. -/
theorem place_nonneg (y : Finset V × ℤ) (v : V) : 0 ≤ place y v := by
  by_cases h : v ∈ y.1
  exacts [(place_pos h).le, (place_of_notMem h).ge]

/-- The two coordinates on an edge with ordered ends. -/
theorem place_pair {p q : V} (hpq : p < q) {y : Finset V × ℤ} (hy : y.1 = {p, q}) :
    place y p = 1 / (1 + (2 : ℝ) ^ y.2) ∧ place y q = (2 : ℝ) ^ y.2 / (1 + (2 : ℝ) ^ y.2) := by
  constructor
  · rw [place, if_pos (by simp [hy]), if_pos (by simp [hy, hpq.le])]
  · rw [place, if_pos (by simp [hy]), if_neg (by simp [hy, hpq.not_ge])]

/-- The coordinates of a place sum to one. -/
theorem isWeight_place {y : Finset V × ℤ} (hy : y.1.card = 2) :
    PLDisc.IsWeight y.1 (place y) where
  nonneg := place_nonneg y
  eq_zero _ := place_of_notMem
  sum_eq := by
    obtain ⟨p, q, hne, h⟩ := Finset.card_eq_two.1 hy
    wlog hpq : p < q generalizing p q
    · exact this q p hne.symm (h.trans (Finset.pair_comm p q))
        ((not_lt.1 hpq).lt_of_ne hne.symm)
    have h2 : (0 : ℝ) < 2 ^ y.2 := zpow_pos two_pos _
    rw [h, Finset.sum_pair hne, (place_pair hpq h).1, (place_pair hpq h).2, ← add_div,
      div_self (by positivity)]

/-- Of two places on an edge the one that comes first is nearer the lesser end. -/
theorem place_mul_lt {p q : V} (hpq : p < q) {y c : Finset V × ℤ} (hy : y.1 = {p, q})
    (hc : c.1 = {p, q}) (h : y.2 < c.2) : place y q * place c p < place c q * place y p := by
  have h2 : (0 : ℝ) < 2 ^ y.2 := zpow_pos two_pos _
  have h3 : (2 : ℝ) ^ y.2 < 2 ^ c.2 := zpow_lt_zpow_right₀ one_lt_two h
  rw [(place_pair hpq hy).1, (place_pair hpq hy).2, (place_pair hpq hc).1, (place_pair hpq hc).2,
    div_mul_div_comm, div_mul_div_comm, mul_comm (1 + (2 : ℝ) ^ c.2)]
  gcongr


/-- A linear form at a place has two terms. -/
theorem sum_mul_place {s : Finset V} {y : Finset V × ℤ} {u w : V} (huw : u ≠ w)
    (hy : y.1 = {u, w}) (hys : y.1 ⊆ s) (γ : V → ℝ) :
    ∑ v ∈ s, γ v * place y v = γ u * place y u + γ w * place y w := by
  rw [← Finset.sum_subset hys fun v _ hv => by rw [place_of_notMem hv, mul_zero], hy,
    Finset.sum_pair huw]

end Canon.TetraComplex
