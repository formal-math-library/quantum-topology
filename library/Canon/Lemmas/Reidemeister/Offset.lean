/-
Grid offsets that keep a finite set of parameters away from the grid.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-!
# Choosing the offset of a grid

Let `S` be a finite set of real parameters and `h > 0` a step.  Among the `S.card + 1` offsets
`q * h / (S.card + 1)`, `q = 0, …, S.card`, at least one keeps every point of `S` at distance at
least `h / (2 * (S.card + 1))` from the grid `a + h ℤ`: a point of `S` can be that close to the
grids of at most one of these offsets (`Reidemeister.exists_offset_candidate`).  All offsets
near such a one still keep `S` at distance at least `h / (2 * (2 * S.card + 1))` from their grid
(`Reidemeister.exists_offset`).
-/

namespace Reidemeister

/-- Among the offsets `q * h / (S.card + 1)`, `q ≤ S.card`, one keeps every point of the finite
set `S` at distance at least `h / (2 * (S.card + 1))` from its grid. -/
theorem exists_offset_candidate (S : Finset ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ q ∈ Finset.range (S.card + 1), ∀ s ∈ S, ∀ k : ℤ,
      h / (2 * (S.card + 1)) ≤ |s - q * h / (S.card + 1) - k * h| := by
  by_contra hcon
  push Not at hcon
  choose! φ hφ using hcon
  have hN : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
  obtain ⟨q, hq, q', hq', hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.card + 1)) (t := S)
      (f := φ) (by simp) (fun q hq => (hφ q hq).1)
  obtain ⟨k, hk⟩ := (hφ q hq).2
  obtain ⟨k', hk'⟩ := (hφ q' hq').2
  rw [← heq] at hk'
  rw [Finset.mem_range] at hq hq'
  have h1 := abs_lt.1 hk
  have h2 := abs_lt.1 hk'
  have e1 : (q : ℝ) * h / (S.card + 1) = h / (S.card + 1) * q := by ring
  have e2 : (q' : ℝ) * h / (S.card + 1) = h / (S.card + 1) * q' := by ring
  have e3 : h / (2 * ((S.card : ℝ) + 1)) = h / (S.card + 1) / 2 := by
    field_simp
  have e4 : (k : ℝ) * h = h / (S.card + 1) * (k * (S.card + 1)) := by
    field_simp
  have e5 : (k' : ℝ) * h = h / (S.card + 1) * (k' * (S.card + 1)) := by
    field_simp
  rw [e1, e3, e4] at h1
  rw [e2, e3, e5] at h2
  have hc : (0 : ℝ) < h / (S.card + 1) := div_pos hh hN
  -- the integer `q' - q + (k' - k) * (S.card + 1)` has absolute value less than one
  have h3 : h / (S.card + 1) * ((q' : ℝ) - q + (k' - k) * (S.card + 1)) < h / (S.card + 1) * 1 := by
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h4 : h / (S.card + 1) * (-1) < h / (S.card + 1) * ((q' : ℝ) - q + (k' - k) * (S.card + 1)) := by
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h5 := lt_of_mul_lt_mul_left h3 hc.le
  have h6 := lt_of_mul_lt_mul_left h4 hc.le
  have h7 : ((q' : ℤ) - q + (k' - k) * (S.card + 1) : ℤ) < 1 := by exact_mod_cast h5
  have h8 : (-1 : ℤ) < ((q' : ℤ) - q + (k' - k) * (S.card + 1) : ℤ) := by exact_mod_cast h6
  have h9 : ((q' : ℤ) - q + (k' - k) * (S.card + 1) : ℤ) = 0 := by omega
  have hq1 : (q : ℤ) < S.card + 1 := by exact_mod_cast hq
  have hq2 : (q' : ℤ) < S.card + 1 := by exact_mod_cast hq'
  have hq3 : (0 : ℤ) ≤ q := by positivity
  have hq4 : (0 : ℤ) ≤ q' := by positivity
  have h10 : k' - k = 0 := by
    by_contra hkk
    rcases lt_or_gt_of_ne hkk with hlt | hgt
    · have : (k' - k) * ((S.card : ℤ) + 1) ≤ -1 * ((S.card : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    · have : 1 * ((S.card : ℤ) + 1) ≤ (k' - k) * ((S.card : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
  rw [h10, zero_mul, add_zero] at h9
  exact hne (by omega)

/-- For a finite set `S` of parameters and a step `h > 0` there is an offset `a₀` such that every
offset `a` within some `δ > 0` of `a₀` keeps every point of `S` at distance at least
`h / (2 * (2 * S.card + 1))` from the grid `a + h ℤ`. -/
theorem exists_offset (S : Finset ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ a₀ δ : ℝ, 0 < δ ∧ ∀ a, |a - a₀| ≤ δ → ∀ s ∈ S, ∀ k : ℤ,
      h / (2 * (2 * S.card + 1)) ≤ |s - a - k * h| := by
  obtain ⟨q, -, hq⟩ := exists_offset_candidate S hh
  refine ⟨q * h / (S.card + 1), h / (4 * (2 * S.card + 1)), by positivity, ?_⟩
  intro a ha s hs k
  have hcard : 1 ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨s, hs⟩
  have h1 := hq s hs k
  have h2 : |s - q * h / (S.card + 1) - k * h| ≤ |s - a - k * h| + |a - q * h / (S.card + 1)| := by
    have : s - q * h / (S.card + 1) - k * h = (s - a - k * h) + (a - q * h / (S.card + 1)) := by ring
    rw [this]
    exact abs_add_le _ _
  have h3 : h / (2 * (2 * (S.card : ℝ) + 1)) + h / (4 * (2 * S.card + 1)) ≤
      h / (2 * (S.card + 1)) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_pos hh (show (0 : ℝ) < S.card from zero_lt_one.trans_le hcard)]
  linarith

end Reidemeister
