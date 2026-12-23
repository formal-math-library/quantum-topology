/-
Rectilinear pictures below a line, built row by row.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

/-!
# Boards of rows

A board records a partial grid picture below a height `H`: the multiset of its corners, the set of
the abscissas of the columns that are still open at the top, and a set of points at which columns
may cross rows.  Every column and every row has at most two ends.  Boards grow by one row at a
time, each end of which either closes an open column or starts a new one.

## Main definitions and results

* `LowDimensionalTopology.IsBoard`: the conditions on a board.
* `LowDimensionalTopology.IsBoard.addRow`: one new row.
* `LowDimensionalTopology.exists_between_notMem`: an unused abscissa in a gap.
-/

open Multiset

noncomputable section

namespace LowDimensionalTopology

/-- The corners `pts`, the open columns `op` and the crossing points `X` form a board of
height `H`: every column and row has at most two ends, an open column counting its top as an end,
and a column crosses a row only at a point of `X`. -/
structure IsBoard (pts : Multiset (ℝ × ℝ)) (op : Finset ℝ) (H : ℝ) (X : Set (ℝ × ℝ)) : Prop where
  /-- The corners lie below the top. -/
  le_height : ∀ P ∈ pts, P.2 ≤ H
  /-- A column has at most two ends. -/
  col_le : ∀ x, (pts.map Prod.fst).count x + (if x ∈ op then 1 else 0) ≤ 2
  /-- A row has at most two ends. -/
  row_le : ∀ y, (pts.map Prod.snd).count y ≤ 2
  /-- A closed column crosses rows only at crossing points. -/
  meet : ∀ P ∈ pts, ∀ Q ∈ pts, ∀ R ∈ pts, ∀ S ∈ pts, P.1 = Q.1 → R.2 = S.2 →
    R.1 < P.1 → P.1 < S.1 → P.2 < R.2 → R.2 < Q.2 → (P.1, R.2) ∈ X
  /-- An open column crosses rows only at crossing points. -/
  meet_open : ∀ P ∈ pts, ∀ R ∈ pts, ∀ S ∈ pts, P.1 ∈ op → R.2 = S.2 →
    R.1 < P.1 → P.1 < S.1 → P.2 < R.2 → (P.1, R.2) ∈ X

/-- The empty board. -/
theorem isBoard_zero (H : ℝ) (X : Set (ℝ × ℝ)) : IsBoard 0 ∅ H X where
  le_height := by simp
  col_le := by simp
  row_le := by simp
  meet := by simp
  meet_open := by simp

variable {pts : Multiset (ℝ × ℝ)} {op op' : Finset ℝ} {H Y l r : ℝ} {X X' : Set (ℝ × ℝ)}

/-- **One new row.**  A row at a height `Y` above the board, whose ends `l`, `r` close open columns
or start columns at unused abscissas, gives a board, once the points over the open columns
between its ends are crossing points. -/
theorem IsBoard.addRow (h : IsBoard pts op H X) (hY : H < Y) (hlr : l < r)
    (hends : ∀ e, e = l ∨ e = r → e ∈ op ∨ e ∉ pts.map Prod.fst)
    (hop : ∀ x, x ∈ op' ↔ x ∈ op ∧ x ≠ l ∧ x ≠ r ∨ (x = l ∨ x = r) ∧ x ∉ op)
    (hX : X ⊆ X') (hbetween : ∀ x ∈ op, l < x → x < r → (x, Y) ∈ X') :
    IsBoard ((l, Y) ::ₘ (r, Y) ::ₘ pts) op' Y X' where
  le_height P hP := by
    simp only [mem_cons] at hP
    rcases hP with rfl | rfl | hP
    · exact le_rfl
    · exact le_rfl
    · exact (h.le_height P hP).trans hY.le
  col_le x := by
    simp only [map_cons, count_cons]
    have h0 := h.col_le x
    by_cases hl : x = l
    · subst hl
      rcases hends x (Or.inl rfl) with ho | hno
      · have hx' : x ∉ op' := fun hx => by rcases (hop x).1 hx with h' | h' <;> tauto
        rw [if_pos ho] at h0
        rw [if_pos rfl, if_neg hlr.ne, if_neg hx']
        omega
      · rw [count_eq_zero.2 hno, if_pos rfl, if_neg hlr.ne]
        split_ifs <;> omega
    by_cases hr : x = r
    · subst hr
      rcases hends x (Or.inr rfl) with ho | hno
      · have hx' : x ∉ op' := fun hx => by rcases (hop x).1 hx with h' | h' <;> tauto
        rw [if_pos ho] at h0
        rw [if_neg hl, if_pos rfl, if_neg hx']
        omega
      · rw [count_eq_zero.2 hno, if_neg hl, if_pos rfl]
        split_ifs <;> omega
    have hiff : x ∈ op' ↔ x ∈ op := by rw [hop x]; tauto
    simp only [hl, hr, hiff, if_false] at h0 ⊢
    omega
  row_le y := by
    simp only [map_cons, count_cons]
    by_cases hy : y = Y
    · have h00 : (pts.map Prod.snd).count y = 0 := count_eq_zero.2 fun hm => by
        obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hm
        linarith [h.le_height P hP]
      simp [hy, hy ▸ h00]
    · have := h.row_le y
      simp only [hy, if_false]
      omega
  meet P hP Q hQ R hR S hS hPQ hRS h1 h2 h3 h4 := by
    simp only [mem_cons] at hP hQ hR hS
    have hQle : Q.2 ≤ Y := by
      rcases hQ with rfl | rfl | hQ
      exacts [le_rfl, le_rfl, (h.le_height _ hQ).trans hY.le]
    have hR' : R ∈ pts := by
      rcases hR with rfl | rfl | hR
      · exact absurd h4 (not_lt.2 hQle)
      · exact absurd h4 (not_lt.2 hQle)
      · exact hR
    have hS' : S ∈ pts := by
      rcases hS with rfl | rfl | hS
      · linarith [h.le_height R hR', show R.2 = Y from hRS]
      · linarith [h.le_height R hR', show R.2 = Y from hRS]
      · exact hS
    have hP' : P ∈ pts := by
      rcases hP with rfl | rfl | hP
      · exact absurd h3 (not_lt.2 ((h.le_height R hR').trans hY.le))
      · exact absurd h3 (not_lt.2 ((h.le_height R hR').trans hY.le))
      · exact hP
    rcases hQ with rfl | rfl | hQ'
    · -- the column closed at the left end
      rcases hends _ (Or.inl rfl) with ho | hno
      · exact hX (h.meet_open P hP' R hR' S hS' (hPQ ▸ ho) hRS h1 h2 h3)
      · exact absurd (Multiset.mem_map.2 ⟨P, hP', hPQ⟩) hno
    · rcases hends _ (Or.inr rfl) with ho | hno
      · exact hX (h.meet_open P hP' R hR' S hS' (hPQ ▸ ho) hRS h1 h2 h3)
      · exact absurd (Multiset.mem_map.2 ⟨P, hP', hPQ⟩) hno
    · exact hX (h.meet P hP' Q hQ' R hR' S hS' hPQ hRS h1 h2 h3 h4)
  meet_open P hP R hR S hS ho hRS h1 h2 h3 := by
    simp only [mem_cons] at hP hR hS
    have hRle : R.2 ≤ Y := by
      rcases hR with rfl | rfl | hR
      exacts [le_rfl, le_rfl, (h.le_height _ hR).trans hY.le]
    have hP' : P ∈ pts := by
      rcases hP with rfl | rfl | hP
      · exact absurd h3 (not_lt.2 hRle)
      · exact absurd h3 (not_lt.2 hRle)
      · exact hP
    -- an old column that stays open
    have hop0 : P.1 ∈ op := by
      rcases (hop _).1 ho with h' | ⟨he, hno⟩
      · exact h'.1
      · exact absurd (Multiset.mem_map_of_mem Prod.fst hP')
          ((hends _ he).resolve_left hno)
    rcases hR with rfl | rfl | hR'
    · rcases hS with rfl | rfl | hS'
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact hbetween _ hop0 h1 h2
      · linarith [h.le_height S hS', show Y = S.2 from hRS]
    · rcases hS with rfl | rfl | hS'
      · exact absurd (h1.trans h2) (not_lt.2 hlr.le)
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · linarith [h.le_height S hS', show Y = S.2 from hRS]
    · rcases hS with rfl | rfl | hS'
      · linarith [h.le_height R hR', show R.2 = Y from hRS]
      · linarith [h.le_height R hR', show R.2 = Y from hRS]
      · exact hX (h.meet_open P hP' R hR' S hS' hop0 hRS h1 h2 h3)

/-- An unused abscissa in a gap between two finite sets. -/
theorem exists_between_notMem (lo hi bad : Finset ℝ) (h : ∀ a ∈ lo, ∀ b ∈ hi, a < b) :
    ∃ x, (∀ a ∈ lo, a < x) ∧ (∀ b ∈ hi, x < b) ∧ x ∉ bad := by
  obtain ⟨u, hu, hu'⟩ : ∃ u, (∀ a ∈ lo, a ≤ u) ∧ ∀ b ∈ hi, u < b := by
    by_cases hlo : lo.Nonempty
    · exact ⟨lo.max' hlo, fun a ha => lo.le_max' a ha, fun b hb => h _ (lo.max'_mem hlo) b hb⟩
    · by_cases hhi : hi.Nonempty
      · exact ⟨hi.min' hhi - 1, fun a ha => absurd ⟨a, ha⟩ hlo,
          fun b hb => by linarith [hi.min'_le b hb]⟩
      · exact ⟨0, fun a ha => absurd ⟨a, ha⟩ hlo, fun b hb => absurd ⟨b, hb⟩ hhi⟩
  obtain ⟨v, huv, hv⟩ : ∃ v, u < v ∧ ∀ b ∈ hi, v ≤ b := by
    by_cases hhi : hi.Nonempty
    · exact ⟨hi.min' hhi, hu' _ (hi.min'_mem hhi), fun b hb => hi.min'_le b hb⟩
    · exact ⟨u + 1, by linarith, fun b hb => absurd ⟨b, hb⟩ hhi⟩
  obtain ⟨x, ⟨hux, hxv⟩, hx⟩ := ((Set.Ioo_infinite huv).sdiff bad.finite_toSet).nonempty
  exact ⟨x, fun a ha => (hu a ha).trans_lt hux, fun b hb => hxv.trans_le (hv b hb),
    by simpa using hx⟩

end LowDimensionalTopology
