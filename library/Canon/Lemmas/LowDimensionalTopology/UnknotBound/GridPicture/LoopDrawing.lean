/-
Corner data with a loop, drawn together.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Jog

/-!
# The drawing of a loop

In data of period `n + 1` with a loop at the parts `n - 1` and `n`, the part `n` is drawn at `0`
and the other lines are spread out.  A further part `n + 1`, reached by a jog in the row `3 τ`,
stands at `-5 σ`; the row `n` is drawn at `y`.  Here `σ` and `τ` are the sides on which the part
`n - 1` and its first end lie.

* `LowDimensionalTopology.GridPicture.IsLoop`: data with a loop.
* `LowDimensionalTopology.GridPicture.loopColumns`, `loopRows`, `stairColumns`: the drawing.
* `LowDimensionalTopology.GridPicture.IsLoop.order_stairColumns`, `order_loopRows`: it keeps the orders.
-/

open Grid.RoundStair

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K y : ℝ} {a' b' : ℤ → ℝ} {r s : ℤ}

/-- The part `n - 1` of the data of period `n + 1` is short, between neighbouring rows, the part
`n` stands in the neighbouring column on the side of the part `n - 2`, and it crosses the row
between the parts `n - 2` and `n - 1`. -/
structure IsLoop (n : ℕ) (K : ℝ) (a' b' : ℤ → ℝ) : Prop where
  two_le : 2 ≤ n
  corners : IsCorners (n + 1) K a' b'
  fst_between : Strictly (a' n) (a' (n - 2)) (a' (n - 1))
  snd_between : Strictly (b' (n - 1)) (b' n) (b' 0)
  no_col : ∀ q : ℤ, 0 ≤ q → q + 1 < n → ¬ Strictly (a' q) (a' (n - 1)) (a' n)
  no_row : ∀ q : ℤ, 0 ≤ q → q + 1 < n → ¬ Strictly (b' q) (b' (n - 1)) (b' n)

/-- The side of `f (n - 1)` seen from `f n`. -/
noncomputable def loopSide (n : ℕ) (f : ℤ → ℝ) : ℝ := if f n < f (n - 1) then 1 else -1

/-- The columns of the drawing. -/
noncomputable def loopColumns (n : ℕ) (a' : ℤ → ℝ) (r : ℤ) : ℝ :=
  if r + 1 < n then 20 * (a' r - a' n)
  else if r + 1 = n then loopSide n a' else if r = n then 0 else -5 * loopSide n a'

/-- The rows of the drawing, with the row `n` at `y`. -/
noncomputable def loopRows (n : ℕ) (b' : ℤ → ℝ) (y : ℝ) (r : ℤ) : ℝ :=
  if r + 1 < n then 20 * (b' r - b' (n - 1))
  else if r + 1 = n then 0 else if r = n then y else 3 * loopSide n b'

/-- The columns with the part `n` left out. -/
noncomputable def stairColumns (n : ℕ) (a' : ℤ → ℝ) (r : ℤ) : ℝ :=
  if r = n then -5 * loopSide n a' else loopColumns n a' r

/-- A side is one or minus one. -/
theorem loopSide_cases (n : ℕ) (f : ℤ → ℝ) : loopSide n f = 1 ∨ loopSide n f = -1 := by
  unfold loopSide
  split_ifs <;> simp

/-- The named values of the drawing. -/
theorem loopColumns_named (n : ℕ) (a' : ℤ → ℝ) : loopColumns n a' (n - 1) = loopSide n a' ∧
    loopColumns n a' n = 0 ∧ loopColumns n a' (n + 1) = -5 * loopSide n a' ∧
    stairColumns n a' (n - 1) = loopSide n a' ∧ stairColumns n a' n = -5 * loopSide n a' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [stairColumns, loopColumns] <;> split_ifs <;>
    first | rfl | omega

/-- The named rows of the drawing. -/
theorem loopRows_named (n : ℕ) (b' : ℤ → ℝ) (y : ℝ) : loopRows n b' y (n - 1) = 0 ∧
    loopRows n b' y n = y ∧ loopRows n b' y (n + 1) = 3 * loopSide n b' := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [loopRows] <;> split_ifs <;> first | rfl | omega

/-- A number at least one away from two neighbours, between which it does not lie, is beyond
both. -/
theorem beyond_of_not_strictly {x u v : ℝ} (hu : 1 ≤ |x - u|) (hv : 1 ≤ |x - v|)
    (h : ¬ Strictly x u v) : x + 1 ≤ u ∧ x + 1 ≤ v ∨ u + 1 ≤ x ∧ v + 1 ≤ x := by
  rcases le_abs.1 hu with g | g <;> rcases le_abs.1 hv with g' | g'
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact absurd (Or.inl ⟨by linarith, by linarith⟩) h
  · exact absurd (Or.inr ⟨by linarith, by linarith⟩) h
  · exact Or.inl ⟨by linarith, by linarith⟩

namespace IsLoop

/-- The parts of a period stand one apart. -/
theorem sep (h : IsLoop n K a' b') (r0 : 0 ≤ r) (r1 : r ≤ n) (s0 : 0 ≤ s) (s1 : s ≤ n)
    (hne : r ≠ s) : 1 ≤ |a' r - a' s| ∧ 1 ≤ |b' r - b' s| := by
  constructor <;> by_contra hlt <;> rw [not_le] at hlt
  · have := Int.eq_zero_of_abs_lt_dvd (h.corners.sep_fst _ _ hlt)
      (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  · have := Int.eq_zero_of_abs_lt_dvd (h.corners.sep_snd _ _ hlt)
      (abs_lt.2 ⟨by omega, by omega⟩)
    omega

/-- The side of the part `n - 1`. -/
theorem side_fst (h : IsLoop n K a' b') :
    loopSide n a' = 1 ∧ a' n + 1 ≤ a' (n - 1) ∧ a' (n - 2) < a' n ∨
      loopSide n a' = -1 ∧ a' (n - 1) + 1 ≤ a' n ∧ a' n < a' (n - 2) := by
  have h2 := h.two_le
  have hs := (h.sep (r := (n : ℤ)) (s := n - 1) (by omega) le_rfl (by omega) (by omega)
    (by omega)).1
  rcases h.fst_between with ⟨g, g'⟩ | ⟨g, g'⟩
  · refine Or.inl ⟨if_pos g', ?_, g⟩
    rcases le_abs.1 hs with e | e <;> linarith
  · refine Or.inr ⟨if_neg (not_lt.2 g.le), ?_, g'⟩
    rcases le_abs.1 hs with e | e <;> linarith

/-- The side of the row `n - 1`. -/
theorem side_snd (h : IsLoop n K a' b') :
    loopSide n b' = 1 ∧ b' n + 1 ≤ b' (n - 1) ∧ b' (n - 1) + 1 ≤ b' 0 ∨
      loopSide n b' = -1 ∧ b' (n - 1) + 1 ≤ b' n ∧ b' 0 + 1 ≤ b' (n - 1) := by
  have h2 := h.two_le
  have hs := (h.sep (r := (n : ℤ)) (s := n - 1) (by omega) le_rfl (by omega) (by omega)
    (by omega)).2
  have hs' := (h.sep (r := (n : ℤ) - 1) (s := 0) (by omega) (by omega) le_rfl (by omega)
    (by omega)).2
  rcases h.snd_between with ⟨g, g'⟩ | ⟨g, g'⟩
  · refine Or.inl ⟨if_pos g, ?_, ?_⟩
    · rcases le_abs.1 hs with e | e <;> linarith
    · rcases le_abs.1 hs' with e | e <;> linarith
  · refine Or.inr ⟨if_neg (not_lt.2 g'.le), ?_, ?_⟩
    · rcases le_abs.1 hs with e | e <;> linarith
    · rcases le_abs.1 hs' with e | e <;> linarith

/-- The other columns are drawn far from the loop, on their own side. -/
theorem far_fst (h : IsLoop n K a' b') (r0 : 0 ≤ r) (r1 : r + 1 < n) :
    loopColumns n a' r = 20 * (a' r - a' n) ∧ stairColumns n a' r = 20 * (a' r - a' n) ∧
      (20 * (a' r - a' n) ≤ -20 ∧ a' r + 1 ≤ a' (n - 1) ∨
        20 ≤ 20 * (a' r - a' n) ∧ a' (n - 1) + 1 ≤ a' r) := by
  refine ⟨if_pos r1, (if_neg (by omega)).trans (if_pos r1), ?_⟩
  rcases beyond_of_not_strictly
    (h.sep r0 (by omega) (by omega) (by omega) (by omega : r ≠ n - 1)).1
    (h.sep r0 (by omega) (by omega) le_rfl (by omega)).1 (h.no_col r r0 r1) with ⟨g, g'⟩ | ⟨g, g'⟩
  · exact Or.inl ⟨by linarith, g⟩
  · exact Or.inr ⟨by linarith, g⟩

/-- The other rows are drawn far from the loop, on their own side. -/
theorem far_snd (h : IsLoop n K a' b') (y : ℝ) (r0 : 0 ≤ r) (r1 : r + 1 < n) :
    loopRows n b' y r = 20 * (b' r - b' (n - 1)) ∧
      (20 * (b' r - b' (n - 1)) ≤ -20 ∧ b' r + 1 ≤ b' n ∨
        20 ≤ 20 * (b' r - b' (n - 1)) ∧ b' n + 1 ≤ b' r) := by
  refine ⟨if_pos r1, ?_⟩
  rcases beyond_of_not_strictly
    (h.sep r0 (by omega) (by omega) (by omega) (by omega : r ≠ n - 1)).2
    (h.sep r0 (by omega) (by omega) le_rfl (by omega)).2 (h.no_row r r0 r1) with ⟨g, g'⟩ | ⟨g, g'⟩
  · exact Or.inl ⟨by linarith, g'⟩
  · exact Or.inr ⟨by linarith, g'⟩

/-- The other lines are at least five from zero. -/
theorem five_le (h : IsLoop n K a' b') (y : ℝ) (r0 : 0 ≤ r) (r1 : r + 1 < n) :
    5 ≤ |loopColumns n a' r| ∧ 5 ≤ |loopRows n b' y r| := by
  obtain ⟨e, -, f⟩ := h.far_fst r0 r1
  obtain ⟨e', f'⟩ := h.far_snd y r0 r1
  rw [e, e']
  constructor
  · rcases f with ⟨g, -⟩ | ⟨g, -⟩ <;> rw [le_abs] <;> [right; left] <;> linarith
  · rcases f' with ⟨g, -⟩ | ⟨g, -⟩ <;> rw [le_abs] <;> [right; left] <;> linarith

/-- **The staircase keeps the order of the columns.** -/
theorem order_stairColumns (h : IsLoop n K a' b') (r0 : 0 ≤ r) (r1 : r ≤ n) (s0 : 0 ≤ s)
    (s1 : s ≤ n) : a' r < a' s ↔ stairColumns n a' r < stairColumns n a' s := by
  have h2 := h.two_le
  obtain ⟨-, -, -, e1, e2⟩ := loopColumns_named n a'
  have side := h.side_fst
  rcases (by omega : r + 1 < n ∨ r = n - 1 ∨ r = n) with g | rfl | rfl <;>
    rcases (by omega : s + 1 < n ∨ s = n - 1 ∨ s = n) with g' | rfl | rfl
  · rw [(h.far_fst r0 g).2.1, (h.far_fst s0 g').2.1]
    constructor <;> intro <;> linarith
  · obtain ⟨-, e, f⟩ := h.far_fst r0 g
    rw [e, e1]
    rcases side with ⟨v, w, -⟩ | ⟨v, w, -⟩ <;> rcases f with ⟨u, u'⟩ | ⟨u, u'⟩ <;> rw [v] <;>
      constructor <;> intro <;> linarith
  · obtain ⟨-, e, f⟩ := h.far_fst r0 g
    rw [e, e2]
    rcases side with ⟨v, w, -⟩ | ⟨v, w, -⟩ <;> rcases f with ⟨u, u'⟩ | ⟨u, u'⟩ <;> rw [v] <;>
      constructor <;> intro <;> linarith
  · obtain ⟨-, e, f⟩ := h.far_fst s0 g'
    rw [e, e1]
    rcases side with ⟨v, w, -⟩ | ⟨v, w, -⟩ <;> rcases f with ⟨u, u'⟩ | ⟨u, u'⟩ <;> rw [v] <;>
      constructor <;> intro <;> linarith
  · simp
  · rw [e1, e2]
    rcases side with ⟨v, w, -⟩ | ⟨v, w, -⟩ <;> rw [v] <;> constructor <;> intro <;> linarith
  · obtain ⟨-, e, f⟩ := h.far_fst s0 g'
    rw [e, e2]
    rcases side with ⟨v, w, -⟩ | ⟨v, w, -⟩ <;> rcases f with ⟨u, u'⟩ | ⟨u, u'⟩ <;> rw [v] <;>
      constructor <;> intro <;> linarith
  · rw [e1, e2]
    rcases side with ⟨v, w, -⟩ | ⟨v, w, -⟩ <;> rw [v] <;> constructor <;> intro <;> linarith
  · simp

/-- **The drawing keeps the order of the rows**, of all if the row `n` is at `-2 τ`. -/
theorem order_loopRows (h : IsLoop n K a' b') (r0 : 0 ≤ r) (r1 : r ≤ n) (s0 : 0 ≤ s)
    (s1 : s ≤ n) (hy : y = -2 * loopSide n b' ∨ r < n ∧ s < n) :
    b' r < b' s ↔ loopRows n b' y r < loopRows n b' y s := by
  have h2 := h.two_le
  obtain ⟨e1, e2, -⟩ := loopRows_named n b' y
  have side := h.side_snd
  rcases (by omega : r + 1 < n ∨ r = n - 1 ∨ r = n) with g | rfl | rfl <;>
    rcases (by omega : s + 1 < n ∨ s = n - 1 ∨ s = n) with g' | rfl | rfl
  · rw [(h.far_snd y r0 g).1, (h.far_snd y s0 g').1]
    constructor <;> intro <;> linarith
  · rw [(h.far_snd y r0 g).1, e1]
    constructor <;> intro <;> linarith
  · obtain ⟨e, f⟩ := h.far_snd y r0 g
    rw [e, e2, hy.resolve_right (by omega)]
    rcases side with ⟨v, w, -⟩ | ⟨v, w, -⟩ <;> rcases f with ⟨u, u'⟩ | ⟨u, u'⟩ <;> rw [v] <;>
      constructor <;> intro <;> linarith
  · rw [(h.far_snd y s0 g').1, e1]
    constructor <;> intro <;> linarith
  · simp
  · rw [e1, e2, hy.resolve_right (by omega)]
    rcases side with ⟨v, w, -⟩ | ⟨v, w, -⟩ <;> rw [v] <;> constructor <;> intro <;> linarith
  · obtain ⟨e, f⟩ := h.far_snd y s0 g'
    rw [e, e2, hy.resolve_right (by omega)]
    rcases side with ⟨v, w, -⟩ | ⟨v, w, -⟩ <;> rcases f with ⟨u, u'⟩ | ⟨u, u'⟩ <;> rw [v] <;>
      constructor <;> intro <;> linarith
  · rw [e1, e2, hy.resolve_right (by omega)]
    rcases side with ⟨v, w, -⟩ | ⟨v, w, -⟩ <;> rw [v] <;> constructor <;> intro <;> linarith
  · simp

/-- Two values of the drawing are one apart. -/
theorem sep_drawing (h : IsLoop n K a' b')
    (hy : y = loopSide n b' ∨ y = -2 * loopSide n b') (r0 : 0 ≤ r) (rs : r < s) (s1 : s ≤ n + 1) :
    1 ≤ |loopColumns n a' r - loopColumns n a' s| ∧
      1 ≤ |loopRows n b' y r - loopRows n b' y s| := by
  obtain ⟨c1, c2, c3, -, -⟩ := loopColumns_named n a'
  obtain ⟨d1, d2, d3⟩ := loopRows_named n b' y
  have sa : |loopSide n a'| = 1 ∧ |-5 * loopSide n a'| = 5 := by
    rcases loopSide_cases n a' with e | e <;> rw [e] <;> norm_num
  have sb : |y| ≤ 2 ∧ |3 * loopSide n b'| = 3 := by
    rcases loopSide_cases n b' with e | e <;> rcases hy with rfl | rfl <;> rw [e] <;> norm_num
  rcases (by omega : r + 1 < n ∨ r = n - 1 ∨ r = n) with g | rfl | rfl
  · rcases (by omega : s + 1 < n ∨ s = n - 1 ∨ s = n ∨ s = n + 1) with g' | g'
    · rw [(h.far_fst r0 g).1, (h.far_fst (by omega) g').1, (h.far_snd y r0 g).1,
        (h.far_snd y (by omega) g').1, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 20), sub_sub_sub_cancel_right,
        sub_sub_sub_cancel_right]
      obtain ⟨e₁, e₂⟩ := h.sep r0 (by omega) (by omega : (0 : ℤ) ≤ s) (by omega) rs.ne
      constructor <;> linarith
    · obtain ⟨f₁, f₂⟩ := h.five_le y r0 g
      have far : 20 ≤ |loopColumns n a' r| ∧ 20 ≤ |loopRows n b' y r| := by
        obtain ⟨e, -, f⟩ := h.far_fst r0 g
        obtain ⟨e', f'⟩ := h.far_snd y r0 g
        rw [e, e']
        constructor
        · rcases f with ⟨v, -⟩ | ⟨v, -⟩ <;> rw [le_abs] <;> [right; left] <;> linarith
        · rcases f' with ⟨v, -⟩ | ⟨v, -⟩ <;> rw [le_abs] <;> [right; left] <;> linarith
      have small : |loopColumns n a' s| ≤ 5 ∧ |loopRows n b' y s| ≤ 3 := by
        rcases g' with rfl | rfl | rfl
        · rw [c1, d1, sa.1, abs_zero]; norm_num
        · rw [c2, d2, abs_zero]; exact ⟨by norm_num, by linarith [sb.1]⟩
        · rw [c3, d3, sa.2, sb.2]; norm_num
      have := abs_sub_abs_le_abs_sub (loopColumns n a' r) (loopColumns n a' s)
      have := abs_sub_abs_le_abs_sub (loopRows n b' y r) (loopRows n b' y s)
      constructor <;> linarith [far.1, far.2, small.1, small.2]
  all_goals
    rcases (by omega : s = n ∨ s = n + 1) with rfl | rfl
  all_goals first
    | omega
    | (rw [c1, c2, d1, d2]
       rcases loopSide_cases n a' with u | u <;> rcases loopSide_cases n b' with v | v <;>
         rcases hy with rfl | rfl <;> rw [u, v] <;> norm_num)
    | (rw [c1, c3, d1, d3]
       rcases loopSide_cases n a' with u | u <;> rcases loopSide_cases n b' with v | v <;>
         rw [u, v] <;> norm_num)
    | (rw [c2, c3, d2, d3]
       rcases loopSide_cases n a' with u | u <;> rcases loopSide_cases n b' with v | v <;>
         rcases hy with rfl | rfl <;> rw [u, v] <;> norm_num)

end IsLoop

end LowDimensionalTopology.GridPicture
