/-
The period of a curve in normal position from the signs of its wall crossings.
-/
import Canon.Lemmas.Skein.Punctured.ArcSignRules

/-!
# The period of a curve in normal position

Along an arc of a curve in normal position the sign of the wall crossing is kept, except along
the arcs round a corner `(0, 0)` or `(1, 1)` of the unit square, where it changes; the sign
counted negatively on the horizontal walls is kept except along the arcs round a corner `(1, 0)`
or `(0, 1)`.  The period of the curve is the sum of the signs of the crossings of the vertical
walls and of the horizontal walls.  Hence a curve all of whose corner arcs are of one kind has as
many wall points as the sum of the absolute values of the coordinates of its period, and the
corner arcs of one kind go alternately round the two corners of that kind.

## Main definitions

* `Skein.Punctured.IsCorner00`, `IsCorner11`, `IsCorner10`, `IsCorner01`: the arc between two
  wall parameters goes round the corner `(0, 0)`, `(1, 1)`, `(1, 0)`, `(0, 1)` of its unit square.
* `Skein.Punctured.sideSign`: the sign of a wall crossing, counted negatively on the horizontal
  walls.

## Main results

* `Skein.Punctured.IsNormal.arc_cases`: what an arc does to the two signs, and round which
  corner it goes.
* `Skein.Punctured.IsNormal.period_of_no_beta`, `Skein.Punctured.IsNormal.period_of_no_alpha`:
  the period and the number of wall points of a curve with corner arcs of one kind only.
* `Skein.Punctured.IsNormal.exists_isCorner00_isCorner11`,
  `Skein.Punctured.IsNormal.exists_isCorner10_isCorner01`: corner arcs of one kind go round both
  corners of that kind.
-/

noncomputable section

namespace Skein.Punctured

open Set

/-- The arc of `c` between the wall parameters `a` and `b` joins a vertical and a horizontal
wall round the corner `(0, 0)` of its unit square: the point on the horizontal wall lies to the
right of and below the point on the vertical wall. -/
def IsCorner00 (c : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  (IsVert c a ∧ IsHoriz c b ∧ (c a).1 < (c b).1 ∧ (c b).2 < (c a).2) ∨
    (IsHoriz c a ∧ IsVert c b ∧ (c b).1 < (c a).1 ∧ (c a).2 < (c b).2)

/-- The arc of `c` between the wall parameters `a` and `b` joins a vertical and a horizontal
wall round the corner `(1, 1)` of its unit square: the point on the horizontal wall lies to the
left of and above the point on the vertical wall. -/
def IsCorner11 (c : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  (IsVert c a ∧ IsHoriz c b ∧ (c b).1 < (c a).1 ∧ (c a).2 < (c b).2) ∨
    (IsHoriz c a ∧ IsVert c b ∧ (c a).1 < (c b).1 ∧ (c b).2 < (c a).2)

/-- The arc of `c` between the wall parameters `a` and `b` joins a vertical and a horizontal
wall round the corner `(1, 0)` of its unit square: the point on the horizontal wall lies to the
left of and below the point on the vertical wall. -/
def IsCorner10 (c : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  (IsVert c a ∧ IsHoriz c b ∧ (c b).1 < (c a).1 ∧ (c b).2 < (c a).2) ∨
    (IsHoriz c a ∧ IsVert c b ∧ (c a).1 < (c b).1 ∧ (c a).2 < (c b).2)

/-- The arc of `c` between the wall parameters `a` and `b` joins a vertical and a horizontal
wall round the corner `(0, 1)` of its unit square: the point on the horizontal wall lies to the
right of and above the point on the vertical wall. -/
def IsCorner01 (c : ℝ → ℝ × ℝ) (a b : ℝ) : Prop :=
  (IsVert c a ∧ IsHoriz c b ∧ (c a).1 < (c b).1 ∧ (c a).2 < (c b).2) ∨
    (IsHoriz c a ∧ IsVert c b ∧ (c b).1 < (c a).1 ∧ (c b).2 < (c a).2)

variable {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}

/-! ### Corner arcs and the two kinds of arcs between a vertical and a horizontal wall -/

/-- An arc round the corner `(0, 0)` is an arc of the first kind. -/
theorem IsCorner00.isAlpha {a b : ℝ} (h : IsCorner00 c a b) : IsAlpha c a b := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h2, mul_pos (sub_pos.2 h3) (sub_pos.2 h4)⟩
  · exact Or.inr ⟨h1, h2, mul_pos (sub_pos.2 h3) (sub_pos.2 h4)⟩

/-- An arc round the corner `(1, 1)` is an arc of the first kind. -/
theorem IsCorner11.isAlpha {a b : ℝ} (h : IsCorner11 c a b) : IsAlpha c a b := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h2, mul_pos_of_neg_of_neg (sub_neg.2 h3) (sub_neg.2 h4)⟩
  · exact Or.inr ⟨h1, h2, mul_pos_of_neg_of_neg (sub_neg.2 h3) (sub_neg.2 h4)⟩

/-- An arc round the corner `(1, 0)` is an arc of the second kind. -/
theorem IsCorner10.isBeta {a b : ℝ} (h : IsCorner10 c a b) : IsBeta c a b := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h2, mul_neg_of_neg_of_pos (sub_neg.2 h3) (sub_pos.2 h4)⟩
  · exact Or.inr ⟨h1, h2, mul_neg_of_neg_of_pos (sub_neg.2 h3) (sub_pos.2 h4)⟩

/-- An arc round the corner `(0, 1)` is an arc of the second kind. -/
theorem IsCorner01.isBeta {a b : ℝ} (h : IsCorner01 c a b) : IsBeta c a b := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h2, mul_neg_of_pos_of_neg (sub_pos.2 h3) (sub_neg.2 h4)⟩
  · exact Or.inr ⟨h1, h2, mul_neg_of_pos_of_neg (sub_pos.2 h3) (sub_neg.2 h4)⟩

/-! ### The sign of a wall crossing -/

/-- The velocity of a lifted curve is periodic. -/
theorem IsPLoop.deriv_add_one (hc : IsPLoop c w) (s : ℝ) : deriv c (s + 1) = deriv c s := by
  have h1 : (fun t => c (t + 1)) = fun t => c t + ((w.1 : ℝ), (w.2 : ℝ)) := funext hc.2.1
  have h2 := deriv_comp_add_const c 1 s
  rw [h1, deriv_add_const] at h2
  exact h2.symm

/-- The direction of the wall crossings of a lifted curve is periodic. -/
theorem IsPLoop.wallSign_add_one (hc : IsPLoop c w) (s : ℝ) :
    wallSign c (s + 1) = wallSign c s := by
  unfold wallSign
  rw [hc.deriv_add_one]
  by_cases hv : IsVert c s
  · rw [if_pos hv, if_pos ((hc.isVert_add_one s).2 hv)]
  · rw [if_neg hv, if_neg fun h => hv ((hc.isVert_add_one s).1 h)]

open Classical in
/-- The direction in which the curve `c` crosses the wall at a wall parameter `s`, counted
negatively on the horizontal walls. -/
def sideSign (c : ℝ → ℝ × ℝ) (s : ℝ) : ℤ :=
  if IsVert c s then wallSign c s else -wallSign c s

/-- On a vertical wall the two signs agree. -/
theorem sideSign_of_isVert {s : ℝ} (hv : IsVert c s) : sideSign c s = wallSign c s := by
  rw [sideSign, if_pos hv]

/-- Off the vertical walls the two signs are opposite. -/
theorem sideSign_of_not_isVert {s : ℝ} (hv : ¬ IsVert c s) : sideSign c s = -wallSign c s := by
  rw [sideSign, if_neg hv]

/-- The sign counted negatively on the horizontal walls is `1` or `-1`. -/
theorem sideSign_eq_one_or (c : ℝ → ℝ × ℝ) (s : ℝ) : sideSign c s = 1 ∨ sideSign c s = -1 := by
  by_cases hv : IsVert c s
  · rw [sideSign_of_isVert hv]
    exact wallSign_eq_one_or c s
  · rw [sideSign_of_not_isVert hv]
    rcases wallSign_eq_one_or c s with h | h <;> simp [h]

/-- The sign counted negatively on the horizontal walls is periodic along a lifted curve. -/
theorem IsPLoop.sideSign_add_one (hc : IsPLoop c w) (s : ℝ) :
    sideSign c (s + 1) = sideSign c s := by
  by_cases hv : IsVert c s
  · rw [sideSign_of_isVert hv, sideSign_of_isVert ((hc.isVert_add_one s).2 hv),
      hc.wallSign_add_one]
  · rw [sideSign_of_not_isVert hv,
      sideSign_of_not_isVert fun h => hv ((hc.isVert_add_one s).1 h), hc.wallSign_add_one]

/-! ### The ends of an arc -/

/-- A point of an arc of a curve in normal position which is not on a vertical wall lies
strictly between the two vertical sides of the unit square of the arc. -/
theorem IsNormal.fst_sub_floor_mem_Ioo (h : IsNormal N c w) (k : ℤ) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N)) (hv : ¬ IsVert c s) :
    (c s).1 - ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ ∈ Ioo (0 : ℝ) 1 := by
  have h1 := h.sub_cellOf_mem_Icc k hs
  have h2 : (0 : ℝ) ≤ (c s).1 - ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ := h1.1.1
  have h3 : (c s).1 - ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ ≤ 1 := h1.2.1
  refine ⟨lt_of_le_of_ne h2 fun h0 => hv ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋, by linarith⟩,
    lt_of_le_of_ne h3 fun h0 => hv ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ + 1, ?_⟩⟩
  push_cast
  linarith

/-- A point of an arc of a curve in normal position which is not on a horizontal wall lies
strictly between the two horizontal sides of the unit square of the arc. -/
theorem IsNormal.snd_sub_floor_mem_Ioo (h : IsNormal N c w) (k : ℤ) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N)) (hv : ¬ IsHoriz c s) :
    (c s).2 - ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ ∈ Ioo (0 : ℝ) 1 := by
  have h1 := h.sub_cellOf_mem_Icc k hs
  have h2 : (0 : ℝ) ≤ (c s).2 - ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ := h1.1.2
  have h3 : (c s).2 - ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ ≤ 1 := h1.2.2
  refine ⟨lt_of_le_of_ne h2 fun h0 => hv ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋, by linarith⟩,
    lt_of_le_of_ne h3 fun h0 => hv ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ + 1, ?_⟩⟩
  push_cast
  linarith

/-- The parameter `k / N` comes before the parameter `(k + 1) / N`. -/
theorem IsNormal.div_lt_add_one_div (h : IsNormal N c w) (k : ℤ) :
    (k : ℝ) / N < ((k : ℝ) + 1) / N :=
  (div_lt_div_iff_of_pos_right (Nat.cast_pos.2 h.1)).2 (by linarith)

/-- The direction of the wall crossings at the two ends of an arc between two vertical walls is
the same: the arc does not return to the wall it left. -/
theorem IsNormal.wallSign_eq_of_isVV (h : IsNormal N c w) (k : ℤ)
    (hk : IsVV c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) :
    wallSign c (((k : ℝ) + 1) / N) = wallSign c ((k : ℝ) / N) := by
  have hret : (c ((k : ℝ) / N)).1 ≠ (c (((k : ℝ) + 1) / N)).1 := fun e => by
    obtain ⟨m, hm⟩ := hk.1
    exact h.2.2.2.2 ⟨_, _, h.div_lt_add_one_div k, fun s hs => h.not_isWall k hs,
      Or.inl ⟨m, hm, e ▸ hm⟩⟩
  rcases h.start_isVert k hk.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h.end_isVert k hk.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h2, h4]
  · exact absurd (h1.trans h3.symm) hret
  · exact absurd (h1.trans h3.symm) hret
  · rw [h2, h4]

/-- The direction of the wall crossings at the two ends of an arc between two horizontal walls
is the same: the arc does not return to the wall it left. -/
theorem IsNormal.wallSign_eq_of_isHH (h : IsNormal N c w) (k : ℤ)
    (hk : IsHH c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) :
    wallSign c (((k : ℝ) + 1) / N) = wallSign c ((k : ℝ) / N) := by
  have hret : (c ((k : ℝ) / N)).2 ≠ (c (((k : ℝ) + 1) / N)).2 := fun e => by
    obtain ⟨m, hm⟩ := hk.1
    exact h.2.2.2.2 ⟨_, _, h.div_lt_add_one_div k, fun s hs => h.not_isWall k hs,
      Or.inr ⟨m, hm, e ▸ hm⟩⟩
  rcases h.start_isHoriz k hk.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h.end_isHoriz k hk.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h2, h4]
  · exact absurd (h1.trans h3.symm) hret
  · exact absurd (h1.trans h3.symm) hret
  · rw [h2, h4]

/-- The four ways in which an arc of a curve in normal position goes from a vertical to a
horizontal wall, each with the directions of the two wall crossings: from the left to the bottom
side of its square, round the corner `(0, 0)`; from the right to the top side, round `(1, 1)`;
from the left to the top side, round `(0, 1)`; from the right to the bottom side, round
`(1, 0)`. -/
theorem IsNormal.vert_horiz_cases (h : IsNormal N c w) (k : ℤ)
    (hva : IsVert c ((k : ℝ) / N)) (hhb : IsHoriz c (((k : ℝ) + 1) / N)) :
    (wallSign c ((k : ℝ) / N) = 1 ∧ wallSign c (((k : ℝ) + 1) / N) = -1 ∧
        IsCorner00 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∨
      (wallSign c ((k : ℝ) / N) = -1 ∧ wallSign c (((k : ℝ) + 1) / N) = 1 ∧
        IsCorner11 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∨
      (wallSign c ((k : ℝ) / N) = 1 ∧ wallSign c (((k : ℝ) + 1) / N) = 1 ∧
        IsCorner01 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∨
      (wallSign c ((k : ℝ) / N) = -1 ∧ wallSign c (((k : ℝ) + 1) / N) = -1 ∧
        IsCorner10 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) := by
  have hab := h.div_lt_add_one_div k
  have hx := h.fst_sub_floor_mem_Ioo k (right_mem_Icc.2 hab.le)
    fun hv => h.2.1.not_isVert_and_isHoriz _ ⟨hv, hhb⟩
  have hy := h.snd_sub_floor_mem_Ioo k (left_mem_Icc.2 hab.le)
    fun hh => h.2.1.not_isVert_and_isHoriz _ ⟨hva, hh⟩
  rcases h.start_isVert k hva with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h.end_isHoriz k hhb with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h4, Or.inl ⟨hva, hhb, by linarith [hx.1],
      by linarith [hy.2]⟩⟩))
  · exact Or.inl ⟨h2, h4, Or.inl ⟨hva, hhb, by linarith [hx.1], by linarith [hy.1]⟩⟩
  · exact Or.inr (Or.inl ⟨h2, h4, Or.inl ⟨hva, hhb, by linarith [hx.2], by linarith [hy.2]⟩⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h4, Or.inl ⟨hva, hhb, by linarith [hx.2],
      by linarith [hy.1]⟩⟩))

/-- The four ways in which an arc of a curve in normal position goes from a horizontal to a
vertical wall, each with the directions of the two wall crossings: from the bottom to the left
side of its square, round the corner `(0, 0)`; from the top to the right side, round `(1, 1)`;
from the top to the left side, round `(0, 1)`; from the bottom to the right side, round
`(1, 0)`. -/
theorem IsNormal.horiz_vert_cases (h : IsNormal N c w) (k : ℤ)
    (hha : IsHoriz c ((k : ℝ) / N)) (hvb : IsVert c (((k : ℝ) + 1) / N)) :
    (wallSign c ((k : ℝ) / N) = 1 ∧ wallSign c (((k : ℝ) + 1) / N) = -1 ∧
        IsCorner00 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∨
      (wallSign c ((k : ℝ) / N) = -1 ∧ wallSign c (((k : ℝ) + 1) / N) = 1 ∧
        IsCorner11 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∨
      (wallSign c ((k : ℝ) / N) = -1 ∧ wallSign c (((k : ℝ) + 1) / N) = -1 ∧
        IsCorner01 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∨
      (wallSign c ((k : ℝ) / N) = 1 ∧ wallSign c (((k : ℝ) + 1) / N) = 1 ∧
        IsCorner10 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) := by
  have hab := h.div_lt_add_one_div k
  have hx := h.fst_sub_floor_mem_Ioo k (left_mem_Icc.2 hab.le)
    fun hv => h.2.1.not_isVert_and_isHoriz _ ⟨hv, hha⟩
  have hy := h.snd_sub_floor_mem_Ioo k (right_mem_Icc.2 hab.le)
    fun hh => h.2.1.not_isVert_and_isHoriz _ ⟨hvb, hh⟩
  rcases h.start_isHoriz k hha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h.end_isVert k hvb with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h4, Or.inr ⟨hha, hvb, by linarith [hx.2],
      by linarith [hy.1]⟩⟩))
  · exact Or.inl ⟨h2, h4, Or.inr ⟨hha, hvb, by linarith [hx.1], by linarith [hy.1]⟩⟩
  · exact Or.inr (Or.inl ⟨h2, h4, Or.inr ⟨hha, hvb, by linarith [hx.2], by linarith [hy.2]⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h4, Or.inr ⟨hha, hvb, by linarith [hx.1],
      by linarith [hy.2]⟩⟩))

/-- **What an arc does to the signs.**  An arc of a curve in normal position either is no
corner arc and keeps both signs; or it goes round the corner `(0, 0)` or `(1, 1)`, keeps the
sign counted negatively on the horizontal walls and changes the direction of the wall crossing,
from `1` to `-1` round `(0, 0)` and from `-1` to `1` round `(1, 1)`; or it goes round the corner
`(0, 1)` or `(1, 0)`, keeps the direction of the wall crossing and changes the sign counted
negatively on the horizontal walls, from `1` to `-1` round `(0, 1)` and from `-1` to `1` round
`(1, 0)`. -/
theorem IsNormal.arc_cases (h : IsNormal N c w) (k : ℤ) :
    (¬ IsAlpha c ((k : ℝ) / N) (((k : ℝ) + 1) / N) ∧
        ¬ IsBeta c ((k : ℝ) / N) (((k : ℝ) + 1) / N) ∧
        wallSign c (((k : ℝ) + 1) / N) = wallSign c ((k : ℝ) / N) ∧
        sideSign c (((k : ℝ) + 1) / N) = sideSign c ((k : ℝ) / N)) ∨
      (wallSign c ((k : ℝ) / N) = 1 ∧ wallSign c (((k : ℝ) + 1) / N) = -1 ∧
        sideSign c (((k : ℝ) + 1) / N) = sideSign c ((k : ℝ) / N) ∧
        IsCorner00 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∨
      (wallSign c ((k : ℝ) / N) = -1 ∧ wallSign c (((k : ℝ) + 1) / N) = 1 ∧
        sideSign c (((k : ℝ) + 1) / N) = sideSign c ((k : ℝ) / N) ∧
        IsCorner11 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∨
      (sideSign c ((k : ℝ) / N) = 1 ∧ sideSign c (((k : ℝ) + 1) / N) = -1 ∧
        wallSign c (((k : ℝ) + 1) / N) = wallSign c ((k : ℝ) / N) ∧
        IsCorner01 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∨
      (sideSign c ((k : ℝ) / N) = -1 ∧ sideSign c (((k : ℝ) + 1) / N) = 1 ∧
        wallSign c (((k : ℝ) + 1) / N) = wallSign c ((k : ℝ) / N) ∧
        IsCorner10 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) := by
  have hnot := h.2.1.not_isVert_and_isHoriz
  rcases h.isWall_div k with hva | hha <;> rcases h.isWall_add_one_div k with hvb | hhb
  · have hnha : ¬ IsHoriz c ((k : ℝ) / N) := fun hh => hnot _ ⟨hva, hh⟩
    have hnhb : ¬ IsHoriz c (((k : ℝ) + 1) / N) := fun hh => hnot _ ⟨hvb, hh⟩
    have he := h.wallSign_eq_of_isVV k ⟨hva, hvb⟩
    refine Or.inl ⟨?_, ?_, he, ?_⟩
    · rintro (⟨-, hh, -⟩ | ⟨hh, -, -⟩)
      exacts [hnhb hh, hnha hh]
    · rintro (⟨-, hh, -⟩ | ⟨hh, -, -⟩)
      exacts [hnhb hh, hnha hh]
    · rw [sideSign_of_isVert hva, sideSign_of_isVert hvb, he]
  · have hnvb : ¬ IsVert c (((k : ℝ) + 1) / N) := fun hv => hnot _ ⟨hv, hhb⟩
    rcases h.vert_horiz_cases k hva hhb with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine Or.inr (Or.inl ⟨h1, h2, ?_, h3⟩)
      rw [sideSign_of_isVert hva, sideSign_of_not_isVert hnvb, h1, h2, neg_neg]
    · refine Or.inr (Or.inr (Or.inl ⟨h1, h2, ?_, h3⟩))
      rw [sideSign_of_isVert hva, sideSign_of_not_isVert hnvb, h1, h2]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, h2.trans h1.symm, h3⟩)))
      · rw [sideSign_of_isVert hva, h1]
      · rw [sideSign_of_not_isVert hnvb, h2]
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, h2.trans h1.symm, h3⟩)))
      · rw [sideSign_of_isVert hva, h1]
      · rw [sideSign_of_not_isVert hnvb, h2, neg_neg]
  · have hnva : ¬ IsVert c ((k : ℝ) / N) := fun hv => hnot _ ⟨hv, hha⟩
    rcases h.horiz_vert_cases k hha hvb with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine Or.inr (Or.inl ⟨h1, h2, ?_, h3⟩)
      rw [sideSign_of_not_isVert hnva, sideSign_of_isVert hvb, h1, h2]
    · refine Or.inr (Or.inr (Or.inl ⟨h1, h2, ?_, h3⟩))
      rw [sideSign_of_not_isVert hnva, sideSign_of_isVert hvb, h1, h2, neg_neg]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, h2.trans h1.symm, h3⟩)))
      · rw [sideSign_of_not_isVert hnva, h1, neg_neg]
      · rw [sideSign_of_isVert hvb, h2]
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, h2.trans h1.symm, h3⟩)))
      · rw [sideSign_of_not_isVert hnva, h1]
      · rw [sideSign_of_isVert hvb, h2]
  · have hnva : ¬ IsVert c ((k : ℝ) / N) := fun hv => hnot _ ⟨hv, hha⟩
    have hnvb : ¬ IsVert c (((k : ℝ) + 1) / N) := fun hv => hnot _ ⟨hv, hhb⟩
    have he := h.wallSign_eq_of_isHH k ⟨hha, hhb⟩
    refine Or.inl ⟨?_, ?_, he, ?_⟩
    · rintro (⟨hv, -, -⟩ | ⟨-, hv, -⟩)
      exacts [hnva hv, hnvb hv]
    · rintro (⟨hv, -, -⟩ | ⟨-, hv, -⟩)
      exacts [hnva hv, hnvb hv]
    · rw [sideSign_of_not_isVert hnva, sideSign_of_not_isVert hnvb, he]

/-- An arc along which the direction of the wall crossing changes goes round the corner `(0, 0)`
if it starts with the direction `1`, and round the corner `(1, 1)` if it starts with the
direction `-1`. -/
theorem IsNormal.isCorner_of_wallSign_ne (h : IsNormal N c w) (k : ℤ)
    (hne : wallSign c (((k : ℝ) + 1) / N) ≠ wallSign c ((k : ℝ) / N)) :
    (wallSign c ((k : ℝ) / N) = 1 ∧ IsCorner00 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∨
      (wallSign c ((k : ℝ) / N) = -1 ∧ IsCorner11 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) := by
  rcases h.arc_cases k with ⟨-, -, h1, -⟩ | ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩ | ⟨-, -, h1, -⟩ |
    ⟨-, -, h1, -⟩
  · exact absurd h1 hne
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd h1 hne
  · exact absurd h1 hne

/-- An arc along which the sign counted negatively on the horizontal walls changes goes round
the corner `(0, 1)` if it starts with the sign `1`, and round the corner `(1, 0)` if it starts
with the sign `-1`. -/
theorem IsNormal.isCorner_of_sideSign_ne (h : IsNormal N c w) (k : ℤ)
    (hne : sideSign c (((k : ℝ) + 1) / N) ≠ sideSign c ((k : ℝ) / N)) :
    (sideSign c ((k : ℝ) / N) = 1 ∧ IsCorner01 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∨
      (sideSign c ((k : ℝ) / N) = -1 ∧ IsCorner10 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) := by
  rcases h.arc_cases k with ⟨-, -, -, h1⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨h1, -, -, h2⟩ |
    ⟨h1, -, -, h2⟩
  · exact absurd h1 hne
  · exact absurd h1 hne
  · exact absurd h1 hne
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

/-- Along an arc round a corner `(0, 0)` or `(1, 1)` the direction of the wall crossing
changes. -/
theorem IsNormal.wallSign_ne_of_isAlpha (h : IsNormal N c w) (k : ℤ)
    (hk : IsAlpha c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) :
    wallSign c (((k : ℝ) + 1) / N) ≠ wallSign c ((k : ℝ) / N) := by
  rcases h.arc_cases k with ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩
  · exact absurd hk h1
  · rw [h1, h2]
    decide
  · rw [h1, h2]
    decide
  · exact absurd ⟨hk, h1.isBeta⟩ (h.2.1.not_isAlpha_and_isBeta _ _)
  · exact absurd ⟨hk, h1.isBeta⟩ (h.2.1.not_isAlpha_and_isBeta _ _)

/-- Along an arc round a corner `(1, 0)` or `(0, 1)` the sign counted negatively on the
horizontal walls changes. -/
theorem IsNormal.sideSign_ne_of_isBeta (h : IsNormal N c w) (k : ℤ)
    (hk : IsBeta c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) :
    sideSign c (((k : ℝ) + 1) / N) ≠ sideSign c ((k : ℝ) / N) := by
  rcases h.arc_cases k with ⟨-, h1, -⟩ | ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact absurd hk h1
  · exact absurd ⟨h1.isAlpha, hk⟩ (h.2.1.not_isAlpha_and_isBeta _ _)
  · exact absurd ⟨h1.isAlpha, hk⟩ (h.2.1.not_isAlpha_and_isBeta _ _)
  · rw [h1, h2]
    decide
  · rw [h1, h2]
    decide

/-! ### Alternation -/

/-- A sequence which takes at `b` another value than at `a ≤ b` changes its value at some index
where it still has the value it has at `a`. -/
theorem exists_succ_ne_of_ne {α : Type*} (f : ℤ → α) {a b : ℤ} (hab : a ≤ b)
    (hne : f b ≠ f a) : ∃ j : ℤ, f (j + 1) ≠ f j ∧ f j = f a := by
  obtain ⟨n, rfl⟩ := Int.le.dest hab
  induction n with
  | zero => exact absurd (by simp) hne
  | succ n ih =>
    by_cases hn : f (a + n) = f a
    · refine ⟨a + n, ?_, hn⟩
      rw [hn]
      convert hne using 2
      push_cast
      ring
    · exact ih (Int.le_add_of_nonneg_right (Int.natCast_nonneg n)) hn

/-- A sequence of period `N` which changes its value at the index `k` changes it again at an
index where it has the value it has at `k + 1`. -/
theorem exists_succ_ne_of_periodic {α : Type*} (f : ℤ → α) (hN : 0 < N)
    (hper : ∀ k : ℤ, f (k + N) = f k) {k : ℤ} (hk : f (k + 1) ≠ f k) :
    ∃ j : ℤ, f (j + 1) ≠ f j ∧ f j = f (k + 1) := by
  refine exists_succ_ne_of_ne f (a := k + 1) (b := k + N) (by omega) ?_
  rw [hper]
  exact hk.symm

/-- The parameter `(k + N) / N` is the parameter `k / N` moved by one period. -/
theorem IsNormal.add_natCast_div (h : IsNormal N c w) (k : ℤ) :
    ((k + N : ℤ) : ℝ) / N = (k : ℝ) / N + 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  push_cast
  field_simp

/-- A curve in normal position with a corner arc round `(0, 0)` or `(1, 1)` has corner arcs
round both of these corners: along the curve they alternate. -/
theorem IsNormal.exists_isCorner00_isCorner11 (h : IsNormal N c w)
    (ha : arcCount N (IsAlpha c) ≠ 0) :
    (∃ k : ℤ, IsCorner00 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∧
      ∃ k : ℤ, IsCorner11 c ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
  classical
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, IsAlpha c ((k₀ : ℝ) / N) (((k₀ : ℝ) + 1) / N) := by
    obtain ⟨k, hk⟩ := Finset.card_ne_zero.1 ha
    exact ⟨k, by simpa using (Finset.mem_filter.1 hk).2⟩
  have hcast : ∀ k : ℤ, ((k + 1 : ℤ) : ℝ) / N = ((k : ℝ) + 1) / N := fun k => by push_cast; rfl
  have hne := h.wallSign_ne_of_isAlpha k₀ hk₀
  obtain ⟨j, hj, hjk⟩ := exists_succ_ne_of_periodic (fun k : ℤ => wallSign c ((k : ℝ) / N)) h.1
    (fun k => by rw [h.add_natCast_div, h.2.1.wallSign_add_one]) (k := k₀)
    (by simpa only [hcast] using hne)
  simp only [hcast] at hj hjk
  rcases h.isCorner_of_wallSign_ne k₀ hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h.isCorner_of_wallSign_ne j hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact absurd (hjk.symm.trans h3 |>.trans h1.symm) hne
  · exact ⟨⟨k₀, h2⟩, ⟨j, h4⟩⟩
  · exact ⟨⟨j, h4⟩, ⟨k₀, h2⟩⟩
  · exact absurd (hjk.symm.trans h3 |>.trans h1.symm) hne

/-- A curve in normal position with a corner arc round `(1, 0)` or `(0, 1)` has corner arcs
round both of these corners: along the curve they alternate. -/
theorem IsNormal.exists_isCorner10_isCorner01 (h : IsNormal N c w)
    (hb : arcCount N (IsBeta c) ≠ 0) :
    (∃ k : ℤ, IsCorner10 c ((k : ℝ) / N) (((k : ℝ) + 1) / N)) ∧
      ∃ k : ℤ, IsCorner01 c ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
  classical
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, IsBeta c ((k₀ : ℝ) / N) (((k₀ : ℝ) + 1) / N) := by
    obtain ⟨k, hk⟩ := Finset.card_ne_zero.1 hb
    exact ⟨k, by simpa using (Finset.mem_filter.1 hk).2⟩
  have hcast : ∀ k : ℤ, ((k + 1 : ℤ) : ℝ) / N = ((k : ℝ) + 1) / N := fun k => by push_cast; rfl
  have hne := h.sideSign_ne_of_isBeta k₀ hk₀
  obtain ⟨j, hj, hjk⟩ := exists_succ_ne_of_periodic (fun k : ℤ => sideSign c ((k : ℝ) / N)) h.1
    (fun k => by rw [h.add_natCast_div, h.2.1.sideSign_add_one]) (k := k₀)
    (by simpa only [hcast] using hne)
  simp only [hcast] at hj hjk
  rcases h.isCorner_of_sideSign_ne k₀ hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h.isCorner_of_sideSign_ne j hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact absurd (hjk.symm.trans h3 |>.trans h1.symm) hne
  · exact ⟨⟨j, h4⟩, ⟨k₀, h2⟩⟩
  · exact ⟨⟨k₀, h2⟩, ⟨j, h4⟩⟩
  · exact absurd (hjk.symm.trans h3 |>.trans h1.symm) hne

/-! ### The period of a curve with corner arcs of one kind -/

open Classical in
/-- The sum of a constant over the parameters `k / N`, `0 ≤ k < N`, with the property `P`. -/
theorem sum_ite_eq_mul_pointCount (N : ℕ) (P : ℝ → Prop) (z : ℤ) :
    (∑ k ∈ Finset.range N, if P ((k : ℝ) / N) then z else 0) = z * pointCount N P := by
  rw [pointCount, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Only corner arcs round `(0, 0)` and `(1, 1)`.**  A curve in normal position which has
corner arcs, all of them round a corner `(0, 0)` or `(1, 1)`, crosses all vertical walls in one
direction and all horizontal walls in the opposite direction: the coordinates of its period have
opposite signs, and the number of its wall points is the sum of their absolute values. -/
theorem IsNormal.period_of_no_beta (h : IsNormal N c w) (ha : arcCount N (IsAlpha c) ≠ 0)
    (hb : arcCount N (IsBeta c) = 0) : w.1 * w.2 < 0 ∧ (N : ℤ) = |w.1| + |w.2| := by
  classical
  have hnb : ∀ k : ℕ, k < N → ¬ IsBeta c ((k : ℝ) / N) (((k : ℝ) + 1) / N) := fun k hk hβ =>
    Finset.notMem_empty k
      (Finset.card_eq_zero.1 hb ▸ Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hβ⟩)
  have hside : ∀ k : ℕ, k < N → sideSign c ((k : ℝ) / N) = sideSign c 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : sideSign c ((((k : ℤ) : ℝ) + 1) / N) = sideSign c (((k : ℤ) : ℝ) / N) := by
        by_contra hne
        rcases h.isCorner_of_sideSign_ne k hne with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact hnb k (by omega) (by simpa using h2.isBeta)
        · exact hnb k (by omega) (by simpa using h2.isBeta)
      rw [← ih (by omega)]
      simpa using h1
  have h1 : w.1 = sideSign c 0 * pointCount N (IsVert c) := by
    rw [h.fst_eq_sum_wallSign, ← sum_ite_eq_mul_pointCount]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hv : IsVert c ((k : ℝ) / N)
    · rw [if_pos hv, if_pos hv, ← hside k (Finset.mem_range.1 hk), sideSign_of_isVert hv]
    · rw [if_neg hv, if_neg hv]
  have h2 : w.2 = -sideSign c 0 * pointCount N (IsHoriz c) := by
    rw [h.snd_eq_sum_wallSign, ← sum_ite_eq_mul_pointCount]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hh : IsHoriz c ((k : ℝ) / N)
    · have hv : ¬ IsVert c ((k : ℝ) / N) := fun hv => h.2.1.not_isVert_and_isHoriz _ ⟨hv, hh⟩
      rw [if_pos hh, if_pos hh, ← hside k (Finset.mem_range.1 hk), sideSign_of_not_isVert hv,
        neg_neg]
    · rw [if_neg hh, if_neg hh]
  have hV : (0 : ℤ) < pointCount N (IsVert c) := by
    have := h.two_mul_pointCount_isVert
    exact_mod_cast (by omega : 0 < pointCount N (IsVert c))
  have hH : (0 : ℤ) < pointCount N (IsHoriz c) := by
    have := h.two_mul_pointCount_isHoriz
    exact_mod_cast (by omega : 0 < pointCount N (IsHoriz c))
  have hN : (N : ℤ) = pointCount N (IsVert c) + pointCount N (IsHoriz c) := by
    exact_mod_cast h.pointCount_add.symm
  rcases sideSign_eq_one_or c 0 with hσ | hσ
  · have e1 : w.1 = pointCount N (IsVert c) := by rw [h1, hσ, one_mul]
    have e2 : w.2 = -pointCount N (IsHoriz c) := by rw [h2, hσ, neg_one_mul]
    rw [e1, e2, abs_of_pos hV, abs_neg, abs_of_pos hH]
    exact ⟨by nlinarith [mul_pos hV hH], hN⟩
  · have e1 : w.1 = -pointCount N (IsVert c) := by rw [h1, hσ, neg_one_mul]
    have e2 : w.2 = pointCount N (IsHoriz c) := by rw [h2, hσ, neg_neg, one_mul]
    rw [e1, e2, abs_neg, abs_of_pos hV, abs_of_pos hH]
    exact ⟨by nlinarith [mul_pos hV hH], hN⟩

/-- **Only corner arcs round `(1, 0)` and `(0, 1)`.**  A curve in normal position which has
corner arcs, all of them round a corner `(1, 0)` or `(0, 1)`, crosses all vertical walls and all
horizontal walls in the same direction: the coordinates of its period have the same sign, and the
number of its wall points is the sum of their absolute values. -/
theorem IsNormal.period_of_no_alpha (h : IsNormal N c w) (ha : arcCount N (IsAlpha c) = 0)
    (hb : arcCount N (IsBeta c) ≠ 0) : 0 < w.1 * w.2 ∧ (N : ℤ) = |w.1| + |w.2| := by
  classical
  have hna : ∀ k : ℕ, k < N → ¬ IsAlpha c ((k : ℝ) / N) (((k : ℝ) + 1) / N) := fun k hk hα =>
    Finset.notMem_empty k
      (Finset.card_eq_zero.1 ha ▸ Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hα⟩)
  have hsign : ∀ k : ℕ, k < N → wallSign c ((k : ℝ) / N) = wallSign c 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : wallSign c ((((k : ℤ) : ℝ) + 1) / N) = wallSign c (((k : ℤ) : ℝ) / N) := by
        by_contra hne
        rcases h.isCorner_of_wallSign_ne k hne with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact hna k (by omega) (by simpa using h2.isAlpha)
        · exact hna k (by omega) (by simpa using h2.isAlpha)
      rw [← ih (by omega)]
      simpa using h1
  have h1 : w.1 = wallSign c 0 * pointCount N (IsVert c) := by
    rw [h.fst_eq_sum_wallSign, ← sum_ite_eq_mul_pointCount]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hsign k (Finset.mem_range.1 hk)]
  have h2 : w.2 = wallSign c 0 * pointCount N (IsHoriz c) := by
    rw [h.snd_eq_sum_wallSign, ← sum_ite_eq_mul_pointCount]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hsign k (Finset.mem_range.1 hk)]
  have hV : (0 : ℤ) < pointCount N (IsVert c) := by
    have := h.two_mul_pointCount_isVert
    exact_mod_cast (by omega : 0 < pointCount N (IsVert c))
  have hH : (0 : ℤ) < pointCount N (IsHoriz c) := by
    have := h.two_mul_pointCount_isHoriz
    exact_mod_cast (by omega : 0 < pointCount N (IsHoriz c))
  have hN : (N : ℤ) = pointCount N (IsVert c) + pointCount N (IsHoriz c) := by
    exact_mod_cast h.pointCount_add.symm
  rcases wallSign_eq_one_or c 0 with hσ | hσ
  · have e1 : w.1 = pointCount N (IsVert c) := by rw [h1, hσ, one_mul]
    have e2 : w.2 = pointCount N (IsHoriz c) := by rw [h2, hσ, one_mul]
    rw [e1, e2, abs_of_pos hV, abs_of_pos hH]
    exact ⟨mul_pos hV hH, hN⟩
  · have e1 : w.1 = -pointCount N (IsVert c) := by rw [h1, hσ, neg_one_mul]
    have e2 : w.2 = -pointCount N (IsHoriz c) := by rw [h2, hσ, neg_one_mul]
    rw [e1, e2, abs_neg, abs_neg, abs_of_pos hV, abs_of_pos hH]
    exact ⟨by nlinarith [mul_pos hV hH], hN⟩

end Skein.Punctured
