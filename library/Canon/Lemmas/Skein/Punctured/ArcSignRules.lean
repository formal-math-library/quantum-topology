/-
The period of a curve in normal position as the sum of the directions of its wall crossings.
-/
import Canon.Lemmas.Skein.Punctured.ArcSigns

/-!
# The period of a curve in normal position as a sum of wall crossings

Along a curve in normal position the unit square of an arc changes only at the wall points: the
integer part of the abscissa of the middle point of the arc changes by the direction of the
crossing at a vertical wall and not at all at a horizontal wall, and likewise for the ordinate.
Summed over one turn this gives the period of the curve: its abscissa is the sum of the
directions of the crossings of the vertical walls, its ordinate the sum of the directions of the
crossings of the horizontal walls.

## Main results

* `Skein.Punctured.IsNormal.floor_fst_mid_sub`, `Skein.Punctured.IsNormal.floor_snd_mid_sub`:
  the unit squares of the two arcs at a wall point.
* `Skein.Punctured.IsPLoop.floor_fst_add_one`, `Skein.Punctured.IsPLoop.floor_snd_add_one`:
  the unit square of a point after one turn.
* `Skein.Punctured.IsNormal.fst_eq_sum_wallSign`, `Skein.Punctured.IsNormal.snd_eq_sum_wallSign`:
  the period as the sum of the directions of the crossings.
-/

noncomputable section

namespace Skein.Punctured

open Set

variable {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}

/-- At a point of the closed arc number `k` which is not on a vertical wall, the integer part of
the abscissa is the one of the middle point of the arc. -/
theorem IsNormal.floor_fst_eq_of_not_isVert (h : IsNormal N c w) (k : ℤ) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N)) (hv : ¬ IsVert c s) :
    ⌊(c s).1⌋ = ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ := by
  have h1 := h.sub_cellOf_mem_Icc k hs
  have h0 : (0 : ℝ) ≤ (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).1 := h1.1.1
  have h2 : (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).1 ≤ 1 := h1.2.1
  simp only [Prod.fst_sub, cellOf] at h0 h2
  refine Int.floor_eq_iff.2 ⟨by linarith, lt_of_le_of_ne (by linarith) fun e => ?_⟩
  exact hv ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ + 1, by push_cast; exact e⟩

/-- At a point of the closed arc number `k` which is not on a horizontal wall, the integer part
of the ordinate is the one of the middle point of the arc. -/
theorem IsNormal.floor_snd_eq_of_not_isHoriz (h : IsNormal N c w) (k : ℤ) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N)) (hv : ¬ IsHoriz c s) :
    ⌊(c s).2⌋ = ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ := by
  have h1 := h.sub_cellOf_mem_Icc k hs
  have h0 : (0 : ℝ) ≤ (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).2 := h1.1.2
  have h2 : (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).2 ≤ 1 := h1.2.2
  simp only [Prod.snd_sub, cellOf] at h0 h2
  refine Int.floor_eq_iff.2 ⟨by linarith, lt_of_le_of_ne (by linarith) fun e => ?_⟩
  exact hv ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ + 1, by push_cast; exact e⟩

open Classical in
/-- At the wall parameter `k / N` of a curve in normal position, the integer part of the abscissa
of the middle point of the arc which starts there exceeds the one of the arc which ends there by
the direction of the crossing if the wall is vertical, and equals it if not. -/
theorem IsNormal.floor_fst_mid_sub (h : IsNormal N c w) (k : ℤ) :
    ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ - ⌊(c (((k : ℝ) - 1 / 2) / N)).1⌋ =
      if IsVert c ((k : ℝ) / N) then wallSign c ((k : ℝ) / N) else 0 := by
  have e1 : (((k - 1 : ℤ) : ℝ) + 1) / N = (k : ℝ) / N := by push_cast; ring
  have e2 : (((k - 1 : ℤ) : ℝ) + 1 / 2) / N = ((k : ℝ) - 1 / 2) / N := by push_cast; ring
  have hl : (k : ℝ) / N ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) :=
    left_mem_Icc.2 ((h.mid_mem_Ioo k).1.trans (h.mid_mem_Ioo k).2).le
  have hr : (k : ℝ) / N ∈ Icc (((k - 1 : ℤ) : ℝ) / N) ((((k - 1 : ℤ) : ℝ) + 1) / N) := by
    have h3 := h.mid_mem_Ioo (k - 1)
    rw [e1] at h3 ⊢
    exact right_mem_Icc.2 (h3.1.trans h3.2).le
  split_ifs with hv
  · have he := h.end_isVert (k - 1) (by rw [e1]; exact hv)
    rw [e1, e2] at he
    rcases h.start_isVert k hv with ⟨ha, ea⟩ | ⟨ha, ea⟩ <;> rcases he with ⟨hb, eb⟩ | ⟨hb, eb⟩
    · have h4 : ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ = ⌊(c (((k : ℝ) - 1 / 2) / N)).1⌋ + 1 := by
        exact_mod_cast ha.symm.trans hb
      rw [ea, h4]
      ring
    · rw [ea] at eb
      exact absurd eb (by decide)
    · rw [ea] at eb
      exact absurd eb (by decide)
    · have h4 : ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ + 1 = ⌊(c (((k : ℝ) - 1 / 2) / N)).1⌋ := by
        exact_mod_cast ha.symm.trans hb
      rw [ea, ← h4]
      ring
  · have ha := h.floor_fst_eq_of_not_isVert k hl hv
    have hb := h.floor_fst_eq_of_not_isVert (k - 1) hr hv
    rw [e2] at hb
    rw [← ha, ← hb, sub_self]

open Classical in
/-- At the wall parameter `k / N` of a curve in normal position, the integer part of the ordinate
of the middle point of the arc which starts there exceeds the one of the arc which ends there by
the direction of the crossing if the wall is horizontal, and equals it if not. -/
theorem IsNormal.floor_snd_mid_sub (h : IsNormal N c w) (k : ℤ) :
    ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ - ⌊(c (((k : ℝ) - 1 / 2) / N)).2⌋ =
      if IsHoriz c ((k : ℝ) / N) then wallSign c ((k : ℝ) / N) else 0 := by
  have e1 : (((k - 1 : ℤ) : ℝ) + 1) / N = (k : ℝ) / N := by push_cast; ring
  have e2 : (((k - 1 : ℤ) : ℝ) + 1 / 2) / N = ((k : ℝ) - 1 / 2) / N := by push_cast; ring
  have hl : (k : ℝ) / N ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) :=
    left_mem_Icc.2 ((h.mid_mem_Ioo k).1.trans (h.mid_mem_Ioo k).2).le
  have hr : (k : ℝ) / N ∈ Icc (((k - 1 : ℤ) : ℝ) / N) ((((k - 1 : ℤ) : ℝ) + 1) / N) := by
    have h3 := h.mid_mem_Ioo (k - 1)
    rw [e1] at h3 ⊢
    exact right_mem_Icc.2 (h3.1.trans h3.2).le
  split_ifs with hv
  · have he := h.end_isHoriz (k - 1) (by rw [e1]; exact hv)
    rw [e1, e2] at he
    rcases h.start_isHoriz k hv with ⟨ha, ea⟩ | ⟨ha, ea⟩ <;> rcases he with ⟨hb, eb⟩ | ⟨hb, eb⟩
    · have h4 : ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ = ⌊(c (((k : ℝ) - 1 / 2) / N)).2⌋ + 1 := by
        exact_mod_cast ha.symm.trans hb
      rw [ea, h4]
      ring
    · rw [ea] at eb
      exact absurd eb (by decide)
    · rw [ea] at eb
      exact absurd eb (by decide)
    · have h4 : ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ + 1 = ⌊(c (((k : ℝ) - 1 / 2) / N)).2⌋ := by
        exact_mod_cast ha.symm.trans hb
      rw [ea, ← h4]
      ring
  · have ha := h.floor_snd_eq_of_not_isHoriz k hl hv
    have hb := h.floor_snd_eq_of_not_isHoriz (k - 1) hr hv
    rw [e2] at hb
    rw [← ha, ← hb, sub_self]

/-- After one turn the integer part of the abscissa of a lifted curve has grown by the abscissa
of the period. -/
theorem IsPLoop.floor_fst_add_one (hc : IsPLoop c w) (t : ℝ) :
    ⌊(c (t + 1)).1⌋ = ⌊(c t).1⌋ + w.1 := by
  rw [hc.2.1 t]
  exact Int.floor_add_intCast (c t).1 w.1

/-- After one turn the integer part of the ordinate of a lifted curve has grown by the ordinate
of the period. -/
theorem IsPLoop.floor_snd_add_one (hc : IsPLoop c w) (t : ℝ) :
    ⌊(c (t + 1)).2⌋ = ⌊(c t).2⌋ + w.2 := by
  rw [hc.2.1 t]
  exact Int.floor_add_intCast (c t).2 w.2

open Classical in
/-- The abscissa of the period of a curve in normal position is the sum of the directions in
which it crosses the vertical walls during one turn. -/
theorem IsNormal.fst_eq_sum_wallSign (h : IsNormal N c w) :
    w.1 = ∑ k ∈ Finset.range N,
      if IsVert c ((k : ℝ) / N) then wallSign c ((k : ℝ) / N) else 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have key : ∀ i : ℕ, (if IsVert c ((i : ℝ) / N) then wallSign c ((i : ℝ) / N) else 0) =
      ⌊(c ((((i + 1 : ℕ) : ℝ) - 1 / 2) / N)).1⌋ - ⌊(c (((i : ℝ) - 1 / 2) / N)).1⌋ := by
    intro i
    have h1 := h.floor_fst_mid_sub (i : ℤ)
    rw [Int.cast_natCast] at h1
    rw [← h1]
    have e : (((i + 1 : ℕ) : ℝ) - 1 / 2) / N = ((i : ℝ) + 1 / 2) / N := by push_cast; ring
    rw [e]
  rw [Finset.sum_congr rfl fun i _ => key i,
    Finset.sum_range_sub (fun i : ℕ => ⌊(c (((i : ℝ) - 1 / 2) / N)).1⌋)]
  have e : ((N : ℝ) - 1 / 2) / N = (((0 : ℕ) : ℝ) - 1 / 2) / N + 1 := by
    field_simp
    push_cast
    ring
  rw [e, h.2.1.floor_fst_add_one]
  ring

open Classical in
/-- The ordinate of the period of a curve in normal position is the sum of the directions in
which it crosses the horizontal walls during one turn. -/
theorem IsNormal.snd_eq_sum_wallSign (h : IsNormal N c w) :
    w.2 = ∑ k ∈ Finset.range N,
      if IsHoriz c ((k : ℝ) / N) then wallSign c ((k : ℝ) / N) else 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have key : ∀ i : ℕ, (if IsHoriz c ((i : ℝ) / N) then wallSign c ((i : ℝ) / N) else 0) =
      ⌊(c ((((i + 1 : ℕ) : ℝ) - 1 / 2) / N)).2⌋ - ⌊(c (((i : ℝ) - 1 / 2) / N)).2⌋ := by
    intro i
    have h1 := h.floor_snd_mid_sub (i : ℤ)
    rw [Int.cast_natCast] at h1
    rw [← h1]
    have e : (((i + 1 : ℕ) : ℝ) - 1 / 2) / N = ((i : ℝ) + 1 / 2) / N := by push_cast; ring
    rw [e]
  rw [Finset.sum_congr rfl fun i _ => key i,
    Finset.sum_range_sub (fun i : ℕ => ⌊(c (((i : ℝ) - 1 / 2) / N)).2⌋)]
  have e : ((N : ℝ) - 1 / 2) / N = (((0 : ℕ) : ℝ) - 1 / 2) / N + 1 := by
    field_simp
    push_cast
    ring
  rw [e, h.2.1.floor_snd_add_one]
  ring

end Skein.Punctured
