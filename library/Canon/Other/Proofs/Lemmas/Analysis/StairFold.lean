import Canon.Other.Proofs.Lemmas.Analysis.Staircase

/-!
# Folding a smoothed crossing back onto the cross

Each of the two arcs of a smoothed crossing is carried onto an angle of the cross by sending a
point to the one on that angle with the same sum of coordinates. The points of the cross are
fixed, the middles of the arcs go to the centre, and elsewhere the map is one-to-one.

## Main definitions

* `Canon.foldCross`

## Main results

* `Canon.foldCross_eq_self`, `Canon.foldCross_eq_zero_iff`, `Canon.eq_of_foldCross_eq`
-/

noncomputable section

open Set Topology

namespace Canon

/-- The point on the axes with the same sum of coordinates, on the angle on the same side of the
diagonal. -/
def foldCross (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.2 < p.1 then (max (p.1 + p.2) 0, min (p.1 + p.2) 0)
  else (min (p.1 + p.2) 0, max (p.1 + p.2) 0)

variable {w : ℝ} {p q : ℝ × ℝ}

theorem foldCross_fst_eq_zero_or (p : ℝ × ℝ) : (foldCross p).1 = 0 ∨ (foldCross p).2 = 0 := by
  rcases le_total (p.1 + p.2) 0 with h | h <;> rw [foldCross] <;> split_ifs <;> simp [h]

/-- The axes stay where they are. -/
theorem foldCross_eq_self (h : p.1 = 0 ∨ p.2 = 0) : foldCross p = p := by
  obtain ⟨a, b⟩ := p
  rcases h with rfl | rfl <;> rw [foldCross] <;> split_ifs with hlt <;>
    simp_all [le_of_lt]

theorem continuousAt_foldCross (h : p.1 ≠ p.2) : ContinuousAt foldCross p := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · refine (Continuous.continuousAt (f := fun q : ℝ × ℝ => (min (q.1 + q.2) 0, max (q.1 + q.2) 0))
      (by fun_prop)).congr ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hlt] with q hq
    rw [foldCross, if_neg (not_lt.2 (le_of_lt (α := ℝ) hq))]
  · refine (Continuous.continuousAt (f := fun q : ℝ × ℝ => (max (q.1 + q.2) 0, min (q.1 + q.2) 0))
      (by fun_prop)).congr ?_
    filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hgt] with q hq
    rw [foldCross, if_pos hq]

theorem foldCross_eq_zero_iff : foldCross p = 0 ↔ p.1 + p.2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [foldCross] at h
    split_ifs at h <;> simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h <;>
      rcases le_total (p.1 + p.2) 0 with h' | h' <;> simp_all
  · rw [foldCross]
    split_ifs <;> simp [h, Prod.ext_iff]

/-- The two coordinates of a point of a smoothed crossing are on opposite sides of zero and are
not both zero. -/
theorem smoothedCrossing_cases (hw : 0 < w)
    (h : |riseWindow w p.1 - riseWindow w p.2| = 1 / 2) :
    (p.2 < p.1 ∧ p.2 ≤ 0 ∧ 0 ≤ p.1 ∧ riseWindow w p.1 - riseWindow w p.2 = 1 / 2) ∨
      (p.1 < p.2 ∧ p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ riseWindow w p.2 - riseWindow w p.1 = 1 / 2) := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with h | h
  · obtain ⟨ha, hb, -⟩ := nonneg_of_riseWindow_sub_eq hw h
    exact .inl ⟨lt_of_le_of_ne (hb.trans ha) fun e => by rw [e, sub_self] at h; norm_num at h,
      hb, ha, h⟩
  · obtain ⟨hb, ha, -⟩ := nonneg_of_riseWindow_sub_eq hw
      (show riseWindow w p.2 - riseWindow w p.1 = 1 / 2 by linarith)
    exact .inr ⟨lt_of_le_of_ne (ha.trans hb) fun e => by rw [e, sub_self] at h; norm_num at h,
      ha, hb, by linarith⟩

theorem norm_foldCross_le (hw : 0 < w) (h : |riseWindow w p.1 - riseWindow w p.2| = 1 / 2) :
    ‖foldCross p‖ ≤ ‖p‖ := by
  have h1 : |p.1 + p.2| ≤ ‖p‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    rcases smoothedCrossing_cases hw h with ⟨-, hb, ha, -⟩ | ⟨-, ha, hb, -⟩ <;>
      constructor <;> linarith [le_max_left |p.1| |p.2|, le_max_right |p.1| |p.2|,
        le_abs_self p.1, neg_abs_le p.1, le_abs_self p.2, neg_abs_le p.2]
  refine le_trans ?_ h1
  rw [foldCross]
  split_ifs <;> rcases le_total (p.1 + p.2) 0 with h' | h' <;>
    simp [h', Prod.norm_def, Real.norm_eq_abs]

/-- Away from the middles the fold is one-to-one. -/
theorem eq_of_foldCross_eq (hw : 0 < w) (hp : |riseWindow w p.1 - riseWindow w p.2| = 1 / 2)
    (hq : |riseWindow w q.1 - riseWindow w q.2| = 1 / 2) (h : foldCross p = foldCross q)
    (h0 : foldCross p ≠ 0) : p = q := by
  rw [ne_eq, foldCross_eq_zero_iff] at h0
  rcases smoothedCrossing_cases hw hp with ⟨hp1, -, -, hp'⟩ | ⟨hp1, -, -, hp'⟩ <;>
    rcases smoothedCrossing_cases hw hq with ⟨hq1, -, -, hq'⟩ | ⟨hq1, -, -, hq'⟩
  · rw [foldCross, foldCross, if_pos hp1, if_pos hq1, Prod.mk.injEq] at h
    refine eq_of_add_eq_of_riseWindow_sub_eq hw hp' hq' ?_
    linarith [max_add_min (p.1 + p.2) 0, max_add_min (q.1 + q.2) 0, h.1, h.2]
  · rw [foldCross, foldCross, if_pos hp1, if_neg (not_lt.2 hq1.le), Prod.mk.injEq] at h
    refine absurd ?_ h0
    linarith [max_add_min (p.1 + p.2) 0, le_max_right (p.1 + p.2) 0,
      min_le_right (p.1 + p.2) 0, le_max_right (q.1 + q.2) 0, min_le_right (q.1 + q.2) 0,
      h.1, h.2]
  · rw [foldCross, foldCross, if_neg (not_lt.2 hp1.le), if_pos hq1, Prod.mk.injEq] at h
    refine absurd ?_ h0
    linarith [max_add_min (p.1 + p.2) 0, le_max_right (p.1 + p.2) 0,
      min_le_right (p.1 + p.2) 0, le_max_right (q.1 + q.2) 0, min_le_right (q.1 + q.2) 0,
      h.1, h.2]
  · rw [foldCross, foldCross, if_neg (not_lt.2 hp1.le), if_neg (not_lt.2 hq1.le),
      Prod.mk.injEq] at h
    have e : p.1 + p.2 = q.1 + q.2 := by
      linarith [max_add_min (p.1 + p.2) 0, max_add_min (q.1 + q.2) 0, h.1, h.2]
    exact Prod.swap_injective (eq_of_add_eq_of_riseWindow_sub_eq hw (p := p.swap) (q := q.swap)
      hp' hq' (by simpa [add_comm] using e))

end Canon
