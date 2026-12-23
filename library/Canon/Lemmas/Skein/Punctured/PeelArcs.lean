/-
The arcs of a curve in normal position and their chords.
-/
import Canon.Lemmas.Skein.Punctured.PeelChords
import Canon.Lemmas.Skein.Punctured.Chords
import Canon.Lemmas.Skein.Punctured.Signs

/-!
# The arcs of a curve in normal position and their chords

Every arc of a lifted curve in normal position, translated into the unit square, joins two points
of two different open sides of the square.  The chords joining these points form a chord system:
consecutive chords continue each other across the sides of the square, and chords of different
arcs are disjoint.  If the curve has corner arcs of both kinds, there is a chord at each of the
four corners of the square.

## Main results

* `Skein.Punctured.IsNormal.isChordSystem`: the chords of a curve in normal position form a chord
  system.
* `Skein.Punctured.IsNormal.exists_isCornerChord`: a curve with corner arcs of both kinds has a
  chord at every corner.
-/

noncomputable section

namespace Skein.Punctured

open Set

variable {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}

/-! ### The ends of an arc in its square -/

/-- A point of the closed arc number `k` which is not on a vertical wall has its abscissa
strictly between those of the vertical sides of the square of the arc. -/
theorem IsNormal.sub_cellOf_fst_mem_Ioo (h : IsNormal N c w) (k : ℤ) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N)) (hv : ¬ IsVert c s) :
    0 < (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).1 ∧
      (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).1 < 1 := by
  have hmem := h.sub_cellOf_mem_Icc k hs
  have h0 : (0 : ℝ) ≤ (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).1 := hmem.1.1
  have h1 : (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).1 ≤ 1 := hmem.2.1
  simp only [cellOf, Prod.fst_sub] at h0 h1 ⊢
  refine ⟨lt_of_le_of_ne h0 fun he => hv ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋, ?_⟩,
    lt_of_le_of_ne h1 fun he => hv ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ + 1, ?_⟩⟩
  · linarith
  · push_cast
    linarith

/-- A point of the closed arc number `k` which is not on a horizontal wall has its ordinate
strictly between those of the horizontal sides of the square of the arc. -/
theorem IsNormal.sub_cellOf_snd_mem_Ioo (h : IsNormal N c w) (k : ℤ) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N)) (hv : ¬ IsHoriz c s) :
    0 < (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).2 ∧
      (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).2 < 1 := by
  have hmem := h.sub_cellOf_mem_Icc k hs
  have h0 : (0 : ℝ) ≤ (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).2 := hmem.1.2
  have h1 : (c s - cellOf (c (((k : ℝ) + 1 / 2) / N))).2 ≤ 1 := hmem.2.2
  simp only [cellOf, Prod.snd_sub] at h0 h1 ⊢
  refine ⟨lt_of_le_of_ne h0 fun he => hv ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋, ?_⟩,
    lt_of_le_of_ne h1 fun he => hv ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ + 1, ?_⟩⟩
  · linarith
  · push_cast
    linarith

/-- The first end of the arc number `k` belongs to the closed arc. -/
theorem IsNormal.div_mem_Icc (h : IsNormal N c w) (k : ℤ) :
    (k : ℝ) / N ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) :=
  left_mem_Icc.2 ((h.mid_mem_Ioo k).1.le.trans (h.mid_mem_Ioo k).2.le)

/-- The last end of the arc number `k` belongs to the closed arc. -/
theorem IsNormal.add_one_div_mem_Icc (h : IsNormal N c w) (k : ℤ) :
    ((k : ℝ) + 1) / N ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N) :=
  right_mem_Icc.2 ((h.mid_mem_Ioo k).1.le.trans (h.mid_mem_Ioo k).2.le)

/-- An arc which starts on a vertical wall starts on the open left side of its square, the curve
going to the right, or on the open right side, the curve going to the left. -/
theorem IsNormal.chordStart_of_isVert (h : IsNormal N c w) (k : ℤ)
    (hv : IsVert c ((k : ℝ) / N)) :
    (((chordStart N c k).1 = 0 ∧ wallSign c ((k : ℝ) / N) = 1) ∨
        ((chordStart N c k).1 = 1 ∧ wallSign c ((k : ℝ) / N) = -1)) ∧
      0 < (chordStart N c k).2 ∧ (chordStart N c k).2 < 1 := by
  refine ⟨?_, h.sub_cellOf_snd_mem_Ioo k (h.div_mem_Icc k)
    fun hh => h.2.1.not_isVert_and_isHoriz _ ⟨hv, hh⟩⟩
  simp only [chordStart, cellOf, Prod.fst_sub]
  rcases h.start_isVert k hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by linarith, h2⟩
  · exact Or.inr ⟨by linarith, h2⟩

/-- An arc which starts on a horizontal wall starts on the open bottom side of its square, the
curve going up, or on the open top side, the curve going down. -/
theorem IsNormal.chordStart_of_isHoriz (h : IsNormal N c w) (k : ℤ)
    (hv : IsHoriz c ((k : ℝ) / N)) :
    (((chordStart N c k).2 = 0 ∧ wallSign c ((k : ℝ) / N) = 1) ∨
        ((chordStart N c k).2 = 1 ∧ wallSign c ((k : ℝ) / N) = -1)) ∧
      0 < (chordStart N c k).1 ∧ (chordStart N c k).1 < 1 := by
  refine ⟨?_, h.sub_cellOf_fst_mem_Ioo k (h.div_mem_Icc k)
    fun hh => h.2.1.not_isVert_and_isHoriz _ ⟨hh, hv⟩⟩
  simp only [chordStart, cellOf, Prod.snd_sub]
  rcases h.start_isHoriz k hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by linarith, h2⟩
  · exact Or.inr ⟨by linarith, h2⟩

/-- An arc which ends on a vertical wall ends on the open right side of its square, the curve
going to the right, or on the open left side, the curve going to the left. -/
theorem IsNormal.chordEnd_of_isVert (h : IsNormal N c w) (k : ℤ)
    (hv : IsVert c (((k : ℝ) + 1) / N)) :
    (((chordEnd N c k).1 = 1 ∧ wallSign c (((k : ℝ) + 1) / N) = 1) ∨
        ((chordEnd N c k).1 = 0 ∧ wallSign c (((k : ℝ) + 1) / N) = -1)) ∧
      0 < (chordEnd N c k).2 ∧ (chordEnd N c k).2 < 1 := by
  refine ⟨?_, h.sub_cellOf_snd_mem_Ioo k (h.add_one_div_mem_Icc k)
    fun hh => h.2.1.not_isVert_and_isHoriz _ ⟨hv, hh⟩⟩
  simp only [chordEnd, cellOf, Prod.fst_sub]
  rcases h.end_isVert k hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by linarith, h2⟩
  · exact Or.inr ⟨by linarith, h2⟩

/-- An arc which ends on a horizontal wall ends on the open top side of its square, the curve
going up, or on the open bottom side, the curve going down. -/
theorem IsNormal.chordEnd_of_isHoriz (h : IsNormal N c w) (k : ℤ)
    (hv : IsHoriz c (((k : ℝ) + 1) / N)) :
    (((chordEnd N c k).2 = 1 ∧ wallSign c (((k : ℝ) + 1) / N) = 1) ∨
        ((chordEnd N c k).2 = 0 ∧ wallSign c (((k : ℝ) + 1) / N) = -1)) ∧
      0 < (chordEnd N c k).1 ∧ (chordEnd N c k).1 < 1 := by
  refine ⟨?_, h.sub_cellOf_fst_mem_Ioo k (h.add_one_div_mem_Icc k)
    fun hh => h.2.1.not_isVert_and_isHoriz _ ⟨hh, hv⟩⟩
  simp only [chordEnd, cellOf, Prod.snd_sub]
  rcases h.end_isHoriz k hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by linarith, h2⟩
  · exact Or.inr ⟨by linarith, h2⟩

/-! ### Consecutive arcs -/

/-- The square of a point which is not on a vertical wall, seen from the closed arc number `k`
through the point: its left side has the abscissa of the left side of the square of the arc. -/
theorem IsNormal.floor_fst_eq (h : IsNormal N c w) (k : ℤ) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N)) (hv : ¬ IsVert c s) :
    ⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ = ⌊(c s).1⌋ := by
  have h1 := h.sub_cellOf_fst_mem_Ioo k hs hv
  simp only [cellOf, Prod.fst_sub] at h1
  exact (Int.floor_eq_iff.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩).symm

/-- The square of a point which is not on a horizontal wall, seen from the closed arc number `k`
through the point: its bottom side has the ordinate of the bottom side of the square of the
arc. -/
theorem IsNormal.floor_snd_eq (h : IsNormal N c w) (k : ℤ) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N)) (hv : ¬ IsHoriz c s) :
    ⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ = ⌊(c s).2⌋ := by
  have h1 := h.sub_cellOf_snd_mem_Ioo k hs hv
  simp only [cellOf, Prod.snd_sub] at h1
  exact (Int.floor_eq_iff.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩).symm

/-- Across a vertical wall the next arc starts at the point opposite to the end of the arc: the
ordinates in the two squares agree and the abscissa jumps against the direction of the
crossing. -/
theorem IsNormal.chordStart_succ_of_isVert (h : IsNormal N c w) (k : ℤ)
    (hv : IsVert c (((k : ℝ) + 1) / N)) :
    (chordStart N c (k + 1)).1 = (chordEnd N c k).1 - wallSign c (((k : ℝ) + 1) / N) ∧
      (chordStart N c (k + 1)).2 = (chordEnd N c k).2 := by
  have hcast : (((k + 1 : ℤ) : ℝ)) = (k : ℝ) + 1 := by push_cast; rfl
  have hv' : IsVert c (((k + 1 : ℤ) : ℝ) / N) := by rwa [hcast]
  have hh : ¬ IsHoriz c (((k : ℝ) + 1) / N) := fun hh =>
    h.2.1.not_isVert_and_isHoriz _ ⟨hv, hh⟩
  have hs1 := (h.chordStart_of_isVert (k + 1) hv').1
  have he1 := (h.chordEnd_of_isVert k hv).1
  have hf1 := h.floor_snd_eq k (h.add_one_div_mem_Icc k) hh
  have hf2 := h.floor_snd_eq (k + 1) (h.div_mem_Icc (k + 1)) (by rwa [hcast])
  rw [hcast] at hs1 hf2
  constructor
  · rcases he1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hs1 with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [s1, e1, e2]; norm_num
    · rw [e2] at s2; omega
    · rw [e2] at s2; omega
    · rw [s1, e1, e2]; norm_num
  · simp only [chordStart, chordEnd, cellOf, Prod.snd_sub, hcast]
    rw [hf1, hf2]

/-- Across a horizontal wall the next arc starts at the point opposite to the end of the arc: the
abscissas in the two squares agree and the ordinate jumps against the direction of the
crossing. -/
theorem IsNormal.chordStart_succ_of_isHoriz (h : IsNormal N c w) (k : ℤ)
    (hv : IsHoriz c (((k : ℝ) + 1) / N)) :
    (chordStart N c (k + 1)).1 = (chordEnd N c k).1 ∧
      (chordStart N c (k + 1)).2 = (chordEnd N c k).2 - wallSign c (((k : ℝ) + 1) / N) := by
  have hcast : (((k + 1 : ℤ) : ℝ)) = (k : ℝ) + 1 := by push_cast; rfl
  have hv' : IsHoriz c (((k + 1 : ℤ) : ℝ) / N) := by rwa [hcast]
  have hh : ¬ IsVert c (((k : ℝ) + 1) / N) := fun hh =>
    h.2.1.not_isVert_and_isHoriz _ ⟨hh, hv⟩
  have hs1 := (h.chordStart_of_isHoriz (k + 1) hv').1
  have he1 := (h.chordEnd_of_isHoriz k hv).1
  have hf1 := h.floor_fst_eq k (h.add_one_div_mem_Icc k) hh
  have hf2 := h.floor_fst_eq (k + 1) (h.div_mem_Icc (k + 1)) (by rwa [hcast])
  rw [hcast] at hs1 hf2
  constructor
  · simp only [chordStart, chordEnd, cellOf, Prod.fst_sub, hcast]
    rw [hf1, hf2]
  · rcases he1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hs1 with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [s1, e1, e2]; norm_num
    · rw [e2] at s2; omega
    · rw [e2] at s2; omega
    · rw [s1, e1, e2]; norm_num

/-! ### Periodicity -/

/-- The chords of a lifted curve repeat with the period: starting points. -/
theorem IsPLoop.chordStart_add (hc : IsPLoop c w) (hN : 0 < N) (k : ℤ) :
    chordStart N c (k + N) = chordStart N c k := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : (((k + N : ℤ) : ℝ)) / N = (k : ℝ) / N + 1 := by push_cast; field_simp
  have h2 : ((((k + N : ℤ) : ℝ)) + 1 / 2) / N = ((k : ℝ) + 1 / 2) / N + 1 := by
    push_cast; field_simp; ring
  rw [chordStart, chordStart, h1, h2, hc.2.1, hc.2.1, cellOf_add_intCast, add_sub_add_right_eq_sub]

/-- The chords of a lifted curve repeat with the period: end points. -/
theorem IsPLoop.chordEnd_add (hc : IsPLoop c w) (hN : 0 < N) (k : ℤ) :
    chordEnd N c (k + N) = chordEnd N c k := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : ((((k + N : ℤ) : ℝ)) + 1) / N = ((k : ℝ) + 1) / N + 1 := by
    push_cast; field_simp; ring
  have h2 : ((((k + N : ℤ) : ℝ)) + 1 / 2) / N = ((k : ℝ) + 1 / 2) / N + 1 := by
    push_cast; field_simp; ring
  rw [chordEnd, chordEnd, h1, h2, hc.2.1, hc.2.1, cellOf_add_intCast, add_sub_add_right_eq_sub]

/-! ### The chord system -/

/-- **The chords of a curve in normal position.**  The chords of the arcs of a curve in normal
position with `N` wall points form a chord system of period `N`: an arc ends on the sides of
its square, not twice on the same side since no arc returns; the curve crosses every wall, so
the next arc starts at the opposite point of the opposite side; the chords of different arcs
are disjoint. -/
theorem IsNormal.isChordSystem (h : IsNormal N c w) :
    IsChordSystem N (chordStart N c) (chordEnd N c) := by
  have hlt : ∀ k : ℤ, (k : ℝ) / N < ((k : ℝ) + 1) / N := fun k =>
    (h.mid_mem_Ioo k).1.trans (h.mid_mem_Ioo k).2
  refine ⟨h.1, fun k => ?_, fun k => ?_, fun k hu hvu => ?_, fun k hu hvu => ?_,
    fun k l hkl => h.disjoint_chords hkl, h.2.1.chordStart_add h.1, h.2.1.chordEnd_add h.1,
    fun k => ⟨fun h0 => ?_, fun h1 => ?_, fun h0 => ?_, fun h1 => ?_⟩⟩
  · rcases h.isWall_div k with hv | hh
    · obtain ⟨h1, h2⟩ := h.chordStart_of_isVert k hv
      exact Or.inl ⟨h1.imp And.left And.left, h2⟩
    · obtain ⟨h1, h2⟩ := h.chordStart_of_isHoriz k hh
      exact Or.inr ⟨h1.imp And.left And.left, h2⟩
  · rcases h.isWall_add_one_div k with hv | hh
    · obtain ⟨h1, h2⟩ := h.chordEnd_of_isVert k hv
      exact Or.inl ⟨h1.symm.imp And.left And.left, h2⟩
    · obtain ⟨h1, h2⟩ := h.chordEnd_of_isHoriz k hh
      exact Or.inr ⟨h1.symm.imp And.left And.left, h2⟩
  · apply h.2.2.2.2
    simp only [chordStart, chordEnd, cellOf, Prod.fst_sub] at hu hvu
    rcases hu with hu | hu
    · exact ⟨_, _, hlt k, fun s hs => h.not_isWall k hs,
        Or.inl ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋, by linarith, by linarith⟩⟩
    · exact ⟨_, _, hlt k, fun s hs => h.not_isWall k hs,
        Or.inl ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ + 1, by push_cast; linarith,
          by push_cast; linarith⟩⟩
  · apply h.2.2.2.2
    simp only [chordStart, chordEnd, cellOf, Prod.snd_sub] at hu hvu
    rcases hu with hu | hu
    · exact ⟨_, _, hlt k, fun s hs => h.not_isWall k hs,
        Or.inr ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋, by linarith, by linarith⟩⟩
    · exact ⟨_, _, hlt k, fun s hs => h.not_isWall k hs,
        Or.inr ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ + 1, by push_cast; linarith,
          by push_cast; linarith⟩⟩
  · have hv : IsVert c (((k : ℝ) + 1) / N) := ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋, by
      simp only [chordEnd, cellOf, Prod.fst_sub] at h0
      linarith⟩
    obtain ⟨e1, e2⟩ := h.chordStart_succ_of_isVert k hv
    have hs : wallSign c (((k : ℝ) + 1) / N) = -1 := by
      rcases (h.chordEnd_of_isVert k hv).1 with ⟨q, -⟩ | ⟨-, q⟩
      · rw [h0] at q
        exact absurd q zero_ne_one
      · exact q
    rw [hs] at e1
    refine Prod.ext ?_ ?_
    · rw [e1, Prod.fst_add]
      push_cast
      ring
    · rw [e2, Prod.snd_add, add_zero]
  · have hv : IsVert c (((k : ℝ) + 1) / N) := ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).1⌋ + 1, by
      simp only [chordEnd, cellOf, Prod.fst_sub] at h1
      push_cast
      linarith⟩
    obtain ⟨e1, e2⟩ := h.chordStart_succ_of_isVert k hv
    have hs : wallSign c (((k : ℝ) + 1) / N) = 1 := by
      rcases (h.chordEnd_of_isVert k hv).1 with ⟨-, q⟩ | ⟨q, -⟩
      · exact q
      · rw [h1] at q
        exact absurd q one_ne_zero
    rw [hs] at e1
    refine Prod.ext ?_ ?_
    · rw [e1, Prod.fst_sub]
      push_cast
      ring
    · rw [e2, Prod.snd_sub, sub_zero]
  · have hv : IsHoriz c (((k : ℝ) + 1) / N) := ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋, by
      simp only [chordEnd, cellOf, Prod.snd_sub] at h0
      linarith⟩
    obtain ⟨e1, e2⟩ := h.chordStart_succ_of_isHoriz k hv
    have hs : wallSign c (((k : ℝ) + 1) / N) = -1 := by
      rcases (h.chordEnd_of_isHoriz k hv).1 with ⟨q, -⟩ | ⟨-, q⟩
      · rw [h0] at q
        exact absurd q zero_ne_one
      · exact q
    rw [hs] at e2
    refine Prod.ext ?_ ?_
    · rw [e1, Prod.fst_add, add_zero]
    · rw [e2, Prod.snd_add]
      push_cast
      ring
  · have hv : IsHoriz c (((k : ℝ) + 1) / N) := ⟨⌊(c (((k : ℝ) + 1 / 2) / N)).2⌋ + 1, by
      simp only [chordEnd, cellOf, Prod.snd_sub] at h1
      push_cast
      linarith⟩
    obtain ⟨e1, e2⟩ := h.chordStart_succ_of_isHoriz k hv
    have hs : wallSign c (((k : ℝ) + 1) / N) = 1 := by
      rcases (h.chordEnd_of_isHoriz k hv).1 with ⟨-, q⟩ | ⟨q, -⟩
      · exact q
      · rw [h1] at q
        exact absurd q one_ne_zero
    rw [hs] at e2
    refine Prod.ext ?_ ?_
    · rw [e1, Prod.fst_sub, sub_zero]
    · rw [e2, Prod.snd_sub]
      push_cast
      ring

/-! ### Chords at the corners -/

/-- The sides of the square on which an arc from a vertical to a horizontal wall starts and
ends, read off from the position of its end points. -/
theorem IsNormal.sides_of_isVert_of_isHoriz (h : IsNormal N c w) (k : ℤ)
    (hv : IsVert c ((k : ℝ) / N)) (hh : IsHoriz c (((k : ℝ) + 1) / N)) :
    ((c ((k : ℝ) / N)).1 < (c (((k : ℝ) + 1) / N)).1 → (chordStart N c k).1 = 0) ∧
      ((c (((k : ℝ) + 1) / N)).1 < (c ((k : ℝ) / N)).1 → (chordStart N c k).1 = 1) ∧
      ((c (((k : ℝ) + 1) / N)).2 < (c ((k : ℝ) / N)).2 → (chordEnd N c k).2 = 0) ∧
      ((c ((k : ℝ) / N)).2 < (c (((k : ℝ) + 1) / N)).2 → (chordEnd N c k).2 = 1) := by
  obtain ⟨hP, hP0, hP1⟩ := h.chordStart_of_isVert k hv
  obtain ⟨hQ, hQ0, hQ1⟩ := h.chordEnd_of_isHoriz k hh
  have dx : (chordEnd N c k).1 - (chordStart N c k).1 =
      (c (((k : ℝ) + 1) / N)).1 - (c ((k : ℝ) / N)).1 := by
    simp only [chordStart, chordEnd, Prod.fst_sub]
    ring
  have dy : (chordEnd N c k).2 - (chordStart N c k).2 =
      (c (((k : ℝ) + 1) / N)).2 - (c ((k : ℝ) / N)).2 := by
    simp only [chordStart, chordEnd, Prod.snd_sub]
    ring
  refine ⟨fun hx => ?_, fun hx => ?_, fun hy => ?_, fun hy => ?_⟩
  · rcases hP with ⟨p, -⟩ | ⟨p, -⟩
    · exact p
    · exfalso; linarith
  · rcases hP with ⟨p, -⟩ | ⟨p, -⟩
    · exfalso; linarith
    · exact p
  · rcases hQ with ⟨q, -⟩ | ⟨q, -⟩
    · exfalso; linarith
    · exact q
  · rcases hQ with ⟨q, -⟩ | ⟨q, -⟩
    · exact q
    · exfalso; linarith

/-- The sides of the square on which an arc from a horizontal to a vertical wall starts and
ends, read off from the position of its end points. -/
theorem IsNormal.sides_of_isHoriz_of_isVert (h : IsNormal N c w) (k : ℤ)
    (hh : IsHoriz c ((k : ℝ) / N)) (hv : IsVert c (((k : ℝ) + 1) / N)) :
    ((c ((k : ℝ) / N)).2 < (c (((k : ℝ) + 1) / N)).2 → (chordStart N c k).2 = 0) ∧
      ((c (((k : ℝ) + 1) / N)).2 < (c ((k : ℝ) / N)).2 → (chordStart N c k).2 = 1) ∧
      ((c (((k : ℝ) + 1) / N)).1 < (c ((k : ℝ) / N)).1 → (chordEnd N c k).1 = 0) ∧
      ((c ((k : ℝ) / N)).1 < (c (((k : ℝ) + 1) / N)).1 → (chordEnd N c k).1 = 1) := by
  obtain ⟨hP, hP0, hP1⟩ := h.chordStart_of_isHoriz k hh
  obtain ⟨hQ, hQ0, hQ1⟩ := h.chordEnd_of_isVert k hv
  have dx : (chordEnd N c k).1 - (chordStart N c k).1 =
      (c (((k : ℝ) + 1) / N)).1 - (c ((k : ℝ) / N)).1 := by
    simp only [chordStart, chordEnd, Prod.fst_sub]
    ring
  have dy : (chordEnd N c k).2 - (chordStart N c k).2 =
      (c (((k : ℝ) + 1) / N)).2 - (c ((k : ℝ) / N)).2 := by
    simp only [chordStart, chordEnd, Prod.snd_sub]
    ring
  refine ⟨fun hy => ?_, fun hy => ?_, fun hx => ?_, fun hx => ?_⟩
  · rcases hP with ⟨p, -⟩ | ⟨p, -⟩
    · exact p
    · exfalso; linarith
  · rcases hP with ⟨p, -⟩ | ⟨p, -⟩
    · exfalso; linarith
    · exact p
  · rcases hQ with ⟨q, -⟩ | ⟨q, -⟩
    · exfalso; linarith
    · exact q
  · rcases hQ with ⟨q, -⟩ | ⟨q, -⟩
    · exact q
    · exfalso; linarith

/-- **Arcs round all four corners.**  A curve in normal position with corner arcs of both kinds
has an arc whose chord cuts off any given corner of the unit square. -/
theorem IsNormal.exists_isCornerChord (h : IsNormal N c w) (ha : arcCount N (IsAlpha c) ≠ 0)
    (hb : arcCount N (IsBeta c) ≠ 0) {e : ℝ × ℝ} (he₁ : e.1 = 0 ∨ e.1 = 1)
    (he₂ : e.2 = 0 ∨ e.2 = 1) :
    ∃ k : ℤ, IsCornerChord e (chordStart N c k) (chordEnd N c k) := by
  obtain ⟨⟨k00, h00⟩, ⟨k11, h11⟩⟩ := h.exists_isCorner00_isCorner11 ha
  obtain ⟨⟨k10, h10⟩, ⟨k01, h01⟩⟩ := h.exists_isCorner10_isCorner01 hb
  rcases he₁ with e1 | e1 <;> rcases he₂ with e2 | e2
  · refine ⟨k00, ?_⟩
    rcases h00 with ⟨hv, hh, hx, hy⟩ | ⟨hh, hv, hx, hy⟩
    · have hs := h.sides_of_isVert_of_isHoriz k00 hv hh
      exact Or.inl ⟨(hs.1 hx).trans e1.symm, (hs.2.2.1 hy).trans e2.symm⟩
    · have hs := h.sides_of_isHoriz_of_isVert k00 hh hv
      exact Or.inr ⟨(hs.1 hy).trans e2.symm, (hs.2.2.1 hx).trans e1.symm⟩
  · refine ⟨k01, ?_⟩
    rcases h01 with ⟨hv, hh, hx, hy⟩ | ⟨hh, hv, hx, hy⟩
    · have hs := h.sides_of_isVert_of_isHoriz k01 hv hh
      exact Or.inl ⟨(hs.1 hx).trans e1.symm, (hs.2.2.2 hy).trans e2.symm⟩
    · have hs := h.sides_of_isHoriz_of_isVert k01 hh hv
      exact Or.inr ⟨(hs.2.1 hy).trans e2.symm, (hs.2.2.1 hx).trans e1.symm⟩
  · refine ⟨k10, ?_⟩
    rcases h10 with ⟨hv, hh, hx, hy⟩ | ⟨hh, hv, hx, hy⟩
    · have hs := h.sides_of_isVert_of_isHoriz k10 hv hh
      exact Or.inl ⟨(hs.2.1 hx).trans e1.symm, (hs.2.2.1 hy).trans e2.symm⟩
    · have hs := h.sides_of_isHoriz_of_isVert k10 hh hv
      exact Or.inr ⟨(hs.1 hy).trans e2.symm, (hs.2.2.2 hx).trans e1.symm⟩
  · refine ⟨k11, ?_⟩
    rcases h11 with ⟨hv, hh, hx, hy⟩ | ⟨hh, hv, hx, hy⟩
    · have hs := h.sides_of_isVert_of_isHoriz k11 hv hh
      exact Or.inl ⟨(hs.2.1 hx).trans e1.symm, (hs.2.2.2 hy).trans e2.symm⟩
    · have hs := h.sides_of_isHoriz_of_isVert k11 hh hv
      exact Or.inr ⟨(hs.2.1 hy).trans e2.symm, (hs.2.2.2 hx).trans e1.symm⟩

end Skein.Punctured
