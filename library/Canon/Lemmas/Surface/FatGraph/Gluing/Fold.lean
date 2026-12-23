/-
The square of a half block and the triangle of a rectangle into which it is folded.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Profile

/-!
# Folded squares

A point `u` of a half block of a profile and a share `l` of the way from the profile up to the
top give a point of the triangle `b ≤ a` of the unit square: `b` is `l * u`, and `a` grows with
`u`.  The bottom side follows the ramp, so the room of a corner, with the side `u = 0`, becomes
the corner alone; everything else is folded one to one.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Contour.foldPt`, `Surface.Contour.foldRead`: the folding and maps read through it.
* `Surface.Contour.foldPt_inj`: the folding is injective off the corner.
-/

noncomputable section

open Set Filter
open scoped Topology Classical

namespace Surface

namespace Contour

variable {c u l a b : ℝ} {Z : Type*}

/-- The place `a` in the row `b = w`, `m` after the diagonal. -/
def foldRow (c w m : ℝ) : ℝ :=
  w + w * m + (1 - w) * max 0 ((m - c * (1 - w)) / (1 - c))

/-- The point of the triangle of a point of the square. -/
def foldPt (c u l : ℝ) : ℝ × ℝ :=
  (foldRow c (l * u) (u - l * u), l * u)

/-- The value of a map on the square at a point of the triangle. -/
def foldRead (P : ℝ → ℝ → Z) (c a b : ℝ) : Z :=
  if h : ∃ p : ℝ × ℝ, p ∈ Icc 0 1 ×ˢ Icc 0 1 ∧ foldPt c p.1 p.2 = (a, b) then
    P h.choose.1 h.choose.2
  else P 0 0

/-- The triangle. -/
def triangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

theorem foldPt_bottom (c u : ℝ) : foldPt c u 0 = (ramp c u, 0) := by
  simp [foldPt, foldRow, ramp]

theorem foldPt_zero (hc : c ∈ Icc (0 : ℝ) (1 / 2)) (l : ℝ) : foldPt c 0 l = (0, 0) := by
  have : -c / (1 - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hc.1])
      (by linarith [hc.2])
  simp [foldPt, foldRow, this]

theorem foldPt_diag (hc : c ∈ Icc (0 : ℝ) (1 / 2)) (hu : u ≤ 1) : foldPt c u 1 = (u, u) := by
  have : -(c * (1 - u)) / (1 - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (mul_nonneg hc.1 (by linarith))) (by linarith [hc.2])
  simp [foldPt, foldRow, this]

theorem foldRow_end (hc : c ∈ Icc (0 : ℝ) (1 / 2)) {w : ℝ} (hw : w ≤ 1) :
    foldRow c w (1 - w) = 1 := by
  rw [foldRow, show 1 - w - c * (1 - w) = (1 - w) * (1 - c) by ring,
    mul_div_cancel_right₀ _ (by linarith [hc.2] : (1 : ℝ) - c ≠ 0), max_eq_right (by linarith)]
  ring

theorem foldPt_side (hc : c ∈ Icc (0 : ℝ) (1 / 2)) (hl : l ≤ 1) : foldPt c 1 l = (1, l) := by
  rw [foldPt, mul_one, foldRow_end hc hl]

theorem foldRow_lt (hc : c ∈ Icc (0 : ℝ) (1 / 2)) {w m n : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hmn : m < n) : foldRow c w m < foldRow c w n := by
  have h1 : (m - c * (1 - w)) / (1 - c) ≤ (n - c * (1 - w)) / (1 - c) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith [hc.2])
  have h2 := mul_le_mul_of_nonneg_left (max_le_max (le_refl (0 : ℝ)) h1) (sub_nonneg.2 hw1)
  have := mul_lt_mul_of_pos_left hmn hw
  simp only [foldRow]
  linarith

theorem foldRow_mono (hc : c ∈ Icc (0 : ℝ) (1 / 2)) {w : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    Monotone (foldRow c w) := fun m n hmn => by
  have h1 : (m - c * (1 - w)) / (1 - c) ≤ (n - c * (1 - w)) / (1 - c) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith [hc.2])
  have h2 := mul_le_mul_of_nonneg_left (max_le_max (le_refl (0 : ℝ)) h1) (sub_nonneg.2 hw1)
  have := mul_le_mul_of_nonneg_left hmn hw
  simp only [foldRow]
  linarith

theorem le_foldRow {w m : ℝ} (hw : 0 ≤ w) (hw1 : w ≤ 1) (hm : 0 ≤ m) : w ≤ foldRow c w m := by
  have := mul_nonneg hw hm
  have := mul_nonneg (sub_nonneg.2 hw1) (le_max_left 0 ((m - c * (1 - w)) / (1 - c)))
  simp only [foldRow]
  linarith

theorem foldPt_mem (hc : c ∈ Icc (0 : ℝ) (1 / 2)) (hu : u ∈ Icc (0 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) : foldPt c u l ∈ triangle := by
  have hw : 0 ≤ l * u := mul_nonneg hl.1 hu.1
  have hwu : l * u ≤ u := mul_le_of_le_one_left hu.1 hl.2
  refine ⟨hw, le_foldRow hw (hwu.trans hu.2) (by linarith), ?_⟩
  exact (foldRow_mono hc hw (hwu.trans hu.2) (show u - l * u ≤ 1 - l * u by linarith [hu.2])).trans
    (foldRow_end hc (hwu.trans hu.2)).le

theorem exists_foldPt_eq (hc : c ∈ Icc (0 : ℝ) (1 / 2)) {p : ℝ × ℝ} (hp : p ∈ triangle) :
    ∃ q : ℝ × ℝ, q ∈ Icc 0 1 ×ˢ Icc 0 1 ∧ foldPt c q.1 q.2 = p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨hb, hba, ha⟩ : 0 ≤ b ∧ b ≤ a ∧ a ≤ 1 := hp
  have hb1 : b ≤ 1 := hba.trans ha
  have h0 : foldRow c b 0 = b := by
    have : -(c * (1 - b)) / (1 - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (mul_nonneg hc.1 (sub_nonneg.2 hb1))) (by linarith [hc.2])
    simp [foldRow, this]
  obtain ⟨m, hm, hma⟩ := intermediate_value_Icc (f := foldRow c b) (sub_nonneg.2 hb1)
    (by unfold foldRow; fun_prop) (show a ∈ Icc _ _ by rw [h0, foldRow_end hc hb1]; exact ⟨hba, ha⟩)
  rcases (add_nonneg hm.1 hb).eq_or_lt with e | e
  · refine ⟨(0, 0), by simp, ?_⟩
    have hb0 : b = 0 := by linarith [hm.1]
    have hm0 : m = 0 := by linarith [hm.1]
    rw [foldPt_zero hc, ← hma, hm0, h0, hb0]
  · refine ⟨(m + b, b / (m + b)), ⟨⟨e.le, by linarith [hm.2]⟩,
      div_nonneg hb e.le, (div_le_one e).2 (by linarith [hm.1])⟩, ?_⟩
    simp only [foldPt, div_mul_cancel₀ b e.ne', add_sub_cancel_right, hma]

/-- The points folded to the corner. -/
theorem foldPt_eq_zero_iff (hc : c ∈ Icc (0 : ℝ) (1 / 2)) (hu : u ∈ Icc (0 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) : foldPt c u l = (0, 0) ↔ u = 0 ∨ l = 0 ∧ u ≤ c := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [foldPt] at h1 h2
    rcases mul_eq_zero.1 h2 with rfl | h3
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra hlt
      have := (ramp_pos_iff (v := u) (show c < 1 by linarith [hc.2])).2 (not_le.1 hlt)
      simp only [zero_mul, sub_zero, foldRow, mul_one, zero_add, one_mul] at h1
      exact this.ne' h1
    · exact Or.inl h3
  · rintro (rfl | ⟨rfl, h⟩)
    · exact foldPt_zero hc l
    · rw [foldPt_bottom, ramp_of_le (by linarith [hc.2]) h]

/-- Off the corner the folding is one to one. -/
theorem foldPt_inj (hc : c ∈ Icc (0 : ℝ) (1 / 2)) {u' l' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hl : l ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (h : foldPt c u l = foldPt c u' l') (hne : foldPt c u l ≠ (0, 0)) : u = u' ∧ l = l' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [foldPt] at h1 h2
  have hu0 : u ≠ 0 := fun e => hne ((foldPt_eq_zero_iff hc hu hl).2 (Or.inl e))
  have key : u = u' := by
    rcases (mul_nonneg hl.1 hu.1).eq_or_lt with e | e
    · rw [← h2, ← e] at h1
      simp only [sub_zero, foldRow, zero_mul, mul_one, zero_add, one_mul] at h1
      have hcu : c < u := not_le.1 fun hle => hne ((foldPt_eq_zero_iff hc hu hl).2
        (Or.inr ⟨(mul_eq_zero.1 e.symm).resolve_right hu0, hle⟩))
      have h3 : 0 < (u - c) / (1 - c) := div_pos (sub_pos.2 hcu) (by linarith [hc.2])
      rw [max_eq_right h3.le] at h1
      rcases max_choice 0 ((u' - c) / (1 - c)) with e' | e' <;> rw [e'] at h1
      · exact absurd h1 h3.ne'
      · rw [div_left_inj' (by linarith [hc.2] : (1 : ℝ) - c ≠ 0)] at h1
        linarith
    · have hw1 : l * u ≤ 1 := mul_le_one₀ hl.2 hu.1 hu.2
      rcases lt_trichotomy (u - l * u) (u' - l' * u') with hlt | heq | hlt
      · exact absurd (h2 ▸ h1 : foldRow c (l * u) (u - l * u) = foldRow c (l * u) (u' - l' * u'))
          (foldRow_lt hc e hw1 hlt).ne
      · linarith
      · exact absurd (h2 ▸ h1 : foldRow c (l * u) (u - l * u) = foldRow c (l * u) (u' - l' * u'))
          (foldRow_lt hc e hw1 hlt).ne'
  subst key
  exact ⟨rfl, mul_right_cancel₀ hu0 h2⟩

/-- A map which is constant on the points folded to the corner is read through the folding. -/
theorem foldRead_foldPt (hc : c ∈ Icc (0 : ℝ) (1 / 2)) {P : ℝ → ℝ → Z}
    (hP : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, (u = 0 ∨ l = 0 ∧ u ≤ c) → P u l = P 0 0)
    (hu : u ∈ Icc (0 : ℝ) 1) (hl : l ∈ Icc (0 : ℝ) 1) :
    foldRead P c (foldPt c u l).1 (foldPt c u l).2 = P u l := by
  have hex : ∃ p : ℝ × ℝ, p ∈ Icc 0 1 ×ˢ Icc 0 1 ∧
      foldPt c p.1 p.2 = ((foldPt c u l).1, (foldPt c u l).2) := ⟨(u, l), ⟨hu, hl⟩, rfl⟩
  rw [foldRead, dif_pos hex]
  obtain ⟨⟨hu', hl'⟩, he⟩ := hex.choose_spec
  by_cases h0 : foldPt c u l = (0, 0)
  · rw [hP u hu l hl ((foldPt_eq_zero_iff hc hu hl).1 h0),
      hP _ hu' _ hl' ((foldPt_eq_zero_iff hc hu' hl').1 (he.trans h0))]
  · obtain ⟨e1, e2⟩ := foldPt_inj hc hu hl hu' he.symm h0
    rw [← e1, ← e2]

end Contour

end Surface

end
