/-
A band between two chords in the disc.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.BandShape

/-!
# A band between two chords

A convex region of the disc lies between two others which it meets in two chords.  A band is the
quadrilateral cut from it by two lines between inner points of the chords.  A homeomorphism of
the disc, fixed on the circle and outside the three regions, carries the two pieces that the lines
between the ends of the chords cut off onto the two pieces beside the band, and what is between
them onto the two outer regions with the band.

* `NormalSurfaces.IsBandQuad.exists_homeomorph`: the homeomorphism.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric BallCut
open scoped Topology

namespace NormalSurfaces

open ChordHull

namespace IsBandQuad

variable {A D B : Set E₂} {a₁ a₂ b₁ b₂ : E₂} (h : IsBandQuad A D B a₁ a₂ b₁ b₂)
include h

omit h in
/-- Points in open sets stay there along short steps. -/
private theorem exists_step {O O' : Set E₂} (hO : IsOpen O) (hO' : IsOpen O') {p q p' q' : E₂}
    (hp : p ∈ O) (hq : q ∈ O) (hp' : p' ∈ O) (hq' : q' ∈ O) (hpA : p' ∈ O') (hqA : q' ∈ O') :
    ∃ ε : ℝ, 0 < ε ∧ p - ε • (q - p) ∈ O ∧ p + (1 + ε) • (q - p) ∈ O ∧
      p' - ε • (q' - p') ∈ O ∧ p' + (1 + ε) • (q' - p') ∈ O ∧
      p' - ε • (q' - p') ∈ O' ∧ p' + (1 + ε) • (q' - p') ∈ O' := by
  have key : ∀ {V : Set E₂} {c : ℝ → E₂}, IsOpen V → Continuous c → c 0 ∈ V →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ V := fun hV hc h0 =>
    ((hc.tendsto 0).eventually (hV.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hh⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ))
    ((key hO (c := fun t => p - t • (q - p)) (by fun_prop) (by simpa using hp)).and
    ((key hO (c := fun t => p + (1 + t) • (q - p)) (by fun_prop) (by simpa using hq)).and
    ((key hO (c := fun t => p' - t • (q' - p')) (by fun_prop) (by simpa using hp')).and
    ((key hO (c := fun t => p' + (1 + t) • (q' - p')) (by fun_prop) (by simpa using hq')).and
    ((key hO' (c := fun t => p' - t • (q' - p')) (by fun_prop) (by simpa using hpA)).and
    (key hO' (c := fun t => p' + (1 + t) • (q' - p')) (by fun_prop)
      (by simpa using hqA)))))))).exists
  exact ⟨ε, hε, hh⟩

/-- The corners of the bends are inside the union of the regions. -/
private theorem mem_interior_corners :
    (1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • a₂ ∈ interior (A ∪ D ∪ B) ∧
      (1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • bandPoint a₂ a₁ ∈ interior (A ∪ D ∪ B) ∧
      bandPoint a₂ a₁ ∈ interior (A ∪ D ∪ B) ∧ bandPoint b₁ b₂ ∈ interior (A ∪ D ∪ B) := by
  obtain ⟨s1, s2, s3, s4⟩ := h.signs
  obtain ⟨-, ⟨hz0A, hz0D⟩, -⟩ := h.bandPoint_mem
  set U := A ∪ D ∪ B
  set z := bandPoint a₂ a₁
  set z' := bandPoint b₁ b₂
  have e13 : (2 / 3 : ℝ) + 1 / 3 = 1 := by norm_num
  have h10 : 0 < side b₁ a₂ z := by
    show 0 < side b₁ a₂ ((2 / 3 : ℝ) • a₂ + (1 / 3 : ℝ) • a₁)
    rw [side_combo e13, side_right]
    simp only [side] at *
    linarith
  obtain ⟨w, hw, hw0⟩ := h.exists_first
  obtain ⟨p, hp, hp0⟩ := h.exists_left
  obtain ⟨p', hp', hp0'⟩ := h.exists_right
  have hA : ∀ {x}, x ∈ A → x ∈ U := fun hx => .inl (.inl hx)
  have hD : ∀ {x}, x ∈ D → x ∈ U := fun hx => .inl (.inr hx)
  have hB : ∀ {x}, x ∈ B → x ∈ U := fun hx => .inr hx
  have hz : z ∈ interior U := by
    have := mem_interior_of_sides h.convex_union (hA h.mem_left.2.1) (hA h.mem_left.1.1)
      (hB h.mem_right.1.2) (hA hp) (by rw [side_swap]; linarith) (by rw [side_swap]; linarith)
      (r := 1 / 3) (by constructor <;> norm_num)
    rwa [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at this
  have hz' : z' ∈ interior U := by
    have := mem_interior_of_sides h.convex_union (hB h.mem_right.1.2) (hB h.mem_right.2.2)
      (hB hp') (hA h.mem_left.1.1) hp0' s3 (r := 1 / 3) (by constructor <;> norm_num)
    rwa [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at this
  refine ⟨?_, ?_, hz, hz'⟩
  · have := mem_interior_of_sides h.convex_union (hB h.mem_right.1.2) (hA h.mem_left.2.1)
      (hD hz0D) (hD hw) h10 hw0 (r := 1 / 2) (by constructor <;> norm_num)
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
  · rw [add_comm]
    exact h.convex_union.combo_interior_self_mem_interior hz (hB h.mem_right.1.2) (by norm_num)
      (by norm_num) (by norm_num)

/-- Where the corners of the band are, seen from the lines. -/
private theorem band_signs :
    side ((1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂) ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂)
        (bandPoint a₂ a₁) < 0 ∧
      side ((1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂) ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂)
        (bandPoint b₁ b₂) < 0 ∧
      0 < side b₁ a₂ (bandPoint a₂ a₁) ∧ side a₁ a₂ (bandPoint a₂ a₁) = 0 ∧
      side a₁ a₂ (bandPoint b₁ b₂) < 0 ∧ 0 < side b₁ (bandPoint a₂ a₁) (bandPoint b₁ b₂) := by
  obtain ⟨s1, s2, s3, s4⟩ := h.signs
  obtain ⟨l1, l2, l3, l4⟩ := h.side_middle
  set P := (1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂
  set R := (1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂
  set z := bandPoint a₂ a₁
  set z' := bandPoint b₁ b₂
  have e13 : (2 / 3 : ℝ) + 1 / 3 = 1 := by norm_num
  have hP : side P R P = 0 := side_left _ _
  have hR : side P R R = 0 := side_right _ _
  have hzL : side P R z < 0 := by
    have e : (1 / 2 : ℝ) * side P R a₁ + 1 / 2 * side P R a₂ = 0 := by
      rw [← side_combo (by norm_num)]; exact hR
    show side P R ((2 / 3 : ℝ) • a₂ + (1 / 3 : ℝ) • a₁) < 0
    rw [side_combo e13]
    linarith
  have hzL' : side P R z' < 0 := by
    have e : (1 / 2 : ℝ) * side P R b₁ + 1 / 2 * side P R b₂ = 0 := by
      rw [← side_combo (by norm_num)]; exact hP
    show side P R ((2 / 3 : ℝ) • b₁ + (1 / 3 : ℝ) • b₂) < 0
    rw [side_combo e13]
    linarith
  have h10 : 0 < side b₁ a₂ z := by
    show 0 < side b₁ a₂ ((2 / 3 : ℝ) • a₂ + (1 / 3 : ℝ) • a₁)
    rw [side_combo e13, side_right]
    simp only [side] at *
    linarith
  have hzA : side a₁ a₂ z = 0 := by
    show side a₁ a₂ ((2 / 3 : ℝ) • a₂ + (1 / 3 : ℝ) • a₁) = 0
    rw [side_combo e13, side_left, side_right]
    ring
  have hz'A : side a₁ a₂ z' < 0 := by
    show side a₁ a₂ ((2 / 3 : ℝ) • b₁ + (1 / 3 : ℝ) • b₂) < 0
    rw [side_combo e13]
    linarith
  have h20 : 0 < side b₁ z z' := by
    show 0 < side b₁ z ((2 / 3 : ℝ) • b₁ + (1 / 3 : ℝ) • b₂)
    rw [side_combo e13, side_left]
    simp only [z, bandPoint, side_combo_mid e13]
    simp only [side] at *
    linarith
  exact ⟨hzL, hzL', h10, hzA, hz'A, h20⟩

omit h in
/-- A point on the line of a chord has nothing behind it on the far side. -/
private theorem behind_line {u v z p q : E₂} (hz : side u v z = 0) (hp : side u v p < 0)
    (hq : side u v q < 0) {α β : ℝ} (ha : α ≤ 0) (hb : β ≤ 0) (hab : α + β < 0) :
    ¬ side u v (z + α • (p - z) + β • (q - z)) ≤ 0 := by
  intro h2
  have e : side u v (z + α • (p - z) + β • (q - z)) =
      side u v z + α * (side u v p - side u v z) + β * (side u v q - side u v z) := by
    simp [side]; ring
  rw [e, hz] at h2
  rcases lt_or_eq_of_le ha with hlt | rfl
  · nlinarith [mul_pos_of_neg_of_neg hlt hp, mul_nonneg_of_nonpos_of_nonpos hb hq.le]
  · nlinarith [mul_pos_of_neg_of_neg (by linarith : β < 0) hq]

/-- Two bends at the lines through the first corners carry the piece beyond the first line onto
that beside the band. -/
private theorem image_two_bends {f1 f2 : E₂ ≃ₜ E₂}
    (i1 : f1 '' ((A ∪ D ∪ B) ∩ {x | side b₁ a₂ x ≤ 0}) =
      (A ∪ D ∪ B) ∩ {x | side b₁ (bandPoint a₂ a₁) x ≤ 0 ∧ side (bandPoint a₂ a₁) a₂ x ≤ 0})
    (i1' : f1 '' ((A ∪ D ∪ B) ∩ {x | side b₁ a₂ x < 0}) =
      (A ∪ D ∪ B) ∩ {x | side b₁ (bandPoint a₂ a₁) x < 0 ∧ side (bandPoint a₂ a₁) a₂ x < 0})
    (i2 : f2 '' (((A ∪ D ∪ B) ∩ {x | side a₁ a₂ x ≤ 0}) ∩ {x | side b₁ (bandPoint a₂ a₁) x ≤ 0}) =
      ((A ∪ D ∪ B) ∩ {x | side a₁ a₂ x ≤ 0}) ∩
        {x | side b₁ (bandPoint b₁ b₂) x ≤ 0 ∧ side (bandPoint b₁ b₂) (bandPoint a₂ a₁) x ≤ 0})
    (i2' : f2 '' (((A ∪ D ∪ B) ∩ {x | side a₁ a₂ x ≤ 0}) ∩ {x | side b₁ (bandPoint a₂ a₁) x < 0}) =
      ((A ∪ D ∪ B) ∩ {x | side a₁ a₂ x ≤ 0}) ∩
        {x | side b₁ (bandPoint b₁ b₂) x < 0 ∧ side (bandPoint b₁ b₂) (bandPoint a₂ a₁) x < 0})
    (hf2A : ∀ x, f2 x ≠ x → side a₁ a₂ x < 0) :
    f2 ∘ f1 '' ((A ∪ D ∪ B) ∩ {x | side b₁ a₂ x ≤ 0}) =
      D ∩ {x | side (bandPoint b₁ b₂) (bandPoint a₂ a₁) x ≤ 0} ∧
    f2 ∘ f1 '' ((A ∪ D ∪ B) ∩ {x | side b₁ a₂ x < 0}) =
      (A ∪ D ∪ B) ∩ {x | side a₁ a₂ x < 0 ∧ side b₁ b₂ x < 0 ∧
        side (bandPoint b₁ b₂) (bandPoint a₂ a₁) x < 0} := by
  set z := bandPoint a₂ a₁
  set z' := bandPoint b₁ b₂
  set U := A ∪ D ∪ B
  set V := U ∩ {x | side a₁ a₂ x ≤ 0}
  have e13 : (2 / 3 : ℝ) + 1 / 3 = 1 := by norm_num
  -- the lines of the bends, read as the chords
  have c1 : ∀ x, side z a₂ x = 1 / 3 * side a₁ a₂ x := fun x => by
    show side ((2 / 3 : ℝ) • a₂ + (1 / 3 : ℝ) • a₁) a₂ x = _
    rw [side_combo_left e13, side_same_ends]
    ring
  have c2 : ∀ x, side b₁ z' x = 1 / 3 * side b₁ b₂ x := fun x => by
    show side b₁ ((2 / 3 : ℝ) • b₁ + (1 / 3 : ℝ) • b₂) x = _
    rw [side_combo_mid e13, side_same_ends]
    ring
  refine ⟨?_, ?_⟩
  · rw [image_comp, i1]
    rw [show U ∩ {x | side b₁ z x ≤ 0 ∧ side z a₂ x ≤ 0} = V ∩ {x | side b₁ z x ≤ 0} by
      ext x; simp only [V, mem_inter_iff, mem_ofPred_eq, c1]
      exact ⟨fun ⟨hU, h1, h2⟩ => ⟨⟨hU, by linarith⟩, h1⟩,
        fun ⟨⟨hU, h2⟩, h1⟩ => ⟨hU, h1, by linarith⟩⟩]
    rw [i2]
    ext x
    simp only [V, mem_inter_iff, mem_ofPred_eq, c2]
    constructor
    · rintro ⟨⟨hU, hA'⟩, hB', hl⟩
      exact ⟨(h.mem_mid_iff hU).2 ⟨hA', by linarith⟩, hl⟩
    · rintro ⟨hD, hl⟩
      exact ⟨⟨.inl (.inr hD), (h.beside_mid x hD).1⟩, by linarith [(h.beside_mid x hD).2], hl⟩
  · rw [image_comp, i1']
    rw [show U ∩ {x | side b₁ z x < 0 ∧ side z a₂ x < 0} =
      (V ∩ {x | side b₁ z x < 0}) ∩ {x | side a₁ a₂ x < 0} by
      ext x; simp only [V, mem_inter_iff, mem_ofPred_eq, c1]
      exact ⟨fun ⟨hU, h1, h2⟩ => ⟨⟨⟨hU, by linarith⟩, h1⟩, by linarith⟩,
        fun ⟨⟨⟨hU, _⟩, h1⟩, h2⟩ => ⟨hU, h1, by linarith⟩⟩]
    rw [image_inter f2.injective, i2',
      image_bend_eq_self (f := f2) (C := {x | side a₁ a₂ x < 0}) hf2A]
    ext x
    simp only [V, mem_inter_iff, mem_ofPred_eq, c2]
    exact ⟨fun ⟨⟨⟨hU, _⟩, h1, h2⟩, h3⟩ => ⟨hU, h3, by linarith, h2⟩,
      fun ⟨hU, h3, h1, h2⟩ => ⟨⟨⟨hU, h3.le⟩, by linarith, h2⟩, h3⟩⟩

/-- Half of the homeomorphism: the piece beside the first line is pushed to the band. -/
theorem exists_homeomorph_half : ∃ f : E₂ ≃ₜ E₂,
    (∀ x, f x ≠ x → x ∈ interior (A ∪ D ∪ B) ∧
      side ((1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂) ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂) x < 0) ∧
    f '' ((A ∪ D ∪ B) ∩ {x | side b₁ a₂ x ≤ 0}) =
      D ∩ {x | side (bandPoint b₁ b₂) (bandPoint a₂ a₁) x ≤ 0} ∧
    f '' ((A ∪ D ∪ B) ∩ {x | side b₁ a₂ x < 0}) =
      (A ∪ D ∪ B) ∩ {x | side a₁ a₂ x < 0 ∧ side b₁ b₂ x < 0 ∧
        side (bandPoint b₁ b₂) (bandPoint a₂ a₁) x < 0} := by
  obtain ⟨s1, s2, s3, s4⟩ := h.signs
  obtain ⟨l1, l2, l3, l4⟩ := h.side_middle
  obtain ⟨hzL, hzL', h10, hzA, hz'A, h20⟩ := h.band_signs
  set U := A ∪ D ∪ B
  set P := (1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂
  set R := (1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂
  set z := bandPoint a₂ a₁
  set z' := bandPoint b₁ b₂
  -- the inside of the union
  obtain ⟨hq1, hq2, hzi, hzi'⟩ := h.mem_interior_corners
  set q1 := (1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • a₂
  set q2 := (1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • z
  have hq1L : side P R q1 < 0 := by rw [side_combo (by norm_num)]; linarith
  have hq2L : side P R q2 < 0 := by rw [side_combo (by norm_num)]; linarith
  have hq2A : side a₁ a₂ q2 < 0 := by rw [side_combo (by norm_num)]; linarith
  -- the height of the kites
  obtain ⟨ε, hε, e1, e2, e3, e4, e5, e6⟩ : ∃ ε : ℝ, 0 < ε ∧
      q1 - ε • (z - q1) ∈ interior U ∩ {x | side P R x < 0} ∧
      q1 + (1 + ε) • (z - q1) ∈ interior U ∩ {x | side P R x < 0} ∧
      q2 - ε • (z' - q2) ∈ interior U ∩ {x | side P R x < 0} ∧
      q2 + (1 + ε) • (z' - q2) ∈ interior U ∩ {x | side P R x < 0} ∧
      side a₁ a₂ (q2 - ε • (z' - q2)) < 0 ∧ side a₁ a₂ (q2 + (1 + ε) • (z' - q2)) < 0 := by
    exact exists_step (isOpen_interior.inter (isOpen_lt (continuous_side P R) continuous_const))
      (isOpen_lt (continuous_side a₁ a₂) continuous_const) ⟨hq1, hq1L⟩ ⟨hzi, hzL⟩ ⟨hq2, hq2L⟩
      ⟨hzi', hzL'⟩ hq2A hz'A
  set f1 := bend h10.ne' hε
  set f2 := bend h20.ne' hε
  have hB1 : b₁ ∈ U := .inr h.mem_right.1.2
  have hA2 : a₂ ∈ U := .inl (.inl h.mem_left.2.1)
  have hz0 : z ∈ U := interior_subset hzi
  have swapL : ∀ {x}, side P R x < 0 → 0 < side R P x := fun {x} hx => by
    rw [side_swap]; linarith
  have hf1 : ∀ x, f1 x ≠ x → x ∈ interior U ∧ side P R x < 0 := fun x hx =>
    ⟨mem_interior_of_bend_ne h10.ne' hε h.convex_union hB1 hA2 (interior_subset e1.1)
        (interior_subset e2.1) hq1 hx, by
      have := side_pos_of_bend_ne h10.ne' hε (a := R) (b := P) (swapL l2).le (swapL l1).le
        (swapL e1.2) (swapL e2.2) (swapL hq1L) hx
      rw [side_swap] at this
      linarith⟩
  have hf2 : ∀ x, f2 x ≠ x → x ∈ interior U ∧ side P R x < 0 ∧ side a₁ a₂ x < 0 := fun x hx =>
    ⟨mem_interior_of_bend_ne h20.ne' hε h.convex_union hB1 hz0 (interior_subset e3.1)
        (interior_subset e4.1) hq2 hx, by
      have := side_pos_of_bend_ne h20.ne' hε (a := R) (b := P) (swapL l2).le (swapL hzL).le
        (swapL e3.2) (swapL e4.2) (swapL hq2L) hx
      rw [side_swap] at this
      linarith, by
      have h' : ∀ {w}, side a₁ a₂ w < 0 → 0 < side a₂ a₁ w := fun {w} hw => by
        rw [side_swap]; linarith
      have := side_pos_of_bend_ne h20.ne' hε (a := a₂) (b := a₁) (h' s1).le
        (by rw [side_swap, hzA, neg_zero]) (h' e5) (h' e6) (h' hq2A) hx
      rw [side_swap] at this
      linarith⟩
  have hball : U ⊆ closedBall 0 1 := h.subset
  have hnz : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 (hball hz0)
  have hnz' : ‖z'‖ ≤ 1 := mem_closedBall_zero_iff.1 (hball (interior_subset hzi'))
  have hne1 : a₂ ≠ b₁ := fun e => by rw [← e, side_left] at s4; linarith
  obtain ⟨i1, i1'⟩ := image_bend_inter h10 hε (fun x hx => interior_subset (hf1 x hx).1)
    (fun α β ha hb hab hm => behind_notMem h.norm_right.1 h.norm_left.2.le hne1 hnz
      (fun e => by rw [e, side_left] at h10; linarith) ha hb hab (hball hm))
    (fun α β ha hb hab hm => behind_notMem h.norm_left.2 h.norm_right.1.le hne1.symm hnz
      (fun e => by rw [e, side_right] at h10; linarith) ha hb hab (hball hm))
  set V := U ∩ {x | side a₁ a₂ x ≤ 0}
  obtain ⟨i2, i2'⟩ := image_bend_inter h20 hε (U := V)
    (fun x hx => ⟨interior_subset (hf2 x hx).1, (hf2 x hx).2.2.le⟩)
    (fun α β ha hb hab hm => behind_notMem h.norm_right.1 hnz
      (fun e => by rw [e, side_same_ends] at h20; linarith) hnz'
      (fun e => by rw [e, side_left] at h20; linarith) ha hb hab (hball hm.1))
    (fun α β ha hb hab hm => behind_line hzA s1 hz'A ha hb hab hm.2)
  refine ⟨f1.trans f2, fun x hx => ?_, h.image_two_bends i1 i1' i2 i2' fun x hx => (hf2 x hx).2.2⟩
  by_cases h1 : f1 x = x
  · exact ⟨(hf2 x (by simpa [h1] using hx)).1, (hf2 x (by simpa [h1] using hx)).2.1⟩
  · exact hf1 x h1

omit h in
/-- Two lines do not both fall short at a point before the first and after the middle line. -/
private theorem side_pos_of_middle {u v P R c x : E₂} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hLu : side P R u < 0) (hLv : side P R v < 0)
    (hLc : 0 < side P R c) (huc : 0 < side u v c) (hLx : 0 ≤ side P R x) : 0 < side u v x := by
  by_contra hle
  push Not at hle
  obtain ⟨y, hy, hy0⟩ := (convex_segment x c).isPreconnected.intermediate_value
    (left_mem_segment ℝ x c) (right_mem_segment ℝ x c) (continuous_side u v).continuousOn
    (show (0 : ℝ) ∈ Icc (side u v x) (side u v c) from ⟨hle, huc.le⟩)
  have h1 : 0 ≤ side P R y :=
    convexHull_min (by simp [insert_subset_iff, hLx, hLc.le]) (convex_nonneg P R)
      (segment_subset_convexHull (mem_insert x {c}) (mem_insert_of_mem x rfl) hy)
  have h2 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1
    ((convex_closedBall (0 : E₂) 1).segment_subset (mem_closedBall_zero_iff.2 hx)
      (mem_closedBall_zero_iff.2 hc) hy)
  have h3 : side P R y < 0 := by
    have := convexHull_min (show ({u, v} : Set E₂) ⊆ {w | 0 < side R P w} by
        simp only [insert_subset_iff, singleton_subset_iff, mem_ofPred_eq, side_swap P R]
        constructor <;> linarith) (convex_pos R P)
      (segment_subset_convexHull (mem_insert u {v}) (mem_insert_of_mem u rfl)
        (mem_segment_of_side_eq_zero hu hv huv h2 hy0))
    rw [mem_ofPred_eq, side_swap] at this
    linarith
  linarith

/-- What is not cut off beside the band is the outer regions with the band. -/
private theorem mem_outer_iff {x : E₂} :
    ((x ∈ A ∪ D ∪ B ∧ (x ∈ A ∪ D ∪ B → side a₁ a₂ x < 0 → side b₁ b₂ x < 0 →
        0 ≤ side (bandPoint b₁ b₂) (bandPoint a₂ a₁) x)) ∧
      (x ∈ A ∪ D ∪ B → side b₁ b₂ x < 0 → side a₁ a₂ x < 0 →
        0 ≤ side (bandPoint a₁ a₂) (bandPoint b₂ b₁) x)) ↔
    (x ∈ A ∨ x ∈ B) ∨ x ∈ D ∧ 0 ≤ side (bandPoint b₁ b₂) (bandPoint a₂ a₁) x ∧
      0 ≤ side (bandPoint a₁ a₂) (bandPoint b₂ b₁) x := by
  constructor
  · rintro ⟨⟨hxU, h1⟩, h2⟩
    by_cases hA : 0 ≤ side a₁ a₂ x
    · rcases hxU with (hA' | hD) | hB
      · exact .inl (.inl hA')
      · exact .inl (.inl (h.mem_left_of_side_eq_zero (.inl (.inr hD))
          (le_antisymm (h.beside_mid x hD).1 hA)).1)
      · exact absurd hA (not_le.2 (h.beside_right x hB).1)
    by_cases hB : 0 ≤ side b₁ b₂ x
    · rcases hxU with (hA' | hD) | hB'
      · exact .inl (.inl hA')
      · exact .inl (.inr (h.symm.mem_left_of_side_eq_zero (.inl (.inr hD))
          (le_antisymm (h.beside_mid x hD).2 hB)).1)
      · exact .inl (.inr hB')
    push Not at hA hB
    exact .inr ⟨(h.mem_mid_iff hxU).2 ⟨hA.le, hB.le⟩, h1 hxU hA hB, h2 hxU hB hA⟩
  · rintro ((hA | hB) | ⟨hD, hl, hl'⟩)
    · exact ⟨⟨.inl (.inl hA), fun _ e _ => absurd e (not_lt.2 (h.beside_left x hA).1)⟩,
        fun _ _ e => absurd e (not_lt.2 (h.beside_left x hA).1)⟩
    · exact ⟨⟨.inr hB, fun _ _ e => absurd e (not_lt.2 (h.beside_right x hB).2)⟩,
        fun _ e _ => absurd e (not_lt.2 (h.beside_right x hB).2)⟩
    · exact ⟨⟨.inl (.inr hD), fun _ _ _ => hl⟩, fun _ _ _ => hl'⟩

/-- **The homeomorphism.**  It is the identity on the circle and outside the three regions; it
carries the pieces beyond the lines between the ends onto those beyond the sides of the band, and
what is between the lines onto the outer regions with the band. -/
theorem exists_homeomorph : ∃ f : E₂ ≃ₜ E₂,
    (∀ x, f x ≠ x → x ∈ interior (A ∪ D ∪ B)) ∧
    f '' ((A ∪ D ∪ B) ∩ {x | side b₁ a₂ x ≤ 0}) =
      D ∩ {x | side (bandPoint b₁ b₂) (bandPoint a₂ a₁) x ≤ 0} ∧
    f '' ((A ∪ D ∪ B) ∩ {x | side a₁ b₂ x ≤ 0}) =
      D ∩ {x | side (bandPoint a₁ a₂) (bandPoint b₂ b₁) x ≤ 0} ∧
    f '' ((A ∪ D ∪ B) ∩ {x | 0 ≤ side b₁ a₂ x ∧ 0 ≤ side a₁ b₂ x}) =
      A ∪ B ∪ D ∩ {x | 0 ≤ side (bandPoint b₁ b₂) (bandPoint a₂ a₁) x ∧
        0 ≤ side (bandPoint a₁ a₂) (bandPoint b₂ b₁) x} := by
  obtain ⟨f, hf, hf1, hf2⟩ := h.exists_homeomorph_half
  obtain ⟨k, hk, hk1, hk2⟩ := h.symm.exists_homeomorph_half
  obtain ⟨l1, l2, l3, l4⟩ := h.side_middle
  obtain ⟨s1, s2, s3, s4⟩ := h.signs
  rw [show B ∪ D ∪ A = A ∪ D ∪ B by ext; simp; tauto] at hk hk1 hk2
  set U := A ∪ D ∪ B
  set P := (1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂
  set R := (1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂
  have hfU : f '' U = U := image_bend_eq_self fun x hx => interior_subset (hf x hx).1
  have hkU : k '' U = U := image_bend_eq_self fun x hx => interior_subset (hk x hx).1
  have hn : ∀ {x}, x ∈ U → ‖x‖ ≤ 1 := fun hx => mem_closedBall_zero_iff.1 (h.subset hx)
  have hne1 : b₁ ≠ a₂ := fun e => by rw [e, side_right] at s1; exact lt_irrefl _ s1
  have hne2 : a₁ ≠ b₂ := fun e => by rw [← e, side_left] at s2; exact lt_irrefl _ s2
  have hfk : ∀ {S : Set E₂}, (∀ x ∈ S, side P R x < 0) → k '' S = S := fun {S} hS => by
    have : EqOn (k : E₂ → E₂) id S := fun x hx => by
      by_contra hne
      have := (hk x hne).2
      rw [side_swap] at this
      linarith [hS x hx]
    rw [this.image_eq, image_id]
  have hkf : ∀ {S : Set E₂}, (∀ x ∈ S, 0 < side P R x) → f '' S = S := fun {S} hS => by
    have : EqOn (f : E₂ → E₂) id S := fun x hx => by
      by_contra hne
      linarith [(hf x hne).2, hS x hx]
    rw [this.image_eq, image_id]
  have hS1 : ∀ x ∈ U, side b₁ a₂ x ≤ 0 → side P R x < 0 := by
    intro x hx hle
    by_contra hge
    push Not at hge
    refine absurd hle (not_le.2 (side_pos_of_middle h.norm_right.1 h.norm_left.2 hne1
      h.norm_left.1.le (hn hx) l2 l1 l3 ?_ hge))
    rw [side_rotate b₁ a₂ a₁, side_rotate a₂ a₁ b₁, side_swap a₂ a₁] at *
    simp only [side] at *
    linarith
  have hS2 : ∀ x ∈ U, side a₁ b₂ x ≤ 0 → 0 < side P R x := by
    intro x hx hle
    by_contra hge
    push Not at hge
    have sw : ∀ w, side R P w = -side P R w := fun w => side_swap P R w
    refine absurd hle (not_le.2 (side_pos_of_middle (P := R) (R := P) h.norm_left.1
      h.norm_right.2 hne2 h.norm_left.2.le (hn hx) (by linarith [sw a₁]) (by linarith [sw b₂])
      (by linarith [sw a₂]) ?_ (by linarith [sw x])))
    simp only [side] at *
    linarith
  -- the pieces after the second bend lie beyond the middle line
  have hT2 : ∀ x ∈ k '' (U ∩ {x | side a₁ b₂ x ≤ 0}), 0 < side P R x := by
    rintro _ ⟨x, ⟨hxU, hx⟩, rfl⟩
    by_cases e : k x = x
    · rw [e]; exact hS2 x hxU hx
    · have := (hk (k x) fun e' => e (k.injective e')).2
      rw [side_swap] at this
      linarith
  refine ⟨k.trans f, fun x hx => ?_, ?_, ?_, ?_⟩
  · by_cases e : k x = x
    · exact (hf x (by simpa [e] using hx)).1
    · exact (hk x e).1
  · rw [show ⇑(k.trans f) = ⇑f ∘ ⇑k from rfl, image_comp, hfk fun x hx => hS1 x hx.1 hx.2, hf1]
  · rw [show ⇑(k.trans f) = ⇑f ∘ ⇑k from rfl, image_comp, hkf hT2, hk1]
  · have e2 : f '' (k '' (U ∩ {x | side a₁ b₂ x < 0})) = k '' (U ∩ {x | side a₁ b₂ x < 0}) :=
      hkf fun x hx => by
        obtain ⟨y, ⟨hyU, hy⟩, rfl⟩ := hx
        exact hT2 _ ⟨y, ⟨hyU, show side a₁ b₂ y ≤ 0 from (show side a₁ b₂ y < 0 from hy).le⟩, rfl⟩
    have e1 : k '' (U ∩ {x | side b₁ a₂ x < 0}) = U ∩ {x | side b₁ a₂ x < 0} :=
      hfk fun x hx => hS1 x hx.1 (show side b₁ a₂ x < 0 from hx.2).le
    rw [show U ∩ {x | 0 ≤ side b₁ a₂ x ∧ 0 ≤ side a₁ b₂ x} =
        (U \ (U ∩ {x | side b₁ a₂ x < 0})) \ (U ∩ {x | side a₁ b₂ x < 0}) by
      ext x; simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, not_and, not_lt]
      exact ⟨fun ⟨hx, h1, h2⟩ => ⟨⟨hx, fun _ => h1⟩, fun _ => h2⟩,
        fun ⟨⟨hx, h1⟩, h2⟩ => ⟨hx, h1 hx, h2 hx⟩⟩,
      show ⇑(k.trans f) = ⇑f ∘ ⇑k from rfl, image_comp, image_sdiff k.injective,
      image_sdiff k.injective, image_sdiff f.injective, image_sdiff f.injective, hkU, hfU, e1, hf2,
      e2, hk2]
    ext x
    simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_union, not_and, not_lt]
    exact h.mem_outer_iff

end IsBandQuad

end NormalSurfaces
