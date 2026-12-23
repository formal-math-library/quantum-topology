/-
A zigzag of a drawn web is straight.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Skein.Spider.Drawing.Columns
import Canon.Lemmas.Skein.Spider.Drawing.Slabs

/-!
# Zigzags of drawn webs

Two layers in which a strand turns down and up again are carried onto vertical strands by a
homeomorphism of the plane that moves only points of the two layers.

## Main results

* `Skein.WebDrawing.exists_homeomorph_zigzag_left`: a strand that turns first at a cap on its right.
* `Skein.WebDrawing.exists_homeomorph_zigzag_right`: a strand that turns first at a cap on its left.
-/

open Set Complex Jordan

namespace Skein.WebDrawing

/-- A path that goes up, down and up again. -/
theorem isArc_three {f₁ f₂ f₃ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hf₃ : Continuous f₃) {p u v q : ℝ} (hp : p < v) (huv : u < v) (hq : u < q)
    (h₁ : f₁ v = f₂ v) (h₂ : f₂ u = f₃ u) (h₁₂ : ∀ y, p ≤ y → u ≤ y → y < v → f₁ y ≠ f₂ y)
    (h₂₃ : ∀ y, u < y → y ≤ v → y ≤ q → f₂ y ≠ f₃ y)
    (h₁₃ : ∀ y, p ≤ y → u ≤ y → y ≤ v → y ≤ q → f₁ y ≠ f₃ y) :
    IsArc (graph f₁ p v ∪ (graph f₂ u v ∪ graph f₃ u q)) ⟨f₁ p, p⟩ ⟨f₃ q, q⟩ := by
  refine (isArc_graph hf₁.continuousOn hp).union (y := ⟨f₁ v, v⟩) (.union (y := ⟨f₂ u, u⟩)
    (h₁ ▸ (isArc_graph hf₂.continuousOn huv).symm) (h₂ ▸ isArc_graph hf₃.continuousOn hq) ?_) ?_
  · ext z
    constructor
    · rintro ⟨⟨h₃, h₄⟩, h₅, h₆⟩
      rcases h₃.1.eq_or_lt with h₇ | h₇
      · exact Complex.ext (by rw [h₄, ← h₇]) h₇.symm
      · exact absurd (h₄.symm.trans h₆) (h₂₃ _ h₇ h₃.2 h₅.2)
    · rintro rfl
      exact ⟨⟨⟨le_rfl, huv.le⟩, rfl⟩, ⟨le_rfl, hq.le⟩, h₂⟩
  · ext z
    constructor
    · rintro ⟨⟨h₃, h₄⟩, ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩⟩
      · rcases h₃.2.eq_or_lt with h₇ | h₇
        · exact Complex.ext (by rw [h₄, h₇]) h₇
        · exact absurd (h₄.symm.trans h₆) (h₁₂ _ h₃.1 h₅.1 h₇)
      · exact absurd (h₄.symm.trans h₆) (h₁₃ _ h₃.1 h₅.1 h₃.2 h₅.2)
    · rintro rfl
      exact ⟨⟨⟨hp.le, le_rfl⟩, rfl⟩, .inl ⟨⟨huv.le, le_rfl⟩, h₁⟩⟩

/-- The number of strands taken up by a zigzag. -/
noncomputable def zigzagGain (y : ℝ) : ℝ := 1 + 2 * (ramp (-4) y - ramp (-2) y)

/-- A path between the strands beside a zigzag that goes up, down and up again is carried onto a
vertical strand. -/
theorem exists_homeomorph_three {l : ℕ} {f₁ f₂ f₃ : ℝ → ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (hf₃ : Continuous f₃) (h₁ : f₁ (-1) = f₂ (-1)) (h₂ : f₂ (-3) = f₃ (-3))
    (e₁ : f₁ (-4) = l) (e₃ : f₃ 0 = l)
    (hne : ∀ y ∈ Icc (-3 : ℝ) (-1), (y < -1 → f₁ y ≠ f₂ y) ∧ (-3 < y → f₂ y ≠ f₃ y) ∧ f₁ y ≠ f₃ y)
    (hm₁ : ∀ y ∈ Icc (-4 : ℝ) (-1), f₁ y ∈ Ioo (l - 1 : ℝ) (l + zigzagGain y))
    (hm₂ : ∀ y ∈ Icc (-3 : ℝ) (-1), f₂ y ∈ Ioo (l - 1 : ℝ) (l + zigzagGain y))
    (hm₃ : ∀ y ∈ Icc (-3 : ℝ) 0, f₃ y ∈ Ioo (l - 1 : ℝ) (l + zigzagGain y)) (r : ℕ) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z.im ∉ Ioo (-4 : ℝ) 0 → g z = z) ∧
      g '' (sideStrands 4 l r zigzagGain ∪
          (graph f₁ (-4) (-1) ∪ (graph f₂ (-3) (-1) ∪ graph f₃ (-3) 0))) =
        vertical 4 (l + 1 + r) := by
  have hA := isArc_three hf₁ hf₂ hf₃ (p := -4) (u := -3) (v := -1) (q := 0) (by norm_num)
    (by norm_num) (by norm_num) h₁ h₂ (fun y _ hy hy' => (hne y ⟨hy, hy'.le⟩).1 hy')
    (fun y hy hy' _ => (hne y ⟨hy.le, hy'⟩).2.1 hy) fun y _ hy hy' _ => (hne y ⟨hy, hy'⟩).2.2
  rw [e₁, e₃] at hA
  have hg : Continuous zigzagGain := by
    have h₁ := continuous_ramp (-4)
    have h₂ := continuous_ramp (-2)
    unfold zigzagGain
    fun_prop
  have H : IsSideArc 4 l zigzagGain ⟨l, -4⟩ ⟨l, 0⟩
      (graph f₁ (-4) (-1) ∪ (graph f₂ (-3) (-1) ∪ graph f₃ (-3) 0)) := by
    refine ⟨hg, fun y _ => ?_, hA, ⟨.inr rfl, .inl rfl⟩, ?_⟩
    · have : ramp (-2) y ≤ ramp (-4) y := max_le_max le_rfl (min_le_min le_rfl (by linarith))
      unfold zigzagGain
      linarith
    · rintro z (⟨⟨h₃, h₄⟩, e⟩ | ⟨⟨h₃, h₄⟩, e⟩ | ⟨⟨h₃, h₄⟩, e⟩) <;> rw [e]
      · refine ⟨hm₁ _ ⟨h₃, h₄⟩, h₃.eq_or_lt.imp (fun h => Complex.ext ?_ h.symm) fun h => .inr ?_⟩
        · rw [e, ← h, e₁]
        · exact ⟨h, by linarith⟩
      · exact ⟨hm₂ _ ⟨h₃, h₄⟩, .inr (.inr ⟨by linarith, by linarith⟩)⟩
      · refine ⟨hm₃ _ ⟨h₃, h₄⟩, .inr (h₄.eq_or_lt.imp (fun h => Complex.ext ?_ h) fun h => ?_)⟩
        · rw [e, h, e₃]
        · exact ⟨by linarith, h⟩
  obtain ⟨φ, k₁, k₂⟩ := H.exists_homeomorph (isSideArc_vertical four_pos l)
    (by rw [zigzagGain, ramp_of_ge (by norm_num), ramp_of_ge (by norm_num)]; norm_num)
    (by rw [zigzagGain, ramp_of_le le_rfl, ramp_of_le (by norm_num)]; norm_num) r
  exact ⟨φ, k₁, by rw [k₂, vertical_eq]⟩

/-- The points of a path between the strands beside a zigzag. -/
theorem mem_zigzag_iff {l r : ℕ} {f₁ f₂ f₃ : ℝ → ℝ} {z : ℂ} : z ∈ sideStrands 4 l r zigzagGain ∪
      (graph f₁ (-4) (-1) ∪ (graph f₂ (-3) (-1) ∪ graph f₃ (-3) 0)) ↔
    z.im ∈ Icc (-4) 0 ∧ ((∃ k < l, z.re = k) ∨ (∃ k < r, z.re = l + k + zigzagGain z.im) ∨
      (z.im ≤ -1 ∧ z.re = f₁ z.im) ∨
        -3 ≤ z.im ∧ (z.im ≤ -1 ∧ z.re = f₂ z.im ∨ z.re = f₃ z.im)) := by
  constructor
  · rintro (⟨h, h' | h'⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩ | ⟨⟨h, h'⟩, e⟩)
    · exact ⟨h, .inl h'⟩
    · exact ⟨h, .inr (.inl h')⟩
    · exact ⟨⟨h, by linarith⟩, .inr (.inr (.inl ⟨h', e⟩))⟩
    · exact ⟨⟨by linarith, by linarith⟩, .inr (.inr (.inr ⟨h, .inl ⟨h', e⟩⟩))⟩
    · exact ⟨⟨by linarith, h'⟩, .inr (.inr (.inr ⟨h, .inr e⟩))⟩
  · rintro ⟨h, h' | h' | ⟨h', e⟩ | ⟨h', ⟨h'', e⟩ | e⟩⟩
    · exact .inl ⟨h, .inl h'⟩
    · exact .inl ⟨h, .inr h'⟩
    · exact .inr (.inl ⟨⟨h.1, h'⟩, e⟩)
    · exact .inr (.inr (.inl ⟨⟨h', h''⟩, e⟩))
    · exact .inr (.inr (.inr ⟨⟨h', h.2⟩, e⟩))

/-- A strand that turns first at a cap on its right is carried onto a straight one. -/
theorem exists_homeomorph_zigzag_left (l r : ℕ) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z.im ∉ Ioo (-4 : ℝ) 0 → g z = z) ∧
      g '' ((fun z => z - 2 * I) '' slab l 0 2 (1 + r) ∪ slab (l + 1) 2 0 r) =
        vertical 4 (l + 1 + r) := by
  let f₁ (y : ℝ) : ℝ := l + 2 * ramp (-4) y - (1 - gap (-2) y) / 2
  let f₂ (y : ℝ) : ℝ := l + 1 + (gap (-4) y - gap (-2) y) / 2
  let f₃ (y : ℝ) : ℝ := l + (1 - gap (-4) y) / 2
  have e : (fun z => z - 2 * I) '' slab l 0 2 (1 + r) ∪ slab (l + 1) 2 0 r =
      sideStrands 4 l r zigzagGain ∪
        (graph f₁ (-4) (-1) ∪ (graph f₂ (-3) (-1) ∪ graph f₃ (-3) 0)) := by
    ext z
    rw [mem_two_slabs_iff, mem_zigzag_iff, pieceAt_cup, pieceAt_cap]
    refine layers_iff (by norm_num) (by norm_num) (fun _ h => ?_) fun h _ => ?_
    · have h₀ : z.im ≤ -1 := by linarith
      have h₁ : (-4 : ℝ) + 1 = -3 := by norm_num
      have e₁ : f₁ z.im = l + gain 0 2 (-4) z.im := by
        simp [f₁, gain, gap_of_le h]
      have e₂ : f₂ z.im = l + (1 + gap (-4) z.im) / 2 := by
        simp only [f₂, gap_of_le h]
        ring
      have e₃ (k : ℕ) : l + k + zigzagGain z.im = l + gain 0 2 (-4) z.im + (1 + k) := by
        simp [zigzagGain, gain, ramp_of_le h]
        ring
      generalize hB : (∃ i < r, z.re = l + gain 0 2 (-4) z.im + (1 + (i : ℕ))) = B
      simp only [e₁, e₂, e₃, f₃, hB, exists_lt_add_iff, Nat.lt_one_iff, exists_eq_left,
        Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, h₀, h₁, true_and]
      generalize (∃ i < l, z.re = (i : ℕ)) = A
      tauto
    · have h₀ : -3 ≤ z.im := by linarith
      have h₁ : (-2 : ℝ) + 1 = -1 := by norm_num
      have h₂ : (-4 : ℝ) + 2 ≤ z.im := by linarith
      have e₁ : f₁ z.im = l + 1 + (1 + gap (-2) z.im) / 2 := by
        simp only [f₁, ramp_of_ge h₂]
        ring
      have e₂ : f₂ z.im = l + 1 + (1 - gap (-2) z.im) / 2 := by
        simp only [f₂, gap_of_ge h₂]
      have e₃ : f₃ z.im = l := by
        simp [f₃, gap_of_ge h₂]
      have e₄ (k : ℕ) : l + k + zigzagGain z.im = l + 1 + gain 2 0 (-2) z.im + k := by
        simp [zigzagGain, gain, ramp_of_ge h₂]
        ring
      generalize hB : (∃ i < r, z.re = l + 1 + gain 2 0 (-2) z.im + (i : ℕ)) = B
      simp only [e₁, e₂, e₃, e₄, hB, exists_lt_add_iff, Nat.lt_one_iff, exists_eq_left,
        Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, h₀, h₁, true_and]
      generalize (∃ i < l, z.re = (i : ℕ)) = A
      tauto
  have hc₁ := continuous_ramp (-4)
  have hc₂ := continuous_gap (-4)
  have hc₃ := continuous_gap (-2)
  rw [e]
  have g₁ : gap (-2) (-1) = 0 := by norm_num [gap]
  have g₂ : gap (-4) (-3) = 0 := by norm_num [gap]
  refine exists_homeomorph_three (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ ?_ ?_
    (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) r
  · simp only [f₁, f₂, g₁, ramp_of_ge (by norm_num : (-4 : ℝ) + 2 ≤ -1),
      gap_of_ge (by norm_num : (-4 : ℝ) + 2 ≤ -1)]
    ring
  · simp only [f₂, f₃, g₂, gap_of_le (by norm_num : (-3 : ℝ) ≤ -2)]
    ring
  · simp only [f₁, ramp_of_le le_rfl, gap_of_le (by norm_num : (-4 : ℝ) ≤ -2)]
    ring
  · simp [f₃, gap_of_ge (by norm_num : (-4 : ℝ) + 2 ≤ 0)]
  · have h₁ := ramp_eq_of_ge (by linarith [hy.1] : -4 + 1 ≤ y)
    have h₂ := gap_mem (-4) y
    have h₃ := gap_mem (-2) y
    simp only [f₁, f₂, f₃, h₁]
    rcases le_total y (-2) with h | h
    · rw [gap_of_le h]
      refine ⟨fun _ => ne_of_gt ?_, fun h => ne_of_gt ?_, ne_of_gt ?_⟩
      · linarith [h₂.1]
      · linarith [gap_pos (by linarith : y ≠ -4 + 1)]
      · linarith [h₂.1]
    · rw [gap_of_ge (by linarith : -4 + 2 ≤ y)]
      refine ⟨fun h => ne_of_gt ?_, fun _ => ne_of_gt ?_, ne_of_gt ?_⟩
      · linarith [gap_pos (by linarith : y ≠ -2 + 1)]
      · linarith [h₃.2]
      · linarith [h₃.1]
  · have h₁ := ramp_eq_of_le (by linarith [hy.2] : y ≤ -2 + 1)
    have h₂ := ramp_mem (-4) y
    have h₃ := gap_mem (-2) y
    simp only [f₁, zigzagGain, h₁]
    constructor <;> linarith [h₂.1, h₃.1]
  · have h₁ := ramp_eq_of_le (by linarith [hy.2] : y ≤ -2 + 1)
    have h₂ := ramp_eq_of_ge (by linarith [hy.1] : -4 + 1 ≤ y)
    have h₃ := gap_mem (-4) y
    have h₄ := gap_mem (-2) y
    simp only [f₂, zigzagGain, h₁, h₂]
    rcases le_total y (-2) with h | h
    · rw [gap_of_le h]
      constructor <;> linarith [h₃.1]
    · rw [gap_of_ge (by linarith : -4 + 2 ≤ y)]
      constructor <;> linarith [h₄.1, h₄.2]
  · have h₁ := ramp_mem (-2) y
    have h₂ := ramp_eq_of_ge (by linarith [hy.1] : -4 + 1 ≤ y)
    have h₃ := gap_mem (-4) y
    simp only [f₃, zigzagGain, h₂]
    rcases le_total y (-2) with h | h
    · rw [ramp_of_le h]
      constructor <;> linarith [h₃.1, h₃.2]
    · rw [gap_of_ge (by linarith : -4 + 2 ≤ y)]
      constructor <;> linarith [h₁.2]

/-- A strand that turns first at a cap on its left is carried onto a straight one. -/
theorem exists_homeomorph_zigzag_right (l r : ℕ) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z.im ∉ Ioo (-4 : ℝ) 0 → g z = z) ∧
      g '' ((fun z => z - 2 * I) '' slab (l + 1) 0 2 r ∪ slab l 2 0 (1 + r)) =
        vertical 4 (l + 1 + r) := by
  obtain ⟨g, h₁, h₂⟩ := exists_homeomorph_zigzag_left l r
  -- the two layers are turned upside down
  let ρ : ℂ ≃ₜ ℂ := conjLIE.toHomeomorph.trans (Homeomorph.subRight (4 * I))
  have hρ (z : ℂ) : (ρ z).re = z.re ∧ (ρ z).im = -4 - z.im := by
    simp [ρ]
    ring
  have hρρ (z : ℂ) : ρ (ρ z) = z := by
    apply Complex.ext <;> simp [hρ]
  have himage := image_eq_preimage_of_inverse hρρ hρρ
  refine ⟨(ρ.trans g).trans ρ, fun z hz => ?_, ?_⟩
  · change ρ (g (ρ z)) = z
    rw [h₁ _ fun h => hz ?_, hρρ]
    rw [(hρ z).2] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · have e : ρ '' ((fun z => z - 2 * I) '' slab (l + 1) 0 2 r ∪ slab l 2 0 (1 + r)) =
        (fun z => z - 2 * I) '' slab l 0 2 (1 + r) ∪ slab (l + 1) 2 0 r := by
      ext z
      rw [himage, mem_preimage, mem_union, mem_union, or_comm, mem_shift_iff, mem_shift_iff]
      refine or_congr (mem_slab_comm ?_ ?_) (mem_slab_comm ?_ ?_) <;> simp [hρ] <;> ring
    rw [show ⇑((ρ.trans g).trans ρ) = ρ ∘ g ∘ ρ from rfl, image_comp, image_comp, e, h₂, himage]
    ext z
    simp only [vertical, mem_preimage, mem_ofPred_eq, hρ]
    refine and_congr_left' ?_
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

end Skein.WebDrawing
