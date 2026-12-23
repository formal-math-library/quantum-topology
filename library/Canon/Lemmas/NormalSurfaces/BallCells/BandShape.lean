/-
A band between two chords in the disc.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.ChordBend

/-!
# The band and its sides

A convex region of the disc lies between two others which it meets in two chords.  A band is the
quadrilateral cut from it by two lines between inner points of the chords.

* `NormalSurfaces.bandPoint`, `NormalSurfaces.bandStrip`: the corners and the band.
* `NormalSurfaces.IsBandQuad`: the three regions and the chords.
* `NormalSurfaces.IsBandQuad.isBallPair_bandStrip`: the band is a disc with four sides.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric BallCut

namespace NormalSurfaces

open ChordHull

/-- The point one third of the way from the first end of a chord to the second. -/
noncomputable def bandPoint (a b : E₂) : E₂ := (2 / 3 : ℝ) • a + (1 / 3 : ℝ) • b

/-- The band between the chords from `a₁` to `a₂` and from `b₁` to `b₂`. -/
noncomputable def bandStrip (a₁ a₂ b₁ b₂ : E₂) : Set E₂ :=
  convexHull ℝ {bandPoint a₂ a₁, bandPoint a₁ a₂, bandPoint b₂ b₁, bandPoint b₁ b₂}

/-- The regions `A`, `D`, `B` of the disc, the middle one meeting the others in the chords from
`a₁` to `a₂` and from `b₁` to `b₂`. -/
structure IsBandQuad (A D B : Set E₂) (a₁ a₂ b₁ b₂ : E₂) : Prop where
  /-- The ends are on the circle. -/
  norm_left : ‖a₁‖ = 1 ∧ ‖a₂‖ = 1
  /-- The ends are on the circle. -/
  norm_right : ‖b₁‖ = 1 ∧ ‖b₂‖ = 1
  /-- The first chord is no point. -/
  ne_left : a₁ ≠ a₂
  /-- The second chord is no point. -/
  ne_right : b₁ ≠ b₂
  /-- The regions are in the disc. -/
  subset : A ∪ D ∪ B ⊆ closedBall 0 1
  /-- The regions make a convex set. -/
  convex_union : Convex ℝ (A ∪ D ∪ B)
  /-- The first region is convex. -/
  convex_left : Convex ℝ A
  /-- The middle region is convex. -/
  convex_mid : Convex ℝ D
  /-- The last region is convex. -/
  convex_right : Convex ℝ B
  /-- The first region is beside its chord, and before the second chord. -/
  beside_left : ∀ x ∈ A, 0 ≤ side a₁ a₂ x ∧ side b₁ b₂ x < 0
  /-- The middle region is between the chords. -/
  beside_mid : ∀ x ∈ D, side a₁ a₂ x ≤ 0 ∧ side b₁ b₂ x ≤ 0
  /-- The last region is beside its chord, and before the first chord. -/
  beside_right : ∀ x ∈ B, side a₁ a₂ x < 0 ∧ 0 ≤ side b₁ b₂ x
  /-- The first chord joins its regions. -/
  mem_left : a₁ ∈ A ∩ D ∧ a₂ ∈ A ∩ D
  /-- The second chord joins its regions. -/
  mem_right : b₁ ∈ D ∩ B ∧ b₂ ∈ D ∩ B
  /-- The first region is no segment. -/
  exists_left : ∃ x ∈ A, 0 < side a₁ a₂ x
  /-- The last region is no segment. -/
  exists_right : ∃ x ∈ B, 0 < side b₁ b₂ x
  /-- The middle region reaches beyond the line between the inner ends. -/
  exists_first : ∃ x ∈ D, side b₁ a₂ x < 0
  /-- The middle region reaches beyond the line between the outer ends. -/
  exists_second : ∃ x ∈ D, side a₁ b₂ x < 0

/-- Rotating the three arguments keeps the side. -/
theorem side_rotate (a b x : E₂) : side a b x = side b x a := by simp [side]; ring

/-- A chord without length has no sides. -/
theorem side_same_ends (a x : E₂) : side a a x = 0 := by simp [side]

/-- The side is affine in its first argument. -/
theorem side_combo_left {s t : ℝ} (h : s + t = 1) (p q b x : E₂) :
    side (s • p + t • q) b x = s * side p b x + t * side q b x := by
  obtain rfl : t = 1 - s := by linarith
  simp [side]; ring

/-- The side is affine in its second argument. -/
theorem side_combo_mid {s t : ℝ} (h : s + t = 1) (p q a x : E₂) :
    side a (s • p + t • q) x = s * side a p x + t * side a q x := by
  obtain rfl : t = 1 - s := by linarith
  simp [side]; ring

/-- A point on the inner side of the three sides of a triangle lies in it. -/
theorem mem_convexHull_triangle {a b c x : E₂} (h : 0 < side a b c) (ka : 0 ≤ side b c x)
    (kb : 0 ≤ side c a x) (kc : 0 ≤ side a b x) : x ∈ convexHull ℝ ({a, b, c} : Set E₂) := by
  have hsum : side b c x + side c a x + side a b x = side a b c := by simp [side]; ring
  have e : x = (side b c x / side a b c) • a + (side c a x / side a b c) • b +
      (side a b x / side a b c) • c := by
    refine PiLp.ext fun i => ?_
    have h' : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0 := h.ne'
    fin_cases i <;> simp [side] <;> field_simp <;> ring
  rw [e]
  have := (convex_convexHull ℝ ({a, b, c} : Set E₂)).sum_mem
    (t := (Finset.univ : Finset (Fin 3)))
    (w := ![side b c x / side a b c, side c a x / side a b c, side a b x / side a b c])
    (z := ![a, b, c]) (fun i _ => by fin_cases i <;> exact div_nonneg (by assumption) h.le)
    (by simp [Fin.sum_univ_three, ← add_div, hsum, div_self h.ne'])
    (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
  simpa [Fin.sum_univ_three] using this

/-- A point on the inner side of the four sides of a quadrilateral which turns left lies in it. -/
theorem mem_convexHull_quad {a b c d x : E₂} (h : 0 < side a b c) (h' : 0 < side c d a)
    (k1 : 0 ≤ side a b x) (k2 : 0 ≤ side b c x) (k3 : 0 ≤ side c d x) (k4 : 0 ≤ side d a x) :
    x ∈ convexHull ℝ ({a, b, c, d} : Set E₂) := by
  rcases le_total 0 (side c a x) with hd | hd
  · exact convexHull_mono (by simp [insert_subset_iff]) (mem_convexHull_triangle h k2 hd k1)
  · exact convexHull_mono (by simp [insert_subset_iff])
      (mem_convexHull_triangle h' k4 (by rw [side_swap c a]; linarith) k3)

/-- A segment is an arc with its ends as sphere. -/
theorem isBallPair_segment {a b : E₂} (hab : a ≠ b) {T : Set E₂}
    (hT : ∀ x ∈ segment ℝ a b, x ∈ T ↔ x = a ∨ x = b) : IsBallPair ℝ (segment ℝ a b) T := by
  let φ : closedBall (0 : ℝ) 1 → segment ℝ a b := fun t =>
    ⟨AffineMap.lineMap a b (((t : ℝ) + 1) / 2), by
      have := abs_le.1 (show |(t : ℝ)| ≤ 1 by simpa using mem_closedBall_zero_iff.1 t.2)
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ ⟨by linarith, by linarith⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun s t e => ?_, fun ⟨x, hx⟩ => ?_⟩
    · have := AffineMap.lineMap_injective ℝ hab (congrArg Subtype.val e)
      exact Subtype.ext (by linarith)
    · rw [segment_eq_image_lineMap] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      refine ⟨⟨2 * r - 1, mem_closedBall_zero_iff.2 (abs_le.2 ⟨by linarith [hr.1],
        by linarith [hr.2]⟩)⟩, Subtype.ext (show AffineMap.lineMap a b (((2 * r - 1) + 1) / 2) =
          AffineMap.lineMap a b r by ring_nf)⟩
  have hc : Continuous φ := (AffineMap.lineMap_continuous.comp
    ((continuous_subtype_val.add continuous_const).div_const 2)).subtype_mk _
  have : CompactSpace (closedBall (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let e := hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hbij)
  refine ⟨e.symm, fun x => ?_⟩
  obtain ⟨t, rfl⟩ := e.surjective x
  rw [Homeomorph.symm_apply_apply, Real.norm_eq_abs]
  have hval : (e t : E₂) = AffineMap.lineMap a b (((t : ℝ) + 1) / 2) := rfl
  have ha : (e t : E₂) = a ↔ (t : ℝ) = -1 := by
    rw [hval]
    refine ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩
    have := AffineMap.lineMap_injective ℝ hab (h.trans (AffineMap.lineMap_apply_zero a b).symm)
    linarith
  have hb : (e t : E₂) = b ↔ (t : ℝ) = 1 := by
    rw [hval]
    refine ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩
    have := AffineMap.lineMap_injective ℝ hab (h.trans (AffineMap.lineMap_apply_one a b).symm)
    linarith
  rw [hT _ (e t).2, ha, hb, abs_eq zero_le_one]
  tauto

/-- The middle of a chord is inside a convex set which reaches to both sides of it. -/
theorem mem_interior_of_sides {U : Set E₂} (hU : Convex ℝ U) {u v p m : E₂} (hu : u ∈ U)
    (hv : v ∈ U) (hp : p ∈ U) (hm : m ∈ U) (hp0 : 0 < side u v p) (hm0 : side u v m < 0) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : (1 - r) • u + r • v ∈ interior U := by
  set q := (1 - r) • u + r • v
  have hq : q ∈ U := hU hu hv (by linarith [hr.2]) hr.1.le (by ring)
  set W : Set E₂ := {x | 0 ≤ side u v x ∧ 0 < side v p x ∧ 0 < side p u x} ∪
    {x | side u v x ≤ 0 ∧ 0 < side u m x ∧ 0 < side m v x}
  refine mem_interior.2 ⟨{x | 0 < side v p x ∧ 0 < side p u x ∧ 0 < side u m x ∧ 0 < side m v x},
    fun x ⟨h1, h2, h3, h4⟩ => ?_, ?_, ?_⟩
  · have tri : ∀ {a b c : E₂}, a ∈ U → b ∈ U → c ∈ U → 0 < side a b c → 0 ≤ side b c x →
        0 ≤ side c a x → 0 ≤ side a b x → x ∈ U := fun ha hb hc h ka kb kc =>
      convexHull_min (by simp [insert_subset_iff, ha, hb, hc]) hU
        (mem_convexHull_triangle h ka kb kc)
    rcases le_total 0 (side u v x) with h | h
    · exact tri hu hv hp hp0 h1.le h2.le h
    · exact tri hv hu hm (by rw [side_swap]; linarith) h3.le h4.le (by rw [side_swap]; linarith)
  · exact (isOpen_lt continuous_const (continuous_side v p)).inter
      ((isOpen_lt continuous_const (continuous_side p u)).inter
        ((isOpen_lt continuous_const (continuous_side u m)).inter
          (isOpen_lt continuous_const (continuous_side m v))))
  · have e : ∀ a b, side a b q = (1 - r) * side a b u + r * side a b v := fun a b =>
      side_combo (by ring) a b u v
    have r1 : 0 < 1 - r := by linarith [hr.2]
    have i1 : side v p u = side u v p ∧ side p u v = side u v p ∧ side u m v = -side u v m ∧
        side m v u = -side u v m := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [side] <;> ring
    obtain ⟨i1, i2, i3, i4⟩ := i1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e] <;>
      simp only [side_left, side_right, i1, i2, i3, i4, mul_zero, add_zero, zero_add]
    · exact mul_pos r1 hp0
    · exact mul_pos hr.1 hp0
    · exact mul_pos hr.1 (by linarith)
    · exact mul_pos r1 (by linarith)

/-- A point of the circle has no point of the disc behind it. -/
theorem behind_notMem {u v z : E₂} (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) (hvu : v ≠ u) (hz : ‖z‖ ≤ 1)
    (hzu : z ≠ u) {α β : ℝ} (hα : α ≤ 0) (hβ : β ≤ 0) (hαβ : α + β < 0) :
    u + α • (v - u) + β • (z - u) ∉ closedBall (0 : E₂) 1 := by
  have hneg : ∀ {w : E₂}, ‖w‖ ≤ 1 → w ≠ u → inner ℝ u (w - u) < 0 := by
    intro w hw hne
    have h1 : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w u + ‖u‖ ^ 2 := norm_sub_sq_real w u
    have h2 : 0 < ‖w - u‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hne)
      positivity
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, real_inner_comm w u]
    rw [hu] at h1
    have := mul_le_mul hw hw (norm_nonneg w) zero_le_one
    nlinarith
  intro h
  rw [mem_closedBall_zero_iff] at h
  have h1 := real_inner_le_norm u (u + α • (v - u) + β • (z - u))
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hu] at h1
  have a1 := hneg hv hvu
  have a2 := hneg hz hzu
  rcases lt_or_eq_of_le hα with hlt | rfl
  · nlinarith [mul_pos_of_neg_of_neg hlt a1, mul_nonneg_of_nonpos_of_nonpos hβ a2.le]
  · nlinarith [mul_pos_of_neg_of_neg (by linarith : β < 0) a2]

namespace IsBandQuad

variable {A D B : Set E₂} {a₁ a₂ b₁ b₂ : E₂} (h : IsBandQuad A D B a₁ a₂ b₁ b₂)
include h

/-- The two ends change places. -/
theorem symm : IsBandQuad B D A b₁ b₂ a₁ a₂ where
  norm_left := h.norm_right
  norm_right := h.norm_left
  ne_left := h.ne_right
  ne_right := h.ne_left
  subset := fun x hx => h.subset (by simp only [mem_union] at hx ⊢; tauto)
  convex_union := by
    rw [show B ∪ D ∪ A = A ∪ D ∪ B by ext; simp; tauto]
    exact h.convex_union
  convex_left := h.convex_right
  convex_mid := h.convex_mid
  convex_right := h.convex_left
  beside_left x hx := (h.beside_right x hx).symm
  beside_mid x hx := (h.beside_mid x hx).symm
  beside_right x hx := (h.beside_left x hx).symm
  mem_left := ⟨⟨h.mem_right.1.2, h.mem_right.1.1⟩, h.mem_right.2.2, h.mem_right.2.1⟩
  mem_right := ⟨⟨h.mem_left.1.2, h.mem_left.1.1⟩, h.mem_left.2.2, h.mem_left.2.1⟩
  exists_left := h.exists_right
  exists_right := h.exists_left
  exists_first := h.exists_second
  exists_second := h.exists_first

/-- The points of the middle region on the first chord's line are on the first region. -/
theorem mem_left_of_side_eq_zero {x : E₂} (hx : x ∈ A ∪ D ∪ B) (h0 : side a₁ a₂ x = 0) :
    x ∈ A ∩ D := by
  have := mem_segment_of_side_eq_zero h.norm_left.1 h.norm_left.2 h.ne_left
    (mem_closedBall_zero_iff.1 (h.subset hx)) h0
  exact ⟨h.convex_left.segment_subset h.mem_left.1.1 h.mem_left.2.1 this,
    h.convex_mid.segment_subset h.mem_left.1.2 h.mem_left.2.2 this⟩

/-- The middle region is what lies between the chords. -/
theorem mem_mid_iff {x : E₂} (hx : x ∈ A ∪ D ∪ B) :
    x ∈ D ↔ side a₁ a₂ x ≤ 0 ∧ side b₁ b₂ x ≤ 0 := by
  refine ⟨h.beside_mid x, fun ⟨h1, h2⟩ => ?_⟩
  rcases hx with (hA | hD) | hB
  · exact (h.mem_left_of_side_eq_zero (.inl (.inl hA)) (le_antisymm h1 (h.beside_left x hA).1)).2
  · exact hD
  · exact (h.symm.mem_left_of_side_eq_zero (.inl (.inl hB))
      (le_antisymm h2 (h.beside_right x hB).2)).2

/-- The signs of the ends. -/
theorem signs : side a₁ a₂ b₁ < 0 ∧ side a₁ a₂ b₂ < 0 ∧ side b₁ b₂ a₁ < 0 ∧ side b₁ b₂ a₂ < 0 :=
  ⟨(h.beside_right _ h.mem_right.1.2).1, (h.beside_right _ h.mem_right.2.2).1,
    (h.beside_left _ h.mem_left.1.1).2, (h.beside_left _ h.mem_left.2.1).2⟩

/-- The four corners of the band are in the middle region, off the circle. -/
theorem bandPoint_mem : bandPoint a₁ a₂ ∈ A ∩ D ∩ ball 0 1 ∧
    bandPoint a₂ a₁ ∈ A ∩ D ∩ ball 0 1 := by
  have hAD : Convex ℝ (A ∩ D) := h.convex_left.inter h.convex_mid
  have hin : ∀ {p q : E₂}, ‖p‖ = 1 → ‖q‖ = 1 → p ≠ q → bandPoint p q ∈ ball (0 : E₂) 1 := by
    intro p q hp hq hne
    exact mem_ball_zero_iff.2
      (norm_combo_lt_of_ne hp.le hq.le hne (by norm_num) (by norm_num) (by norm_num))
  exact ⟨⟨hAD h.mem_left.1 h.mem_left.2 (by norm_num) (by norm_num) (by norm_num),
      hin h.norm_left.1 h.norm_left.2 h.ne_left⟩,
    hAD h.mem_left.2 h.mem_left.1 (by norm_num) (by norm_num) (by norm_num),
    hin h.norm_left.2 h.norm_left.1 h.ne_left.symm⟩

/-- The line between the middles of the chords separates the two new lines. -/
theorem side_middle : side ((1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂)
      ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂) a₂ < 0 ∧
    side ((1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂) ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂) b₁ < 0 ∧
    0 < side ((1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂)
      ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂) a₁ ∧
    0 < side ((1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂)
      ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂) b₂ := by
  obtain ⟨s1, s2, s3, s4⟩ := h.signs
  simp only [side_combo_mid (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num),
    side_combo_left (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num), side_left, side_right]
  simp only [side] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The corners of the band turn left. -/
theorem band_turns :
    0 < side (bandPoint a₂ a₁) (bandPoint a₁ a₂) (bandPoint b₂ b₁) ∧
    0 < side (bandPoint a₁ a₂) (bandPoint b₂ b₁) (bandPoint b₁ b₂) ∧
    0 < side (bandPoint b₂ b₁) (bandPoint b₁ b₂) (bandPoint a₂ a₁) ∧
    0 < side (bandPoint b₁ b₂) (bandPoint a₂ a₁) (bandPoint a₁ a₂) := by
  obtain ⟨s1, s2, s3, s4⟩ := h.signs
  simp only [bandPoint, side, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

omit h in
/-- A point of the band on the first side of it lies on that segment. -/
theorem mem_segment_of_band {p q r s x : E₂} (hqr : 0 < side q r p) (hsp : 0 < side s p q)
    (hpq : side p q x = 0) (hne : p ≠ q) (h1 : 0 ≤ side q r x) (h2 : 0 ≤ side s p x) :
    x ∈ segment ℝ p q := by
  obtain ⟨t, rfl⟩ := exists_lineMap_of_side_eq_zero hne hpq
  rw [side_lineMap, side_left] at h1
  rw [side_lineMap, side_right] at h2
  rw [segment_eq_image_lineMap]
  refine mem_image_of_mem _ ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    nlinarith [mul_neg_of_neg_of_pos hlt hsp]
  · by_contra hlt
    push Not at hlt
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hlt) hqr]

/-- The band is the part of the middle region between the two lines. -/
theorem bandStrip_eq : bandStrip a₁ a₂ b₁ b₂ =
    D ∩ {x | 0 ≤ side (bandPoint b₁ b₂) (bandPoint a₂ a₁) x ∧
      0 ≤ side (bandPoint a₁ a₂) (bandPoint b₂ b₁) x} := by
  obtain ⟨t1, t2, t3, t4⟩ := h.band_turns
  obtain ⟨⟨⟨-, d1⟩, -⟩, ⟨-, d2⟩, -⟩ := h.bandPoint_mem
  obtain ⟨⟨⟨-, d3⟩, -⟩, ⟨-, d4⟩, -⟩ := h.symm.bandPoint_mem
  set P1 := bandPoint a₂ a₁
  set P2 := bandPoint a₁ a₂
  set P3 := bandPoint b₂ b₁
  set P4 := bandPoint b₁ b₂
  refine Subset.antisymm (convexHull_min ?_ (h.convex_mid.inter
    ((convex_nonneg P4 P1).inter (convex_nonneg P2 P3)))) ?_
  · show ({P1, P2, P3, P4} : Set E₂) ⊆ _
    simp only [insert_subset_iff, singleton_subset_iff, mem_inter_iff, mem_ofPred_eq, side_left,
      side_right]
    have u1 : side P2 P3 P1 = side P1 P2 P3 := (side_rotate P1 P2 P3).symm
    have u3 : side P4 P1 P3 = side P3 P4 P1 := (side_rotate P3 P4 P1).symm
    exact ⟨⟨d2, le_rfl, by linarith⟩, ⟨d1, t4.le, le_rfl⟩, ⟨d4, by linarith, le_rfl⟩,
      ⟨d3, le_rfl, t2.le⟩⟩
  · rintro x ⟨hD, hl, hl'⟩
    obtain ⟨hA, hB⟩ := h.beside_mid x hD
    have k1 : 0 ≤ side P1 P2 x := by
      have : side P1 P2 x = -(1 / 3) * side a₁ a₂ x := by
        simp only [P1, P2, bandPoint, side, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; nlinarith
    have k3 : 0 ≤ side P3 P4 x := by
      have : side P3 P4 x = -(1 / 3) * side b₁ b₂ x := by
        simp only [P3, P4, bandPoint, side, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; nlinarith
    exact mem_convexHull_quad t1 t3 k1 hl' k3 hl

/-- **The band is a disc with four sides.** -/
theorem isBallPair_bandStrip : IsBallPair E₂ (bandStrip a₁ a₂ b₁ b₂)
    (segment ℝ (bandPoint a₁ a₂) (bandPoint a₂ a₁) ∪ segment ℝ (bandPoint b₁ b₂) (bandPoint b₂ b₁) ∪
      segment ℝ (bandPoint a₂ a₁) (bandPoint b₁ b₂) ∪
      segment ℝ (bandPoint a₁ a₂) (bandPoint b₂ b₁)) := by
  obtain ⟨t1, t2, t3, t4⟩ := h.band_turns
  set P1 := bandPoint a₂ a₁
  set P2 := bandPoint a₁ a₂
  set P3 := bandPoint b₂ b₁
  set P4 := bandPoint b₁ b₂
  set S := bandStrip a₁ a₂ b₁ b₂
  have hS : S = {x | 0 ≤ side P1 P2 x ∧ 0 ≤ side P3 P4 x ∧ 0 ≤ side P4 P1 x ∧
      0 ≤ side P2 P3 x} := by
    have r1 := side_rotate P1 P2 P3
    have r2 := side_rotate P2 P3 P4
    have r3 := side_rotate P3 P4 P1
    have r4 := side_rotate P4 P1 P2
    refine Subset.antisymm (convexHull_min ?_ ((convex_nonneg P1 P2).inter
      ((convex_nonneg P3 P4).inter ((convex_nonneg P4 P1).inter (convex_nonneg P2 P3))))) ?_
    · show ({P1, P2, P3, P4} : Set E₂) ⊆ _
      simp only [insert_subset_iff, singleton_subset_iff, mem_ofPred_eq, side_left, side_right]
      exact ⟨⟨le_rfl, t3.le, le_rfl, by linarith⟩, ⟨le_rfl, by linarith, t4.le, le_rfl⟩,
        ⟨t1.le, le_rfl, by linarith, le_rfl⟩, ⟨by linarith, le_rfl, le_rfl, t2.le⟩⟩
    · rintro x ⟨k1, k2, k3, k4⟩
      exact mem_convexHull_quad t1 t3 k1 k4 k2 k3
  set O := {x | 0 < side P1 P2 x ∧ 0 < side P3 P4 x ∧ 0 < side P4 P1 x ∧ 0 < side P2 P3 x}
  have hO : IsOpen O := (isOpen_lt continuous_const (continuous_side _ _)).inter
    ((isOpen_lt continuous_const (continuous_side _ _)).inter
      ((isOpen_lt continuous_const (continuous_side _ _)).inter
        (isOpen_lt continuous_const (continuous_side _ _))))
  have hne : ∀ {a b c : E₂}, 0 < side a b c → a ≠ b := fun hp e => by
    rw [e, side_same_ends] at hp; exact lt_irrefl _ hp
  have hint : interior S = O := by
    refine Subset.antisymm ?_ (interior_maximal
      (fun x ⟨a, b, c, d⟩ => hS ▸ ⟨a.le, b.le, c.le, d.le⟩) hO)
    intro x hx
    have hstrict : ∀ {a b c : E₂}, (∀ y ∈ S, 0 ≤ side a b y) → 0 < side a b c →
        0 < side a b x := by
      intro a b c hall hpos
      refine (hall x (interior_subset hx)).lt_of_ne fun h0 => ?_
      have hc : Continuous fun r : ℝ => AffineMap.lineMap x c r := AffineMap.lineMap_continuous
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hc.isOpen_preimage _ isOpen_interior) 0
        (by simpa using hx)
      have hmem := hall _ (interior_subset (hball (show -(δ / 2) ∈ ball (0 : ℝ) δ by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]; linarith)))
      rw [side_lineMap, ← h0] at hmem
      nlinarith
    rw [hS] at hstrict
    exact ⟨hstrict (fun y hy => hy.1) t1, hstrict (fun y hy => hy.2.1) t3,
      hstrict (fun y hy => hy.2.2.1) t4, hstrict (fun y hy => hy.2.2.2) t2⟩
  have hcomp : IsCompact S := (toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have hintne : (interior S).Nonempty := by
    refine ⟨(1 / 4 : ℝ) • P1 + (1 / 4 : ℝ) • P2 + (1 / 4 : ℝ) • P3 + (1 / 4 : ℝ) • P4, ?_⟩
    rw [hint]
    simp only [O, mem_ofPred_eq, side, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq (rfl : Module.finrank ℝ E₂ = _)
    (show Convex ℝ S from convex_convexHull ℝ _) hcomp hintne (convex_closedBall (0 : E₂) 1)
    (isCompact_closedBall _ _) (by simp [interior_closedBall])
  refine ⟨e, fun y => ?_⟩
  rw [← mem_sphere_zero_iff_norm (a := (e y : E₂)), ← frontier_closedBall (0 : E₂) one_ne_zero,
    ← he y]
  obtain ⟨x, hx⟩ := y
  show x ∈ _ ↔ x ∈ frontier S
  rw [hcomp.isClosed.frontier_eq, hint, Set.mem_sdiff, and_iff_right hx]
  have hxS : 0 ≤ side P1 P2 x ∧ 0 ≤ side P3 P4 x ∧ 0 ≤ side P4 P1 x ∧ 0 ≤ side P2 P3 x :=
    hS.subset hx
  obtain ⟨k1, k2, k3, k4⟩ := hxS
  simp only [mem_union]
  constructor
  · rintro (((hm | hm) | hm) | hm) hO' <;> rw [segment_eq_image_lineMap] at hm <;>
      obtain ⟨t, -, rfl⟩ := hm
    · linarith [show side P1 P2 (AffineMap.lineMap P2 P1 t) = 0 by simp [side_lineMap], hO'.1]
    · linarith [show side P3 P4 (AffineMap.lineMap P4 P3 t) = 0 by simp [side_lineMap], hO'.2.1]
    · linarith [show side P4 P1 (AffineMap.lineMap P1 P4 t) = 0 by simp [side_lineMap], hO'.2.2.1]
    · linarith [show side P2 P3 (AffineMap.lineMap P2 P3 t) = 0 by simp [side_lineMap], hO'.2.2.2]
  · intro hnot
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hcon
    refine hnot ⟨k1.lt_of_ne fun e => n1 ?_, k2.lt_of_ne fun e => n2 ?_,
      k3.lt_of_ne fun e => n3 ?_, k4.lt_of_ne fun e => n4 ?_⟩
    · rw [segment_symm]
      exact mem_segment_of_band (r := P3) (s := P4) (by rw [← side_rotate]; exact t1) t4 e.symm
        (hne t1) k4 k3
    · rw [segment_symm]
      exact mem_segment_of_band (r := P1) (s := P2) (by rw [← side_rotate]; exact t3) t2 e.symm
        (hne t3) k3 k4
    · rw [segment_symm]
      exact mem_segment_of_band (r := P2) (s := P3) (by rw [← side_rotate]; exact t4) t3 e.symm
        (hne t4) k1 k2
    · exact mem_segment_of_band (r := P4) (s := P1) (by rw [← side_rotate]; exact t2) t1 e.symm
        (hne t2) k2 k1

/-- The band lies inside the union of the regions. -/
theorem bandStrip_subset_interior : bandStrip a₁ a₂ b₁ b₂ ⊆ interior (A ∪ D ∪ B) := by
  obtain ⟨s1, s2, s3, s4⟩ := h.signs
  obtain ⟨p, hp, hp0⟩ := h.exists_left
  obtain ⟨p', hp', hp0'⟩ := h.exists_right
  have hA : ∀ {x}, x ∈ A → x ∈ A ∪ D ∪ B := fun hx => .inl (.inl hx)
  have hB : ∀ {x}, x ∈ B → x ∈ A ∪ D ∪ B := fun hx => .inr hx
  have e : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have hr : (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have n1 := mem_interior_of_sides h.convex_union (hA h.mem_left.1.1) (hA h.mem_left.2.1)
    (hA hp) (hB h.mem_right.1.2) hp0 s1 hr
  have n2 := mem_interior_of_sides h.convex_union (hA h.mem_left.2.1) (hA h.mem_left.1.1)
    (hB h.mem_right.1.2) (hA hp) (by rw [side_swap]; linarith) (by rw [side_swap]; linarith) hr
  have n3 := mem_interior_of_sides h.convex_union (hB h.mem_right.1.2) (hB h.mem_right.2.2)
    (hB hp') (hA h.mem_left.1.1) hp0' s3 hr
  have n4 := mem_interior_of_sides h.convex_union (hB h.mem_right.2.2) (hB h.mem_right.1.2)
    (hA h.mem_left.1.1) (hB hp') (by rw [side_swap]; linarith) (by rw [side_swap]; linarith) hr
  rw [e] at n1 n2 n3 n4
  refine convexHull_min ?_ h.convex_union.interior
  simp only [insert_subset_iff, singleton_subset_iff]
  exact ⟨n2, n1, n4, n3⟩

/-- The band meets the first region in its first end. -/
theorem bandStrip_inter_left : bandStrip a₁ a₂ b₁ b₂ ∩ A =
    segment ℝ (bandPoint a₁ a₂) (bandPoint a₂ a₁) := by
  obtain ⟨t1, t2, t3, t4⟩ := h.band_turns
  obtain ⟨⟨⟨hA1, -⟩, -⟩, ⟨hA2, -⟩, -⟩ := h.bandPoint_mem
  refine Subset.antisymm (fun x ⟨hx, hxA⟩ => ?_) (subset_inter ?_
    (h.convex_left.segment_subset hA1 hA2))
  · rw [h.bandStrip_eq] at hx
    obtain ⟨hD, hl, hl'⟩ := hx
    have h0 : side a₁ a₂ x = 0 := le_antisymm (h.beside_mid x hD).1 (h.beside_left x hxA).1
    have k : side (bandPoint a₂ a₁) (bandPoint a₁ a₂) x = 0 := by
      have : side (bandPoint a₂ a₁) (bandPoint a₁ a₂) x = -(1 / 3) * side a₁ a₂ x := by
        simp only [bandPoint, side, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, h0, mul_zero]
    rw [segment_symm]
    exact mem_segment_of_band (r := bandPoint b₂ b₁) (s := bandPoint b₁ b₂)
      (by rw [← side_rotate]; exact t1) t4 k (fun e => by rw [e, side_same_ends] at t1; linarith)
      hl' hl
  · exact segment_subset_convexHull (by simp) (by simp)

/-- The band meets the piece beyond its first long side in that side. -/
theorem bandStrip_inter_first : bandStrip a₁ a₂ b₁ b₂ ∩
      {x | side (bandPoint b₁ b₂) (bandPoint a₂ a₁) x ≤ 0} =
    segment ℝ (bandPoint a₂ a₁) (bandPoint b₁ b₂) := by
  obtain ⟨t1, t2, t3, t4⟩ := h.band_turns
  refine Subset.antisymm (fun x ⟨hx, hle⟩ => ?_) (subset_inter ?_ ?_)
  · rw [h.bandStrip_eq] at hx
    obtain ⟨hD, hl, hl'⟩ := hx
    rw [segment_symm]
    refine mem_segment_of_band (r := bandPoint a₁ a₂) (s := bandPoint b₂ b₁)
      (by rw [← side_rotate]; exact t4) t3 (le_antisymm hle hl)
      (fun e => by rw [e, side_same_ends] at t4; linarith) ?_ ?_
    · have : side (bandPoint a₂ a₁) (bandPoint a₁ a₂) x = -(1 / 3) * side a₁ a₂ x := by
        simp only [bandPoint, side, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]
      nlinarith [(h.beside_mid x hD).1]
    · have : side (bandPoint b₂ b₁) (bandPoint b₁ b₂) x = -(1 / 3) * side b₁ b₂ x := by
        simp only [bandPoint, side, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]
      nlinarith [(h.beside_mid x hD).2]
  · exact segment_subset_convexHull (by simp) (by simp)
  · refine (convex_nonpos _ _).segment_subset ?_ ?_ <;>
      simp only [mem_ofPred_eq, side_left, side_right, le_refl]

/-- The long sides of the band are apart. -/
theorem disjoint_long_sides : Disjoint (segment ℝ (bandPoint a₂ a₁) (bandPoint b₁ b₂))
    (segment ℝ (bandPoint a₁ a₂) (bandPoint b₂ b₁)) := by
  obtain ⟨l1, l2, l3, l4⟩ := h.side_middle
  set P := (1 / 2 : ℝ) • b₁ + (1 / 2 : ℝ) • b₂
  set R := (1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂
  have ea : (1 / 2 : ℝ) * side P R a₁ + 1 / 2 * side P R a₂ = 0 := by
    rw [← side_combo (by norm_num)]; exact side_right _ _
  have eb : (1 / 2 : ℝ) * side P R b₁ + 1 / 2 * side P R b₂ = 0 := by
    rw [← side_combo (by norm_num)]; exact side_left _ _
  have e13 : (2 / 3 : ℝ) + 1 / 3 = 1 := by norm_num
  refine disjoint_left.2 fun x hx hx' => ?_
  have h1 : side P R x < 0 := by
    have := (convex_pos R P).segment_subset (x := bandPoint a₂ a₁) (y := bandPoint b₁ b₂)
      ?_ ?_ hx
    · rw [mem_ofPred_eq, side_swap] at this; linarith
    all_goals
      simp only [mem_ofPred_eq, bandPoint, side_combo e13, side_swap P R]
      linarith
  have h2 : 0 < side P R x := by
    refine (convex_pos P R).segment_subset ?_ ?_ hx' <;>
      simp only [mem_ofPred_eq, bandPoint, side_combo e13] <;> linarith
  linarith

end IsBandQuad

end NormalSurfaces
