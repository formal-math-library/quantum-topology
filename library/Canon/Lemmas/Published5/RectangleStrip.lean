/-
Whitney rectangles in the coordinates of the strip.
-/
import Canon.Lemmas.Published5.LeftArc
import Canon.Lemmas.Published5.StripGluing
import Canon.Published5.HolomorphicRectangle

/-!
# Rectangles as maps of the strip

The boundary of the disk is the two edges of the strip `[0, 1] × ℝ` with the ends `-i` and `i`, and
the vertices `-1` and `fourthVertex h` of a rectangle are the points `(0, 0)` and `(0, h)`.

## Main results

* `Published5.isWhitneyRectangle_iff_stripArc`: a map of the disk is a Whitney rectangle when its
  values on the two edges of the strip are in the four subsets.
-/

noncomputable section

open Set Metric
open HeegaardFloer (stripMap)
open FloerAnalysis.StripPath
open scoped unitInterval Real

namespace Published5

/-- The point with the strip coordinates `(0, t)`. -/
theorem coe_stripPoint_zero (t : ℝ) : (stripPoint (t, 0) : ℂ) = fourthVertex t := by
  rw [coe_stripPoint, stripMap, fourthVertex, HeegaardFloer.stripPoint, stripPair]
  simp only [Icc.coe_zero, Complex.ofReal_zero, zero_add]
  rw [show (π : ℂ) * Complex.I * (t * Complex.I) = Complex.I * π * (Complex.I * t) by ring]

/-- The left edge of the strip is the left half of the circle, traversed upwards. -/
theorem im_fourthVertex_le_iff {s t : ℝ} : (fourthVertex s).im ≤ (fourthVertex t).im ↔ s ≤ t := by
  have h : ∀ t : ℝ, (fourthVertex t).im =
      2 * Real.tanh (π * t / 2) / (1 + Real.tanh (π * t / 2) ^ 2) := fun t => by
    rw [fourthVertex, stripPoint_zero_eq_arcPoint, arcPoint_eq]
  rw [h, h, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := abs_lt.1 (Real.abs_tanh_lt_one (π * s / 2))
  have h2 := abs_lt.1 (Real.abs_tanh_lt_one (π * t / 2))
  have h3 : Real.tanh (π * s / 2) ≤ Real.tanh (π * t / 2) ↔ s ≤ t := by
    rw [← Real.artanh_le_artanh_iff h1 h2, Real.artanh_tanh, Real.artanh_tanh,
      div_le_div_iff_of_pos_right two_pos, mul_le_mul_iff_right₀ Real.pi_pos]
  rw [← h3]
  set a := Real.tanh (π * s / 2)
  set b := Real.tanh (π * t / 2)
  have key : 2 * b * (1 + a ^ 2) - 2 * a * (1 + b ^ 2) = 2 * ((b - a) * (1 - a * b)) := by ring
  have hab : 0 < 1 - a * b := by nlinarith
  constructor
  · intro h
    by_contra hc
    nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) hab]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hab.le]

/-- A point of the strip on the unit circle is on one of the two edges. -/
theorem edge_of_norm_eq_one {p : ℝ × I} (hp : ‖(stripPoint p : ℂ)‖ = 1) :
    (p.2 = 0 ∧ (stripPoint p : ℂ).re < 0) ∨ (p.2 = 1 ∧ 0 < (stripPoint p : ℂ).re) := by
  rw [coe_stripPoint] at hp ⊢
  rcases (re_stripPair_mem p).1.eq_or_lt with h0 | h0
  · exact Or.inl ⟨Subtype.ext ((re_stripPair p).symm.trans h0.symm),
      HeegaardFloer.re_stripMap_neg_of_re_eq_zero h0.symm⟩
  rcases (re_stripPair_mem p).2.eq_or_lt with h1 | h1
  · exact Or.inr ⟨Subtype.ext ((re_stripPair p).symm.trans h1),
      HeegaardFloer.re_stripMap_pos_of_re_eq_one h1⟩
  exact absurd hp (HeegaardFloer.norm_stripMap_lt h0 h1).ne

/-- The edges of the strip are on the unit circle. -/
theorem norm_stripPoint_edge (t : ℝ) : (‖(stripPoint (t, 0) : ℂ)‖ = 1 ∧
    (stripPoint (t, 0) : ℂ).re < 0) ∧ ‖(stripPoint (t, 1) : ℂ)‖ = 1 ∧
      0 < (stripPoint (t, 1) : ℂ).re := by
  have h0 : (stripPair (t, 0)).re = 0 := by simp [re_stripPair]
  have h1 : (stripPair (t, 1)).re = 1 := by simp [re_stripPair]
  exact ⟨⟨HeegaardFloer.norm_stripMap_of_re_eq_zero h0,
    HeegaardFloer.re_stripMap_neg_of_re_eq_zero h0⟩,
    HeegaardFloer.norm_stripMap_of_re_eq_one h1, HeegaardFloer.re_stripMap_pos_of_re_eq_one h1⟩

/-- The vertex `-1` is the point `(0, 0)` of the strip. -/
theorem coe_stripPoint_zero_zero : (stripPoint (0, 0) : ℂ) = -1 := by
  rw [coe_stripPoint_zero, fourthVertex, stripPoint_zero_eq_arcPoint, arcPoint]
  simp

variable {X : Type*} [TopologicalSpace X] {A B C D : Set X} {x y v w : X} {h : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- A map of the disk is a Whitney rectangle exactly when it has the right values at the vertices
and on the edges of the strip. -/
theorem isWhitneyRectangle_iff_stripArc : IsWhitneyRectangle h A B C D x y v w u ↔
    0 < h ∧ (u bottomPoint = x ∧ stripArc u 0 0 = y ∧ stripArc u h 0 = v ∧ u topPoint = w) ∧
      (x ∈ A ∩ B ∧ w ∈ A ∩ D) ∧ (∀ t, stripArc u t 1 ∈ A) ∧ (∀ t ≤ 0, stripArc u t 0 ∈ B) ∧
        (∀ t, 0 ≤ t → t ≤ h → stripArc u t 0 ∈ C) ∧ ∀ t ≥ h, stripArc u t 0 ∈ D := by
  have h0 : ∀ t : ℝ, (stripPoint (t, 0) : ℂ).im ≤ 0 ↔ t ≤ 0 := fun t => by
    have := im_fourthVertex_le_iff (s := t) (t := 0)
    rwa [← coe_stripPoint_zero 0, coe_stripPoint_zero_zero, ← coe_stripPoint_zero, Complex.neg_im,
      Complex.one_im, neg_zero] at this
  have h0' : ∀ t : ℝ, 0 ≤ (stripPoint (t, 0) : ℂ).im ↔ 0 ≤ t := fun t => by
    have := im_fourthVertex_le_iff (s := 0) (t := t)
    rwa [← coe_stripPoint_zero 0, coe_stripPoint_zero_zero, ← coe_stripPoint_zero, Complex.neg_im,
      Complex.one_im, neg_zero] at this
  have hb : ‖(bottomPoint : ℂ)‖ = 1 := by simp [bottomPoint]
  have ht : ‖(topPoint : ℂ)‖ = 1 := by simp [topPoint]
  have hF : ∀ h, (fourthVertex h).im ≤ 1 := fun h => by
    rw [← coe_stripPoint_zero]
    exact (Complex.abs_im_le_norm _).trans (norm_stripPoint_edge h).1.1.le |>.trans' (le_abs_self _)
  constructor
  · rintro ⟨hh, ⟨hx, hy, hv, hw⟩, hA, hE⟩
    refine ⟨hh, ⟨hx _ rfl, hy _ coe_stripPoint_zero_zero, hv _ (coe_stripPoint_zero h), hw _ rfl⟩,
      ⟨⟨hx bottomPoint rfl ▸ hA _ hb (by simp [bottomPoint]),
        hx bottomPoint rfl ▸ (hE _ hb (by simp [bottomPoint])).1 (by simp [bottomPoint])⟩,
        hw topPoint rfl ▸ hA _ ht (by simp [topPoint]),
        hw topPoint rfl ▸ (hE _ ht (by simp [topPoint])).2.2 (by simpa [topPoint] using hF h)⟩,
      fun t => hA _ (norm_stripPoint_edge t).2.1 (norm_stripPoint_edge t).2.2.le, fun t ht => ?_,
      fun t ht ht' => ?_, fun t ht => ?_⟩
    · exact (hE _ (norm_stripPoint_edge t).1.1 (norm_stripPoint_edge t).1.2.le).1 ((h0 t).2 ht)
    · exact (hE _ (norm_stripPoint_edge t).1.1 (norm_stripPoint_edge t).1.2.le).2.1 ((h0' t).2 ht)
        (by rw [coe_stripPoint_zero]; exact im_fourthVertex_le_iff.2 ht')
    · exact (hE _ (norm_stripPoint_edge t).1.1 (norm_stripPoint_edge t).1.2.le).2.2
        (by rw [coe_stripPoint_zero]; exact im_fourthVertex_le_iff.2 ht)
  · rintro ⟨hh, ⟨hx, hy, hv, hw⟩, ⟨hxA, hwA⟩, kA, kB, kC, kD⟩
    refine ⟨hh, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩, fun z hz hr => ?_,
      fun z hz hr => ?_⟩
    · rw [show z = bottomPoint from Subtype.ext hz, hx]
    · rw [show z = stripPoint (0, 0) from Subtype.ext (hz.trans coe_stripPoint_zero_zero.symm)]
      exact hy
    · rw [show z = stripPoint (h, 0) from Subtype.ext (hz.trans (coe_stripPoint_zero h).symm)]
      exact hv
    · rw [show z = topPoint from Subtype.ext hz, hw]
    · rcases eq_or_mem_range z with rfl | rfl | ⟨p, rfl⟩
      · exact hx ▸ hxA.1
      · exact hw ▸ hwA.1
      · rcases edge_of_norm_eq_one hz with ⟨-, h⟩ | ⟨h, -⟩
        · exact absurd h (not_lt.2 hr)
        · have := kA p.1
          rwa [stripArc_apply, ← h] at this
    · rcases eq_or_mem_range z with rfl | rfl | ⟨⟨t, s⟩, rfl⟩
      · refine ⟨fun _ => hx ▸ hxA.2, fun hi => ?_, fun hi => ?_⟩
        · norm_num [bottomPoint] at hi
        · have := im_fourthVertex_le_iff.2 hh.le
          rw [← coe_stripPoint_zero 0, coe_stripPoint_zero_zero, Complex.neg_im, Complex.one_im,
            neg_zero] at this
          have := this.trans hi
          norm_num [bottomPoint] at this
      · refine ⟨fun hi => ?_, fun _ hi => ?_, fun _ => hw ▸ hwA.2⟩
        · norm_num [topPoint] at hi
        · have := im_fourthVertex_le_iff (s := h + 1) (t := h)
          have h1 := (hF (h + 1)).trans (by simpa [topPoint] using hi)
          linarith [this.1 h1]
      · rcases edge_of_norm_eq_one hz with ⟨h, -⟩ | ⟨-, h⟩
        · obtain rfl : s = 0 := h
          rw [h0, h0', coe_stripPoint_zero, im_fourthVertex_le_iff, im_fourthVertex_le_iff]
          exact ⟨kB t, kC t, kD t⟩
        · exact absurd h (not_lt.2 hr)

end Published5

end
