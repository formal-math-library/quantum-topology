/-
The directions in which a trimmed segment meets the circles about its two spots.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Trimmed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The angles at the ends of a trimmed segment

On the circle about a spot the angle is counted from the middle of the strip at the spot, in the
orientation of the coordinates of that strip; the circle meets the side at `π / 2`, at the level
of the spot, and at `3 * π / 2`, one level below. An end in the strip gets the angle next to the
one of these two that has the level at which the segment leaves the strip. If both ends are in
the strip with different levels, the one of the level of the spot is the higher: otherwise the
two pieces, joined by the two arcs of the circle, would interleave. So the two angles differ by
less than a turn.

## Main definitions

* `Manifold3.SeifertIsotopy.turnPoint`: the circles about spots, by angles.
* `Manifold3.SeifertIsotopy.IsExitAngle`: the rule for the angle at an end.

## Main results

* `Manifold3.SeifertIsotopy.IsTrimmed.not_crossed`
* `Manifold3.SeifertIsotopy.IsTrimmed.exists_angles`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The point at angle `φ` of the circle of radius `r` about `P`, for the strip on the side `σ`. -/
def turnPoint (P : ℂ) (σ : ℤ) (r φ : ℝ) : ℂ :=
  ⟨P.re + σ * (r * Real.cos φ), P.im + r * Real.sin φ⟩

@[simp] theorem turnPoint_re (P : ℂ) (σ : ℤ) (r φ : ℝ) :
    (turnPoint P σ r φ).re = P.re + σ * (r * Real.cos φ) := rfl

@[simp] theorem turnPoint_im (P : ℂ) (σ : ℤ) (r φ : ℝ) :
    (turnPoint P σ r φ).im = P.im + r * Real.sin φ := rfl

theorem turnPoint_add (P w : ℂ) (σ : ℤ) (r φ : ℝ) :
    turnPoint (P + w) σ r φ = turnPoint P σ r φ + w :=
  Complex.ext (by simp; ring) (by simp; ring)

theorem turnPoint_add_two_pi (P : ℂ) (σ : ℤ) (r φ : ℝ) :
    turnPoint P σ r (φ + 2 * π) = turnPoint P σ r φ :=
  Complex.ext (by simp) (by simp)

theorem continuous_turnPoint (P : ℂ) (σ : ℤ) (r : ℝ) : Continuous (turnPoint P σ r) :=
  (show Continuous fun φ : ℝ => ((P.re + σ * (r * Real.cos φ) : ℝ) : ℂ) +
      ((P.im + r * Real.sin φ : ℝ) : ℂ) * I by fun_prop).congr
    fun φ => Complex.ext (by simp [-Complex.ofReal_cos, -Complex.ofReal_sin])
      (by simp [-Complex.ofReal_cos, -Complex.ofReal_sin])

/-- The angle rule at the first end: in the strip, the angle is next to the side point of the
level at which the segment leaves. -/
def IsExitAngle (d k : ℤ) (P : ℂ) (c : ℝ → ℂ) (a b φ : ℝ) : Prop :=
  ∀ e ∈ Ioo a b, c e ∈ stripSides k →
    (∀ u ∈ Ico a e, (c u).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) →
      (φ < π / 2 → sideLevel d k (c e) = sideLevel d k P) ∧
        (3 * π / 2 < φ → sideLevel d k (c e) = sideLevel d k P - 1)

namespace IsSpotSide

variable {P : ℂ} {k σ : ℤ} {r : ℝ}

theorem norm_turnPoint_sub (h : IsSpotSide P k σ) (hr : 0 ≤ r) (φ : ℝ) :
    ‖turnPoint P σ r φ - P‖ = r := by
  rw [← Real.sqrt_sq (norm_nonneg (turnPoint P σ r φ - P)), Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, sub_im, turnPoint_re, turnPoint_im, add_sub_cancel_left]
  convert Real.sqrt_sq hr using 2
  linear_combination (r ^ 2 * Real.cos φ ^ 2) * h.cast_sq + r ^ 2 * Real.sin_sq_add_cos_sq φ

/-- The circle is in the open strip where the cosine is positive. -/
theorem turnPoint_mem_Ioo_iff (h : IsSpotSide P k σ) (hr : 0 < r) (hr' : r < 1 / 4) (φ : ℝ) :
    (turnPoint P σ r φ).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) ↔ 0 < Real.cos φ := by
  rw [h.mem_Ioo_iff, stripCoord_re, turnPoint_re, add_sub_cancel_left,
    show (σ : ℝ) * (2 * (σ * (r * Real.cos φ))) = 2 * r * Real.cos φ by
      linear_combination (2 * r * Real.cos φ) * h.cast_sq]
  have := Real.cos_le_one φ
  exact ⟨fun e => by nlinarith [e.1], fun e => ⟨by positivity, by nlinarith⟩⟩

/-- A point of the circle has an angle next to `0` in the open strip, next to `π` outside it. -/
theorem exists_angle (h : IsSpotSide P k σ) (hr : 0 < r) (hr' : r < 1 / 4) {z : ℂ}
    (hz : ‖z - P‖ = r) :
    ∃ α : ℝ, turnPoint P σ r α = z ∧
      (z.re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) ∧ α ∈ Ioo (-(π / 2)) (π / 2) ∨
        z.re ∉ Ioo ((k : ℝ) / 2) ((k + 1) / 2) ∧ α ∈ Icc (π / 2) (3 * π / 2)) := by
  set x := (stripCoord P σ z).re / 2 with hx
  set y := (stripCoord P σ z).im with hy
  have hsq : x ^ 2 + y ^ 2 = r ^ 2 := by
    have := congrArg (· ^ 2) hz
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im] at this
    rw [hx, hy, stripCoord_re, stripCoord_im]
    linear_combination this + (z.re - P.re) ^ 2 * h.cast_sq
  have hyr : y / r ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · rw [le_div_iff₀ hr]; nlinarith [sq_nonneg x]
    · rw [div_le_iff₀ hr]; nlinarith [sq_nonneg x]
  have hroot : r * √(1 - (y / r) ^ 2) = |x| := by
    rw [← Real.sqrt_sq_eq_abs, show x ^ 2 = r ^ 2 * (1 - (y / r) ^ 2) by field_simp; linarith,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hcos : r * Real.cos (Real.arcsin (y / r)) = |x| := by rw [Real.cos_arcsin, hroot]
  have hsin : r * Real.sin (Real.arcsin (y / r)) = y := by
    rw [Real.sin_arcsin hyr.1 hyr.2]
    field_simp
  have hz_re : P.re + σ * x = z.re := by
    rw [hx, stripCoord_re]
    linear_combination (z.re - P.re) * h.cast_sq
  have hopen : z.re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) ↔ 0 < x := by
    rw [h.mem_Ioo_iff, hx]
    refine ⟨fun e => by linarith [e.1], fun e => ⟨by linarith, ?_⟩⟩
    nlinarith [sq_nonneg y]
  obtain ⟨hlo, hhi⟩ := Real.arcsin_mem_Icc (y / r)
  by_cases hpos : 0 < x
  · refine ⟨Real.arcsin (y / r), Complex.ext ?_ ?_, Or.inl ⟨hopen.2 hpos, ?_, ?_⟩⟩
    · rw [turnPoint_re, hcos, abs_of_pos hpos, hz_re]
    · rw [turnPoint_im, hsin, hy, stripCoord_im]; ring
    · refine lt_of_le_of_ne hlo fun e => ?_
      rw [← e, Real.cos_neg, Real.cos_pi_div_two, mul_zero] at hcos
      linarith [abs_pos_of_pos hpos]
    · refine lt_of_le_of_ne hhi fun e => ?_
      rw [e, Real.cos_pi_div_two, mul_zero] at hcos
      linarith [abs_pos_of_pos hpos]
  · refine ⟨π - Real.arcsin (y / r), Complex.ext ?_ ?_,
      Or.inr ⟨fun e => hpos (hopen.1 e), by linarith, by linarith⟩⟩
    · rw [turnPoint_re, Real.cos_pi_sub, mul_neg, hcos, abs_of_nonpos (not_lt.1 hpos), neg_neg,
        hz_re]
    · rw [turnPoint_im, Real.sin_pi_sub, hsin, hy, stripCoord_im]; ring

end IsSpotSide

namespace IsTrimmed

variable {i : Fin 3} {d p q : ℤ} {P : ℂ} {r : ℝ} {c : ℝ → ℂ} {a b : ℝ} {k σ : ℤ}

/-- A right half of the circle, in the coordinates of the strip, by heights. -/
private def halfCircle (r s : ℝ) : ℂ :=
  ⟨2 * √(r ^ 2 - s ^ 2), s⟩

private theorem continuous_halfCircle (r : ℝ) : Continuous (halfCircle r) :=
  (show Continuous fun s : ℝ => ((2 * √(r ^ 2 - s ^ 2) : ℝ) : ℂ) + (s : ℂ) * I by fun_prop).congr
    fun s => Complex.ext (by simp [halfCircle]) (by simp [halfCircle])

private theorem halfCircle_mem {r s : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) :
    (halfCircle r s).re ∈ Icc (0 : ℝ) 1 := by
  have : √(r ^ 2 - s ^ 2) ≤ r :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hr.le)
  exact ⟨by simp [halfCircle], by simp only [halfCircle]; linarith⟩

/-- The point with the coordinates of a point of the half circle is at distance `r`. -/
private theorem norm_of_halfCircle (hs : IsSpotSide P k σ) {r s : ℝ} (hr : 0 < r)
    (hs' : s ∈ Icc (-r) r) {z : ℂ} (hz : stripCoord P σ z = halfCircle r s) : ‖z - P‖ = r := by
  obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 hz
  simp only [stripCoord_re, stripCoord_im, halfCircle] at e₁ e₂
  rw [← Real.sqrt_sq (norm_nonneg (z - P)), Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im,
    e₂]
  convert Real.sqrt_sq hr.le using 2
  have hroot := Real.sq_sqrt (show 0 ≤ r ^ 2 - s ^ 2 by nlinarith [hs'.1, hs'.2])
  have h1 : (z.re - P.re) = σ * √(r ^ 2 - s ^ 2) := by
    linear_combination (σ / 2 : ℝ) * e₁ - (z.re - P.re) * hs.cast_sq
  rw [h1]
  linear_combination √(r ^ 2 - s ^ 2) ^ 2 * hs.cast_sq + hroot

/-- In the open strip the circle is the half circle. -/
private theorem stripCoord_eq_halfCircle (hs : IsSpotSide P k σ) {r : ℝ} {z : ℂ}
    (hz : ‖z - P‖ = r) (hpos : 0 < (stripCoord P σ z).re) :
    stripCoord P σ z = halfCircle r (stripCoord P σ z).im ∧
      (stripCoord P σ z).im ∈ Icc (-r) r := by
  have hsq := congrArg (· ^ 2) hz
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im] at hsq
  simp only [stripCoord_re] at hpos
  have hr : 0 ≤ r := hz ▸ norm_nonneg _
  refine ⟨Complex.ext ?_ rfl, abs_le.1 ((Complex.abs_im_le_norm (z - P)).trans_eq hz)⟩
  simp only [stripCoord_re, stripCoord_im, halfCircle]
  rw [show r ^ 2 - (z.im - P.im) ^ 2 = (σ * (z.re - P.re)) ^ 2 by
      linear_combination -hsq - (z.re - P.re) ^ 2 * hs.cast_sq, Real.sqrt_sq (by linarith)]
  ring

/-- **The pieces at the two ends do not cross.** If both ends are in the strip at the spot, the
second not higher than the first, the first piece does not leave one level below the spot and the
second at the level of its spot. -/
theorem not_crossed (h : IsTrimmed i d p q P r c a b) (hs : IsSpotSide P k σ) {e f : ℝ}
    (he : e ∈ Ioo a b) (he' : c e ∈ stripSides k)
    (hein : ∀ u ∈ Ico a e, (c u).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2))
    (hf : f ∈ Ioo a b) (hf' : c f ∈ stripSides (k + 2 * p))
    (hfin : ∀ u ∈ Ioc f b,
      (c u).re ∈ Ioo (((k + 2 * p : ℤ) : ℝ) / 2) (((k + 2 * p : ℤ) + 1) / 2))
    (hle : sideLevel d k (c e) = sideLevel d k P - 1)
    (hlf : sideLevel d (k + 2 * p) (c f) = sideLevel d k P + q)
    (him : (c b).im - q ≤ (c a).im) : False := by
  set N := stripCoord P σ
  have hN := continuous_stripCoord P σ
  have hr := h.pos
  set V : ℂ := (p : ℂ) + (q : ℂ) * I with hV
  have hV' : ((-p : ℤ) : ℂ) + ((-q : ℤ) : ℂ) * I = -V := by rw [hV]; push_cast; ring
  have hkk : k + 2 * p + 2 * -p = k := by ring
  have hback : ∀ {z}, z ∈ spotStrip (k + 2 * p) → z - V ∈ spotStrip k := fun {z} hz => by
    have := (add_mem_spotStrip_iff (k + 2 * p) (-p) (-q) z).2 hz
    rwa [hkk, hV', ← sub_eq_add_neg] at this
  have ha : c a ∈ spotStrip k := Ioo_subset_Icc_self (hein a ⟨le_rfl, he.1⟩)
  -- the ends, as points of the half circle
  have hpa : 0 < (N (c a)).re := ((hs.mem_Ioo_iff _).1 (hein a ⟨le_rfl, he.1⟩)).1
  have hbS : (c b - V).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) := by
    have := hfin b ⟨hf.2, le_rfl⟩
    simp [hV] at this ⊢
    constructor <;> linarith [this.1, this.2]
  have hpb : 0 < (N (c b - V)).re := ((hs.mem_Ioo_iff _).1 hbS).1
  have hbr : ‖c b - V - P‖ = r := by rw [sub_sub, add_comm V, h.right]
  obtain ⟨hya, hyaI⟩ := stripCoord_eq_halfCircle hs h.left hpa
  obtain ⟨hyb, hybI⟩ := stripCoord_eq_halfCircle hs hbr hpb
  set ya := (N (c a)).im
  set yb := (N (c b - V)).im
  have hlt : yb < ya := by
    refine lt_of_le_of_ne ?_ fun e => ?_
    · simp [N, ya, yb, hV]
      linarith
    · have := hs.injective (hyb.trans (e ▸ hya.symm))
      exact h.lt.ne (h.eq_of_eq a (left_mem_Icc.2 h.lt.le) b (right_mem_Icc.2 h.lt.le) p q
        (by rw [← this]; ring))
  set A := (N ∘ c) '' Icc a e ∪ halfCircle r '' Icc ya r
  set B := (fun t => N (c t - V)) '' Icc f b ∪ halfCircle r '' Icc (-r) yb
  have heI : Icc a e ⊆ Icc a b := Icc_subset_Icc_right he.2.le
  have hfI : Icc f b ⊆ Icc a b := Icc_subset_Icc_left hf.1.le
  have hca : ContinuousOn (N ∘ c) (Icc a e) := hN.comp_continuousOn (h.continuousOn.mono heI)
  have hcb : ContinuousOn (fun t => N (c t - V)) (Icc f b) :=
    hN.comp_continuousOn ((h.continuousOn.mono hfI).sub continuousOn_const)
  have hhc : ∀ {S}, ContinuousOn (halfCircle r) S := (continuous_halfCircle r).continuousOn
  have hApc : IsPathConnected A :=
    (((convex_Icc a e).isPathConnected ⟨a, left_mem_Icc.2 he.1.le⟩).image' hca).union
      (((convex_Icc ya r).isPathConnected ⟨ya, left_mem_Icc.2 hyaI.2⟩).image' hhc)
      ⟨N (c a), ⟨a, left_mem_Icc.2 he.1.le, rfl⟩, ⟨ya, left_mem_Icc.2 hyaI.2, hya.symm⟩⟩
  have hBpc : IsPreconnected B :=
    (isPreconnected_Icc.image _ hcb).union (N (c b - V)) ⟨b, right_mem_Icc.2 hf.2.le, rfl⟩
      ⟨yb, right_mem_Icc.2 hybI.1, hyb.symm⟩ (isPreconnected_Icc.image _ hhc)
  have hAc : IsCompact A :=
    (isCompact_Icc.image_of_continuousOn hca).union (isCompact_Icc.image_of_continuousOn hhc)
  have hBc : IsCompact B :=
    (isCompact_Icc.image_of_continuousOn hcb).union (isCompact_Icc.image_of_continuousOn hhc)
  have hAs : ∀ z ∈ A, z.re ∈ Icc (0 : ℝ) 1 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · refine (hs.mem_spotStrip_iff _).1 ?_
      rcases hx.2.eq_or_lt with rfl | h2
      exacts [stripSides_subset_spotStrip _ he', Ioo_subset_Icc_self (hein x ⟨hx.1, h2⟩)]
    · exact halfCircle_mem hr h.small
  have hBs : ∀ z ∈ B, z.re ∈ Icc (0 : ℝ) 1 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · refine (hs.mem_spotStrip_iff _).1 (hback ?_)
      rcases hx.1.eq_or_lt with rfl | h1
      exacts [stripSides_subset_spotStrip _ hf', Ioo_subset_Icc_self (hfin x ⟨h1, hx.2⟩)]
    · exact halfCircle_mem hr h.small
  have hd : Disjoint A B := by
    rw [disjoint_left]
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
    · have hxy' := hs.injective hxy
      obtain rfl := h.eq_of_eq x (heI hx) y (hfI hy) p q (by rw [← hxy']; ring)
      have : (p : ℝ) = 0 := by
        have := congrArg Complex.re hxy'
        simp [hV] at this
        exact_mod_cast this
      have h2 := h.two_le
      simp [Int.cast_eq_zero.1 this] at h2
    · rcases hx.1.eq_or_lt with rfl | h1
      · have : y = ya := congrArg Complex.im hxy
        linarith [hy.2]
      · have := h.far x ⟨h1, hx.2.trans_lt he.2⟩ P h.mem
        linarith [norm_of_halfCircle hs hr ⟨hy.1, hy.2.trans hybI.2⟩ hxy.symm]
    · rcases hy.2.eq_or_lt with rfl | h2
      · have : yb = x := congrArg Complex.im hxy
        linarith [hx.1]
      · have := h.far y ⟨hf.1.trans_le hy.1, h2⟩ _ h.mem'
        have e := norm_of_halfCircle hs hr ⟨hyaI.1.trans hx.1, hx.2⟩ hxy
        rw [sub_sub, add_comm V] at e
        linarith
    · have : y = x := congrArg Complex.im hxy
      linarith [hx.1, hy.2]
  -- the levels place the exits
  have hfS : c f - V ∈ stripSides k := by
    have := (add_mem_stripSides_iff (k + 2 * p) (-p) (-q) (c f)).2 hf'
    rwa [hkk, hV', ← sub_eq_add_neg] at this
  have hfs : c f - V ∉ spots := by
    rintro ⟨m, n, e₁, e₂⟩
    refine h.notMem (Ioo_subset_Icc_self hf) ⟨m + 2 * p, n + q, ?_, ?_⟩ <;>
      simp [hV] at e₁ e₂ ⊢ <;> linarith
  have hlf' : sideLevel d k (c f - V) = sideLevel d k P + ((0 : ℤ) : ℝ) := by
    have := sideLevel_add d (k + 2 * p) (-p) (-q) (c f)
    rw [hkk, hV', ← sub_eq_add_neg, hlf] at this
    push_cast at this ⊢
    linarith
  obtain ⟨e0, e1⟩ := hs.coord_of_level he' (h.notMem (Ioo_subset_Icc_self he)) (l := -1)
    (by push_cast; linarith)
  obtain ⟨f0, f1⟩ := hs.coord_of_level hfS hfs hlf'
  have hfar : ∀ {z : ℂ}, r < ‖z - P‖ → (N z).re = 0 → r < |(N z).im| := fun {z} hz h0 => by
    have h0' : z.re = P.re := by
      simp only [N, stripCoord_re] at h0
      linear_combination (σ / 2 : ℝ) * h0 - (z.re - P.re) * hs.cast_sq
    have e : ‖z - P‖ = |(N z).im| := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (z - P)), Complex.sq_norm,
        Complex.normSq_apply, sub_re, h0', sub_self]
      simp [N, sq]
    rwa [← e]
  refine not_interleaved hApc hAc hBpc hBc hAs hBs hd
    (Or.inr ⟨r, right_mem_Icc.2 hyaI.2, rfl⟩) (Or.inl ⟨e, right_mem_Icc.2 he.1.le, rfl⟩)
    (Or.inr ⟨-r, left_mem_Icc.2 hybI.1, rfl⟩) (Or.inl ⟨f, left_mem_Icc.2 hf.2.le, rfl⟩)
    (by simp [halfCircle]) (by simp [halfCircle]) (by simp [halfCircle]; linarith)
    ((hs.mem_sides_iff _).1 he') ((hs.mem_sides_iff _).1 hfS) (fun g => ?_) (fun g => ?_)
    fun g g' => ?_
  · have := hfar (h.far e he P h.mem) g
    obtain ⟨g1, g2⟩ := e0 g
    rw [abs_of_neg (by push_cast at g2; linarith)] at this
    show (N (c e)).im < -r
    linarith
  · have := hfar (z := c f - V) (by rw [sub_sub, add_comm V]; exact h.far f hf _ h.mem') g
    obtain ⟨g1, g2⟩ := f0 g
    rw [abs_of_pos (by push_cast at g1; linarith)] at this
    exact this
  · have := (e1 g).2
    have := (f1 g').1
    push_cast at *
    simp only [comp_apply]
    linarith

/-- An end has an angle by the rule, and it is the one next to `0` or a turn more. -/
theorem exists_exitAngle (h : IsTrimmed i d p q P r c a b) (hs : IsSpotSide P k σ)
    (hk : stripPart k = i) :
    ∃ φ, turnPoint P σ r φ = c a ∧ IsExitAngle d k P c a b φ ∧
      (φ ∈ Icc (π / 2) (3 * π / 2) ∨ ∃ e ∈ Ioo a b, c e ∈ stripSides k ∧
        (∀ u ∈ Ico a e, (c u).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) ∧
        (φ ∈ Ioo (-(π / 2)) (π / 2) ∧ sideLevel d k (c e) = sideLevel d k P ∨
          φ - 2 * π ∈ Ioo (-(π / 2)) (π / 2) ∧
            sideLevel d k (c e) = sideLevel d k P - 1)) := by
  obtain ⟨α, hα, hcases⟩ := hs.exists_angle h.pos h.small h.left
  rcases hcases with ⟨hin, hI⟩ | ⟨-, hI⟩
  swap
  · exact ⟨α, hα, fun e _ _ _ => ⟨fun g => absurd g hI.1.not_gt, fun g => absurd g hI.2.not_gt⟩,
      Or.inl hI⟩
  obtain ⟨e, he, he', hein⟩ := h.exists_exit hs hin
  have huniq : ∀ e' ∈ Ioo a b, c e' ∈ stripSides k →
      (∀ u ∈ Ico a e', (c u).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)) → e' = e := by
    intro e₁ he₁ hS hI₁
    have hno : ∀ {x}, c x ∈ stripSides k → ¬(c x).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2) :=
      fun hx hx' => by
        rcases hx with g | g <;> rw [g] at hx'
        exacts [hx'.1.false, hx'.2.false]
    exact le_antisymm (not_lt.1 fun g => hno he' (hI₁ e ⟨he.1.le, g⟩))
      (not_lt.1 fun g => hno hS (hein e₁ ⟨he₁.1.le, g⟩))
  rcases h.exit_level hs hk he he' hein with hl | hl
  · refine ⟨α, hα, fun e' g1 g2 g3 => ?_, Or.inr ⟨e, he, he', hein, Or.inl ⟨hI, hl⟩⟩⟩
    rw [huniq e' g1 g2 g3]
    exact ⟨fun _ => hl, fun g => absurd g (by linarith [hI.2, Real.pi_pos])⟩
  · refine ⟨α + 2 * π, (turnPoint_add_two_pi _ _ _ _).trans hα, fun e' g1 g2 g3 => ?_,
      Or.inr ⟨e, he, he', hein, Or.inr ⟨by simpa using hI, hl⟩⟩⟩
    rw [huniq e' g1 g2 g3]
    exact ⟨fun g => absurd g (by linarith [hI.1, Real.pi_pos]), fun _ => hl⟩

/-- **The angles.** The ends of a trimmed segment have angles by the rule less than a turn
apart. -/
theorem exists_angles (h : IsTrimmed i d p q P r c a b) (hs : IsSpotSide P k σ)
    (hk : stripPart k = i) :
    ∃ φ ψ, φ ∈ Ioo (-(π / 2)) (5 * π / 2) ∧ ψ ∈ Ioo (-(π / 2)) (5 * π / 2) ∧
      turnPoint P σ r φ = c a ∧ turnPoint (P + (p + q * I)) σ r ψ = c b ∧
      φ ≠ ψ ∧ |φ - ψ| < 2 * π ∧ IsExitAngle d k P c a b φ ∧
      IsExitAngle d (k + 2 * p) (P + (p + q * I)) (fun t => c (a + b - t)) a b ψ := by
  have hs' := hs.add_lattice p q
  have hk' : stripPart (k + 2 * p) = i := by
    rw [← hk]
    simp [stripPart, Int.even_add]
  obtain ⟨φ, hφ, hφr, hφc⟩ := h.exists_exitAngle hs hk
  obtain ⟨ψ, hψ, hψr, hψc⟩ := h.reverse.exists_exitAngle hs' hk'
  simp only [add_sub_cancel_left] at hψ
  have hsin : ∀ {x y : ℝ}, x ∈ Ioo (-(π / 2)) (π / 2) → y ∈ Ioo (-(π / 2)) (π / 2) → x ≤ y →
      r * Real.sin x ≤ r * Real.sin y := fun hx hy hxy =>
    mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two hx.1.le hy.2.le hxy) h.pos.le
  have hb1 : Real.sin (ψ - 2 * π) = Real.sin ψ := Real.sin_sub_two_pi ψ
  have ha1 : Real.sin (φ - 2 * π) = Real.sin φ := Real.sin_sub_two_pi φ
  have hma : (c a).im = P.im + r * Real.sin φ := by rw [← hφ, turnPoint_im]
  have hmb : (c b).im = P.im + q + r * Real.sin ψ := by rw [← hψ, turnPoint_im]; simp
  have hpi := Real.pi_pos
  refine ⟨φ, ψ, ?_, ?_, hφ, hψ, fun e => ?_, ?_, hφr, hψr⟩
  · rcases hφc with g | ⟨-, -, -, -, ⟨g, -⟩ | ⟨g, -⟩⟩ <;> constructor <;> linarith [g.1, g.2]
  · rcases hψc with g | ⟨-, -, -, -, ⟨g, -⟩ | ⟨g, -⟩⟩ <;> constructor <;> linarith [g.1, g.2]
  · refine h.lt.ne (h.eq_of_eq a (left_mem_Icc.2 h.lt.le) b (right_mem_Icc.2 h.lt.le) p q ?_)
    rw [← hψ, ← hφ, turnPoint_add, e]
  rw [abs_lt]
  rcases hφc with g | ⟨e, he, he', hein, ⟨g, hl⟩ | ⟨g, hl⟩⟩ <;>
    rcases hψc with g' | ⟨f, hf, hf', hfin, ⟨g', hl'⟩ | ⟨g', hl'⟩⟩
  all_goals try (constructor <;> linarith [g.1, g.2, g'.1, g'.2])
  -- both in the strip with different levels
  · refine ⟨?_, by linarith [g.2, g'.1]⟩
    by_contra hge
    refine h.reverse.not_crossed hs' hf hf' hfin (f := a + b - e)
      ⟨by linarith [he.2], by linarith [he.1]⟩ ?_ (fun u hu => ?_) hl' ?_ ?_
    · rw [show k + 2 * p + 2 * -p = k by ring, sub_sub_cancel]
      exact he'
    · rw [show k + 2 * p + 2 * -p = k by ring]
      exact hein _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · rw [show k + 2 * p + 2 * -p = k by ring, sub_sub_cancel, hl, sideLevel_add]
      push_cast
      ring
    · simp only [add_sub_cancel_left, add_sub_cancel_right, Int.cast_neg]
      have := hsin g g' (by linarith [not_lt.1 hge])
      rw [hb1] at this
      linarith
  · refine ⟨by linarith [g.1, g'.2], ?_⟩
    by_contra hge
    refine h.not_crossed hs he he' hein (f := a + b - f)
      ⟨by linarith [hf.2], by linarith [hf.1]⟩ hf' (fun u hu => ?_) hl ?_ ?_
    · have := hfin (a + b - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      simpa only [sub_sub_cancel] using this
    · rw [hl', sideLevel_add]
    · have := hsin g' g (by linarith [not_lt.1 hge])
      rw [ha1] at this
      linarith

end IsTrimmed

end Manifold3.SeifertIsotopy

end
