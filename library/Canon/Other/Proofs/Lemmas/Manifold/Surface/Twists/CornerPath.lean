import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-!
# Paths that round the two corners of a crossing

A corner path runs in a strip from the fibre over `0` below the axis to the fibre over `1` above
it, parametrised by the sum of the coordinates. It is given by its first coordinate. Corner paths
form a convex set. The standard one follows the axis between two short corners, and the second
corner is the first one with the coordinates exchanged.

## Main definitions

* `IsCornerPath r Φ`
* `cornerPath ε`
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon

/-- The first coordinate of a path in the strip of half-width `r` which runs up the fibre over `0`
as far as height `-r` and on to height `r` of the fibre over `1`, parametrised by the sum of the
coordinates, and which meets the first fibre only below the axis and the second only above it. -/
structure IsCornerPath (r : ℝ) (Φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  eq_zero : ∀ u ≤ -r, Φ u = 0
  eq_one : ∀ u, 1 + r ≤ u → Φ u = 1
  mem_Icc : ∀ u, Φ u ∈ Icc (0 : ℝ) 1
  abs_sub_le : ∀ u ∈ Icc (-r) (1 + r), |u - Φ u| ≤ r
  neg_of_eq_zero : ∀ u, Φ u = 0 → u < 0
  one_lt_of_eq_one : ∀ u, Φ u = 1 → 1 < u

/-- The half-width of the strip of a corner path is nonnegative. -/
theorem IsCornerPath.nonneg {r : ℝ} {Φ : ℝ → ℝ} (hΦ : IsCornerPath r Φ) : 0 ≤ r := by
  by_contra h
  exact lt_irrefl 0 (hΦ.neg_of_eq_zero 0 (hΦ.eq_zero 0 (by linarith)))

/-- Corner paths form a convex set. -/
theorem IsCornerPath.combination {r c : ℝ} {Φ Ψ : ℝ → ℝ} (hΦ : IsCornerPath r Φ)
    (hΨ : IsCornerPath r Ψ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    IsCornerPath r fun u => (1 - c) * Φ u + c * Ψ u where
  contDiff := (contDiff_const.mul hΦ.contDiff).add (contDiff_const.mul hΨ.contDiff)
  eq_zero u hu := by simp [hΦ.eq_zero u hu, hΨ.eq_zero u hu]
  eq_one u hu := by simp [hΦ.eq_one u hu, hΨ.eq_one u hu]
  mem_Icc u := by
    obtain ⟨a₁, a₂⟩ := hΦ.mem_Icc u
    obtain ⟨b₁, b₂⟩ := hΨ.mem_Icc u
    constructor <;> nlinarith
  abs_sub_le u hu := by
    obtain ⟨a₁, a₂⟩ := abs_le.1 (hΦ.abs_sub_le u hu)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (hΨ.abs_sub_le u hu)
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith
  neg_of_eq_zero u hu := by
    rcases h1.lt_or_eq with h | rfl
    · refine hΦ.neg_of_eq_zero u (le_antisymm ?_ (hΦ.mem_Icc u).1)
      nlinarith [(hΨ.mem_Icc u).1]
    · exact hΨ.neg_of_eq_zero u (by simpa using hu)
  one_lt_of_eq_one u hu := by
    rcases h1.lt_or_eq with h | rfl
    · refine hΦ.one_lt_of_eq_one u (le_antisymm (hΦ.mem_Icc u).2 ?_)
      nlinarith [(hΨ.mem_Icc u).2]
    · exact hΨ.one_lt_of_eq_one u (by simpa using hu)

/-- A function rounding the corner of `max u 0` within `ε` of zero from above. -/
def cornerRise (ε u : ℝ) : ℝ :=
  u * smoothTransition (4 * u / ε) +
    ε / 4 * (smoothTransition (2 * (u + ε) / ε) * smoothTransition (2 * (ε - u) / ε))

/-- The standard corner path: along the axis between two corners. -/
def cornerPath (ε u : ℝ) : ℝ := cornerRise ε u - cornerRise ε (u - 1)

variable {ε u : ℝ}

/-- The corner is smooth. -/
lemma contDiff_cornerRise (ε : ℝ) : ContDiff ℝ ∞ (cornerRise ε) :=
  (contDiff_id.mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const ε))).add
    (contDiff_const.mul ((smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const ε)).mul
      (smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const ε))))

/-- Before the corner the function vanishes. -/
lemma cornerRise_of_le (hε : 0 < ε) (hu : u ≤ -ε) : cornerRise ε u = 0 := by
  rw [cornerRise, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le),
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
  simp

/-- After the corner the function is the identity. -/
lemma cornerRise_of_ge (hε : 0 < ε) (hu : ε ≤ u) : cornerRise ε u = u := by
  rw [cornerRise, smoothTransition.one_of_one_le (show 1 ≤ 4 * u / ε by
      rw [le_div_iff₀ hε]; linarith),
    smoothTransition.zero_of_nonpos (x := 2 * (ε - u) / ε)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
  simp

/-- The corner lies on or above `max u 0`, at most a quarter of `ε` above. -/
lemma cornerRise_bounds (hε : 0 < ε) (u : ℝ) :
    max u 0 ≤ cornerRise ε u ∧ cornerRise ε u ≤ max u 0 + ε / 4 := by
  set p := smoothTransition (4 * u / ε) with hp
  set q := smoothTransition (2 * (u + ε) / ε) * smoothTransition (2 * (ε - u) / ε) with hq
  have hp0 : 0 ≤ p := smoothTransition.nonneg _
  have hp1 : p ≤ 1 := smoothTransition.le_one _
  have hq0 : 0 ≤ q := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have hq1 : q ≤ 1 := mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
    (smoothTransition.le_one _)
  rw [show cornerRise ε u = u * p + ε / 4 * q from rfl]
  rcases le_or_gt u 0 with h | h
  · have : p = 0 := smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
    rw [this, max_eq_right h]
    constructor <;> nlinarith
  · rw [max_eq_left h.le]
    refine ⟨?_, by nlinarith⟩
    rcases le_or_gt (ε / 4) u with h' | h'
    · have : p = 1 := smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith)
      rw [this]
      nlinarith
    · have : q = 1 := by
        rw [hq, smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith),
          smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith), mul_one]
      rw [this]
      nlinarith

/-- The corner vanishes only before zero and is the identity only after it. -/
lemma cornerRise_strict (hε : 0 < ε) (u : ℝ) :
    (cornerRise ε u = 0 → u < 0) ∧ (cornerRise ε u = u → 0 < u) := by
  have hmid : |u| ≤ ε / 2 → cornerRise ε u = u * smoothTransition (4 * u / ε) + ε / 4 := fun h => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    rw [cornerRise, smoothTransition.one_of_one_le (x := 2 * (u + ε) / ε)
        (by rw [le_div_iff₀ hε]; linarith),
      smoothTransition.one_of_one_le (x := 2 * (ε - u) / ε) (by rw [le_div_iff₀ hε]; linarith)]
    ring
  constructor
  · intro h
    by_contra hu
    push Not at hu
    have h₁ := (cornerRise_bounds hε u).1
    have h₀ : u = 0 := le_antisymm (by linarith [le_max_left u 0]) hu
    rw [hmid (by simp [h₀]; linarith), h₀, zero_mul] at h
    linarith
  · intro h
    by_contra hu
    push Not at hu
    have h₁ := (cornerRise_bounds hε u).1
    rw [max_eq_right hu] at h₁
    have h₀ : u = 0 := by linarith
    rw [hmid (by simp [h₀]; linarith), h₀, zero_mul] at h
    linarith

/-- Up to the second corner the standard path is the first corner. -/
lemma cornerPath_of_le (hε : 0 < ε) (hu : u ≤ 1 - ε) : cornerPath ε u = cornerRise ε u := by
  rw [cornerPath, cornerRise_of_le hε (by linarith : u - 1 ≤ -ε), sub_zero]

/-- From the first corner on the standard path is one short of the second corner. -/
lemma cornerPath_of_ge (hε : 0 < ε) (hu : ε ≤ u) : cornerPath ε u = u - cornerRise ε (u - 1) := by
  rw [cornerPath, cornerRise_of_ge hε hu]

/-- The standard path is a corner path. -/
theorem isCornerPath_cornerPath {r : ℝ} (hε : 0 < ε) (hεr : 2 * ε ≤ r) (hr : r < 1 / 4) :
    IsCornerPath r (cornerPath ε) where
  contDiff := (contDiff_cornerRise ε).sub
    ((contDiff_cornerRise ε).comp (contDiff_id.sub contDiff_const))
  eq_zero u hu := by
    rw [cornerPath_of_le hε (by linarith), cornerRise_of_le hε (by linarith)]
  eq_one u hu := by
    rw [cornerPath_of_ge hε (by linarith), cornerRise_of_ge hε (by linarith)]
    ring
  mem_Icc u := by
    rcases le_or_gt u (1 - ε) with h | h
    · rw [cornerPath_of_le hε h]
      obtain ⟨h₁, h₂⟩ := cornerRise_bounds hε u
      exact ⟨(le_max_right u 0).trans h₁, h₂.trans (by
        rcases max_cases u 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith)⟩
    · rw [cornerPath_of_ge hε (by linarith)]
      obtain ⟨h₁, h₂⟩ := cornerRise_bounds hε (u - 1)
      constructor
      · rcases max_cases (u - 1) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h₂ <;> linarith
      · linarith [le_max_left (u - 1) 0]
  abs_sub_le u hu := by
    rw [abs_le]
    rcases le_or_gt u (1 - ε) with h | h
    · rw [cornerPath_of_le hε h]
      obtain ⟨h₁, h₂⟩ := cornerRise_bounds hε u
      refine ⟨?_, by linarith [le_max_left u 0]⟩
      rcases le_or_gt u (-ε) with h' | h'
      · linarith [cornerRise_of_le hε h', hu.1]
      · rcases max_cases u 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h₂ <;> linarith
    · rw [cornerPath_of_ge hε (by linarith)]
      obtain ⟨h₁, h₂⟩ := cornerRise_bounds hε (u - 1)
      refine ⟨by linarith [le_max_right (u - 1) 0], ?_⟩
      rcases le_or_gt ε (u - 1) with h' | h'
      · linarith [cornerRise_of_ge hε h', hu.2]
      · rcases max_cases (u - 1) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h₂ <;> linarith
  neg_of_eq_zero u hu := by
    rcases le_or_gt u (1 - ε) with h | h
    · exact (cornerRise_strict hε u).1 (by rwa [cornerPath_of_le hε h] at hu)
    · rw [cornerPath_of_ge hε (by linarith)] at hu
      obtain ⟨-, h₂⟩ := cornerRise_bounds hε (u - 1)
      rcases max_cases (u - 1) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h₂ <;> linarith
  one_lt_of_eq_one u hu := by
    rcases le_or_gt u ε with h | h
    · rw [cornerPath_of_le hε (by linarith)] at hu
      obtain ⟨-, h₂⟩ := cornerRise_bounds hε u
      rcases max_cases u 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h₂ <;> linarith
    · rw [cornerPath_of_ge hε h.le] at hu
      linarith [(cornerRise_strict hε (u - 1)).2 (by linarith)]

/-- Near one the standard path is its part near zero with the coordinates exchanged. -/
theorem cornerPath_add_one (hε : 0 < ε) (hε' : ε < 1 / 4) {v : ℝ} (hv : |v| ≤ ε) :
    cornerPath ε (1 + v) = 1 + (v - cornerPath ε v) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hv
  rw [cornerPath_of_ge hε (by linarith), cornerPath_of_le hε (by linarith)]
  ring_nf

end Canon
