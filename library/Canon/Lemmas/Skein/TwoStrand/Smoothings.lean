/-
The smoothings of the two crossings of the pictures of two strands.
-/
import Canon.Lemmas.Skein.TwoStrand.PairStrips

/-!
# Smoothing the two crossings of a picture of two strands

The pictures `Skein.TwoStrand.pairSet e₁ e₂` of two strands crossing twice are, inside the boxes
of the two crossings, images of the standard crossing under the charts
`Skein.TwoStrand.crossChart`.  This file refills the two boxes with the standard smoothings and
identifies the four pictures which arise.

In the coordinates `(u, v, z) = (p 0, p 1, p 2)` the box of the crossing over `u = u₀` is the
diamond `|u - u₀| + |v| ≤ 5/8`, `|z| ≤ 5/2`, whichever way the chart turns.  The smoothing which
lets the strands stay on their sides is the pair of bands `||v| - corner (1/8) (u - u₀)| ≤ 1/16`
there, and the smoothing which turns them back is the pair of bands
`||u - u₀| - corner (1/8) v| ≤ 1/16`.

## Main results

* `Skein.TwoStrand.refill_pairSet`: refilling the two boxes of `pairSet e₁ e₂` with standard
  smoothings gives one of the four pictures `Skein.TwoStrand.smoothPair`.
* `Skein.TwoStrand.smoothPair_zero_zero`: the picture `smoothPair 0 0` is the through-going pair.
* `Skein.TwoStrand.smoothPair_one_one`: the picture `smoothPair 1 1` is the pair of turn-backs
  together with the rounded square loop.
* `Skein.TwoStrand.capPair_subset_standardBall`, `Skein.TwoStrand.disjoint_capPair_unitCube`:
  where the turn-backs lie.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace TwoStrand

open KauffmanSphere

/-! ### The charts of the crossings in coordinates -/

/-- The rounded absolute value at the scale of the charts of the crossings. -/
theorem smoothAbs_eight_mul (x : ℝ) : smoothAbs (8 * x) = 8 * corner (1 / 8) x := by
  unfold corner
  rw [show x / (1 / 8) = 8 * x by ring]
  ring

/-- A band of half-width `1/2` about a rounded corner, at the scale of the charts of the
crossings. -/
private theorem abs_abs_sub_smoothAbs_le_iff (x y : ℝ) :
    |(|8 * x|) - smoothAbs (8 * y)| ≤ 1 / 2 ↔ |(|x|) - corner (1 / 8) y| ≤ 1 / 16 := by
  rw [smoothAbs_eight_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  constructor <;> intro h <;> linarith

/-- A point lies in the image of a set under the chart of a crossing exactly if its preimage,
written out in coordinates, lies in the set. -/
theorem mem_image_crossChart_iff {u₀ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (S : Set (EuclideanSpace ℝ (Fin 3))) {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ crossChart u₀ σ '' S ↔
      (!₂[4 * (q 0 - u₀) - 4 * σ * q 1, 4 * σ * (q 0 - u₀) + 4 * q 1, q 2] :
        EuclideanSpace ℝ (Fin 3)) ∈ S := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    convert hp using 1
    ext k
    fin_cases k
    · show 4 * (u₀ + (p 0 + σ * p 1) / 8 - u₀) - 4 * σ * ((p 1 - σ * p 0) / 8) = p 0
      rcases hσ with rfl | rfl <;> ring
    · show 4 * σ * (u₀ + (p 0 + σ * p 1) / 8 - u₀) + 4 * ((p 1 - σ * p 0) / 8) = p 1
      rcases hσ with rfl | rfl <;> ring
    · rfl
  · intro h
    refine ⟨_, h, ?_⟩
    ext k
    fin_cases k
    · show u₀ + (4 * (q 0 - u₀) - 4 * σ * q 1 + σ * (4 * σ * (q 0 - u₀) + 4 * q 1)) / 8 = q 0
      rcases hσ with rfl | rfl <;> ring
    · show (4 * σ * (q 0 - u₀) + 4 * q 1 - σ * (4 * (q 0 - u₀) - 4 * σ * q 1)) / 8 = q 1
      rcases hσ with rfl | rfl <;> ring
    · rfl

/-- The box of a crossing is a diamond in the first two coordinates. -/
theorem mem_image_crossChart_crossBox {u₀ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ crossChart u₀ σ '' crossBox ↔ |q 0 - u₀| + |q 1| ≤ 5 / 8 ∧ |q 2| ≤ 5 / 2 := by
  rw [mem_image_crossChart_iff hσ]
  have e : (!₂[4 * (q 0 - u₀) - 4 * σ * q 1, 4 * σ * (q 0 - u₀) + 4 * q 1, q 2] :
      EuclideanSpace ℝ (Fin 3)) ∈ crossBox ↔
      |4 * (q 0 - u₀) - 4 * σ * q 1| ≤ 5 / 2 ∧ |4 * σ * (q 0 - u₀) + 4 * q 1| ≤ 5 / 2 ∧
        |q 2| ≤ 5 / 2 :=
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h k => by fin_cases k; exacts [h.1, h.2.1, h.2.2]⟩
  rw [e]
  have a1 := le_abs_self (q 0 - u₀)
  have a2 := neg_abs_le (q 0 - u₀)
  have a3 := le_abs_self (q 1)
  have a4 := neg_abs_le (q 1)
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, h2⟩
    have h0' := abs_le.1 h0
    have h1' := abs_le.1 h1
    rcases hσ with rfl | rfl <;> rcases abs_cases (q 0 - u₀) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
      rcases abs_cases (q 1) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1, e2] <;> linarith
  · rintro ⟨h, h2⟩
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, h2⟩ <;> rcases hσ with rfl | rfl <;> linarith

/-- The boxes of the crossings do not depend on the way the chart turns. -/
private theorem image_crossChart_crossBox (u₀ : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    crossChart u₀ σ '' crossBox = crossChart u₀ 1 '' crossBox := by
  ext q
  rw [mem_image_crossChart_crossBox hσ, mem_image_crossChart_crossBox (Or.inl rfl)]

/-- The part of a set in the box of a crossing, in coordinates. -/
theorem mem_image_crossChart_inter_crossBox {u₀ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (S : Set (EuclideanSpace ℝ (Fin 3))) {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ crossChart u₀ σ '' (S ∩ crossBox) ↔
      (!₂[4 * (q 0 - u₀) - 4 * σ * q 1, 4 * σ * (q 0 - u₀) + 4 * q 1, q 2] :
        EuclideanSpace ℝ (Fin 3)) ∈ S ∧ |q 0 - u₀| + |q 1| ≤ 5 / 8 ∧ |q 2| ≤ 5 / 2 := by
  rw [← mem_image_crossChart_crossBox hσ, mem_image_crossChart_iff hσ,
    mem_image_crossChart_iff hσ]
  exact Iff.rfl

/-- The smoothing which lets the strands stay on their sides, in the box of a crossing. -/
private def IsThrough (u₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  q 2 = 0 ∧ |q 0 - u₀| + |q 1| ≤ 5 / 8 ∧ |(|q 1|) - corner (1 / 8) (q 0 - u₀)| ≤ 1 / 16

/-- The smoothing which turns the strands back, in the box of a crossing. -/
private def IsTurn (u₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  q 2 = 0 ∧ |q 0 - u₀| + |q 1| ≤ 5 / 8 ∧ |(|q 0 - u₀|) - corner (1 / 8) (q 1)| ≤ 1 / 16

/-- Propositional bookkeeping: on the plane `c = 0` the bound on `|c|` of the box is
automatic. -/
private theorem and_box_iff {P : Prop} {a b c : ℝ} :
    (c = 0 ∧ P) ∧ a + b ≤ 5 / 8 ∧ |c| ≤ 5 / 2 ↔ c = 0 ∧ a + b ≤ 5 / 8 ∧ P :=
  ⟨fun h => ⟨h.1.1, h.2.1, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1, by rw [h.1]; norm_num⟩⟩

/-- In the chart of a crossing of sign `1`, the smoothing `0` is the smoothing which lets the
strands stay on their sides. -/
private theorem mem_image_one_zeroSmoothing {u₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ crossChart u₀ 1 '' (zeroSmoothing ∩ crossBox) ↔ IsThrough u₀ q := by
  rw [mem_image_crossChart_inter_crossBox (Or.inl rfl)]
  show (q 2 = 0 ∧ |(|4 * 1 * (q 0 - u₀) + 4 * q 1 - (4 * (q 0 - u₀) - 4 * 1 * q 1)|) -
    smoothAbs (4 * (q 0 - u₀) - 4 * 1 * q 1 + (4 * 1 * (q 0 - u₀) + 4 * q 1))| ≤ 1 / 2) ∧ _ ↔ _
  rw [show 4 * 1 * (q 0 - u₀) + 4 * q 1 - (4 * (q 0 - u₀) - 4 * 1 * q 1) = 8 * q 1 by ring,
    show 4 * (q 0 - u₀) - 4 * 1 * q 1 + (4 * 1 * (q 0 - u₀) + 4 * q 1) = 8 * (q 0 - u₀) by ring,
    abs_abs_sub_smoothAbs_le_iff]
  exact and_box_iff

/-- In the chart of a crossing of sign `1`, the smoothing `∞` is the smoothing which turns the
strands back. -/
private theorem mem_image_one_inftySmoothing {u₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ crossChart u₀ 1 '' (inftySmoothing ∩ crossBox) ↔ IsTurn u₀ q := by
  rw [mem_image_crossChart_inter_crossBox (Or.inl rfl)]
  show (q 2 = 0 ∧ |(|4 * (q 0 - u₀) - 4 * 1 * q 1 + (4 * 1 * (q 0 - u₀) + 4 * q 1)|) -
    smoothAbs (4 * 1 * (q 0 - u₀) + 4 * q 1 - (4 * (q 0 - u₀) - 4 * 1 * q 1))| ≤ 1 / 2) ∧ _ ↔ _
  rw [show 4 * 1 * (q 0 - u₀) + 4 * q 1 - (4 * (q 0 - u₀) - 4 * 1 * q 1) = 8 * q 1 by ring,
    show 4 * (q 0 - u₀) - 4 * 1 * q 1 + (4 * 1 * (q 0 - u₀) + 4 * q 1) = 8 * (q 0 - u₀) by ring,
    abs_abs_sub_smoothAbs_le_iff]
  exact and_box_iff

/-- In the chart of a crossing of sign `-1`, the smoothing `0` is the smoothing which turns the
strands back. -/
private theorem mem_image_neg_one_zeroSmoothing {u₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ crossChart u₀ (-1) '' (zeroSmoothing ∩ crossBox) ↔ IsTurn u₀ q := by
  rw [mem_image_crossChart_inter_crossBox (Or.inr rfl)]
  show (q 2 = 0 ∧ |(|4 * -1 * (q 0 - u₀) + 4 * q 1 - (4 * (q 0 - u₀) - 4 * -1 * q 1)|) -
    smoothAbs (4 * (q 0 - u₀) - 4 * -1 * q 1 + (4 * -1 * (q 0 - u₀) + 4 * q 1))| ≤ 1 / 2) ∧ _ ↔ _
  rw [show 4 * -1 * (q 0 - u₀) + 4 * q 1 - (4 * (q 0 - u₀) - 4 * -1 * q 1) =
      8 * -(q 0 - u₀) by ring,
    show 4 * (q 0 - u₀) - 4 * -1 * q 1 + (4 * -1 * (q 0 - u₀) + 4 * q 1) = 8 * q 1 by ring,
    abs_abs_sub_smoothAbs_le_iff, abs_neg]
  exact and_box_iff

/-- In the chart of a crossing of sign `-1`, the smoothing `∞` is the smoothing which lets the
strands stay on their sides. -/
private theorem mem_image_neg_one_inftySmoothing {u₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ crossChart u₀ (-1) '' (inftySmoothing ∩ crossBox) ↔ IsThrough u₀ q := by
  rw [mem_image_crossChart_inter_crossBox (Or.inr rfl)]
  show (q 2 = 0 ∧ |(|4 * (q 0 - u₀) - 4 * -1 * q 1 + (4 * -1 * (q 0 - u₀) + 4 * q 1)|) -
    smoothAbs (4 * -1 * (q 0 - u₀) + 4 * q 1 - (4 * (q 0 - u₀) - 4 * -1 * q 1))| ≤ 1 / 2) ∧ _ ↔ _
  rw [show 4 * -1 * (q 0 - u₀) + 4 * q 1 - (4 * (q 0 - u₀) - 4 * -1 * q 1) =
      8 * -(q 0 - u₀) by ring,
    show 4 * (q 0 - u₀) - 4 * -1 * q 1 + (4 * -1 * (q 0 - u₀) + 4 * q 1) = 8 * q 1 by ring,
    abs_abs_sub_smoothAbs_le_iff, corner_neg]
  exact and_box_iff

/-- Turning the chart of a crossing the other way exchanges the two smoothings. -/
private theorem image_crossChart_neg_one_smoothing (u₀ : ℝ) (i : Fin 2) :
    crossChart u₀ (-1) '' (![zeroSmoothing, inftySmoothing] i ∩ crossBox) =
      crossChart u₀ 1 '' (![zeroSmoothing, inftySmoothing] (1 - i) ∩ crossBox) := by
  ext q
  fin_cases i
  · show q ∈ crossChart u₀ (-1) '' (zeroSmoothing ∩ crossBox) ↔
      q ∈ crossChart u₀ 1 '' (inftySmoothing ∩ crossBox)
    rw [mem_image_neg_one_zeroSmoothing, mem_image_one_inftySmoothing]
  · show q ∈ crossChart u₀ (-1) '' (inftySmoothing ∩ crossBox) ↔
      q ∈ crossChart u₀ 1 '' (zeroSmoothing ∩ crossBox)
    rw [mem_image_neg_one_inftySmoothing, mem_image_one_zeroSmoothing]

/-! ### The pictures outside the boxes -/

/-- The strands of the pictures in coordinates. -/
private theorem mem_pairSet_iff {e₁ e₂ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ pairSet e₁ e₂ ↔ ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∃ u s : ℝ, |u| ≤ 3 ∧ |s| ≤ 1 ∧
      p 0 = u ∧ p 1 = ς * profile u + s / 16 ∧ p 2 = ς * height e₁ e₂ ς (u, s) := by
  have e : ∀ (ς : ℝ) (q : ℝ × ℝ), pairStrip e₁ e₂ 0 ς q =
      !₂[q.1, ς * profile q.1 + q.2 / 16, ς * height e₁ e₂ ς q] := fun ς q => by
    simp [pairStrip]
  constructor
  · rintro (⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩ | ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩)
    · exact ⟨1, Or.inl rfl, u, s, abs_le.2 hu, abs_le.2 hs, by rw [e]; rfl, by rw [e]; rfl,
        by rw [e]; rfl⟩
    · exact ⟨-1, Or.inr rfl, u, s, abs_le.2 hu, abs_le.2 hs, by rw [e]; rfl, by rw [e]; rfl,
        by rw [e]; rfl⟩
  · rintro ⟨ς, hς, u, s, hu, hs, h0, h1, h2⟩
    have hp : p = pairStrip e₁ e₂ 0 ς (u, s) := by
      rw [e]
      ext k
      fin_cases k
      exacts [h0, h1, h2]
    rcases hς with rfl | rfl
    · exact Or.inl ⟨(u, s), ⟨abs_le.1 hu, abs_le.1 hs⟩, hp.symm⟩
    · exact Or.inr ⟨(u, s), ⟨abs_le.1 hu, abs_le.1 hs⟩, hp.symm⟩

/-- The hills of the strands are at most `2` high. -/
private theorem abs_height_le {e₁ e₂ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    (ς : ℝ) (q : ℝ × ℝ) : |height e₁ e₂ ς q| ≤ 2 := by
  have n1 : 0 ≤ hill (8 * (q.1 + 1) - ς * q.2 / 4) := Real.smoothTransition.nonneg _
  have n2 : hill (8 * (q.1 + 1) - ς * q.2 / 4) ≤ 1 := Real.smoothTransition.le_one _
  have n3 : 0 ≤ hill (8 * (q.1 - 1) + ς * q.2 / 4) := Real.smoothTransition.nonneg _
  have n4 : hill (8 * (q.1 - 1) + ς * q.2 / 4) ≤ 1 := Real.smoothTransition.le_one _
  unfold height
  rw [abs_le]
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> constructor <;> linarith

/-- Away from the two crossings the strands lie in the plane `z = 0`. -/
private theorem height_eq_zero (e₁ e₂ : ℝ) {ς u s : ℝ} (hς : ς = 1 ∨ ς = -1) (hs : |s| ≤ 1)
    (hl : 5 / 32 ≤ |u + 1|) (hr : 5 / 32 ≤ |u - 1|) : height e₁ e₂ ς (u, s) = 0 := by
  have hs' := abs_le.1 hs
  have z : ∀ x : ℝ, 1 ≤ |x| → hill x = 0 := fun x hx => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have := abs_mul_abs_self x
    nlinarith [abs_nonneg x]
  have z1 : hill (8 * (u + 1) - ς * s / 4) = 0 := by
    refine z _ (le_abs.2 ?_)
    rcases le_abs.1 hl with h | h <;> rcases hς with rfl | rfl
    · left; linarith
    · left; linarith
    · right; linarith
    · right; linarith
  have z2 : hill (8 * (u - 1) + ς * s / 4) = 0 := by
    refine z _ (le_abs.2 ?_)
    rcases le_abs.1 hr with h | h <;> rcases hς with rfl | rfl
    · left; linarith
    · left; linarith
    · right; linarith
    · right; linarith
  show e₁ * hill (8 * (u + 1) - ς * s / 4) + e₂ * hill (8 * (u - 1) + ς * s / 4) = 0
  rw [z1, z2]
  ring

/-- A point of a band about one of the centre lines `v = ± profile u` which is in neither box
stays away from the two crossings. -/
private theorem le_abs_of_not_box {u v ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hv : |v - ς * profile u| ≤ 1 / 16) (hl : ¬|u + 1| + |v| ≤ 5 / 8)
    (hr : ¬|u - 1| + |v| ≤ 5 / 8) : 5 / 32 ≤ |u + 1| ∧ 5 / 32 ≤ |u - 1| := by
  have hv' := abs_le.1 hv
  constructor
  · by_contra hc
    have hu := abs_lt.1 (not_le.1 hc)
    have hp : profile u = -u - 1 := by
      rw [profile_eq_abs (by rw [abs_of_nonpos (by linarith)]; linarith)
        (by rw [abs_of_nonpos (by linarith)]; linarith), abs_of_nonpos (by linarith)]
    rw [hp] at hv'
    apply hl
    have : |v| ≤ |u + 1| + 1 / 16 := by
      rw [abs_le]
      rcases hς with rfl | rfl <;> rcases abs_cases (u + 1) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] <;>
        constructor <;> linarith
    linarith [not_le.1 hc]
  · by_contra hc
    have hu := abs_lt.1 (not_le.1 hc)
    have hp : profile u = u - 1 := by
      rw [profile_eq_abs (by rw [abs_of_nonneg (by linarith)]; linarith)
        (by rw [abs_of_nonneg (by linarith)]; linarith), abs_of_nonneg (by linarith)]
    rw [hp] at hv'
    apply hr
    have : |v| ≤ |u - 1| + 1 / 16 := by
      rw [abs_le]
      rcases hς with rfl | rfl <;> rcases abs_cases (u - 1) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] <;>
        constructor <;> linarith
    linarith [not_le.1 hc]

/-- Outside the boxes of the two crossings the pictures are the flat pair of bands. -/
private theorem pairSet_diff_boxes {e₁ e₂ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1) :
    pairSet e₁ e₂ \ (crossChart (-1) 1 '' crossBox ∪ crossChart 1 1 '' crossBox) =
      flatPair \ (crossChart (-1) 1 '' crossBox ∪ crossChart 1 1 '' crossBox) := by
  ext p
  simp only [mem_sdiff, mem_union, mem_image_crossChart_crossBox (Or.inl rfl), not_or,
    sub_neg_eq_add]
  refine and_congr_left fun hbox => ?_
  rw [mem_pairSet_iff]
  constructor
  · rintro ⟨ς, hς, u, s, hu, hs, h0, h1, h2⟩
    have hς' : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
    have hz : |p 2| ≤ 5 / 2 := by
      rw [h2, abs_mul, hς', one_mul]
      exact (abs_height_le h₁ h₂ ς (u, s)).trans (by norm_num)
    have hv : |p 1 - ς * profile u| ≤ 1 / 16 := by
      rw [h1, add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      linarith
    obtain ⟨n1, n2⟩ := le_abs_of_not_box hς hv (fun h => hbox.1 ⟨by rw [h0]; exact h, hz⟩)
      (fun h => hbox.2 ⟨by rw [h0]; exact h, hz⟩)
    refine ⟨by rw [h2, height_eq_zero e₁ e₂ hς hs n1 n2, mul_zero], by rw [h0]; exact hu, ?_⟩
    rw [h0]
    rcases hς with rfl | rfl
    · exact Or.inl (by rwa [one_mul] at hv)
    · exact Or.inr (by rwa [neg_one_mul, sub_neg_eq_add] at hv)
  · rintro ⟨h2, h0, hf⟩
    have key : ∀ ς : ℝ, (ς = 1 ∨ ς = -1) → |p 1 - ς * profile (p 0)| ≤ 1 / 16 →
        ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∃ u s : ℝ, |u| ≤ 3 ∧ |s| ≤ 1 ∧
          p 0 = u ∧ p 1 = ς * profile u + s / 16 ∧ p 2 = ς * height e₁ e₂ ς (u, s) := by
      intro ς hς hv
      have hs : |16 * (p 1 - ς * profile (p 0))| ≤ 1 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        linarith
      have hz : |p 2| ≤ 5 / 2 := by rw [h2]; norm_num
      obtain ⟨n1, n2⟩ := le_abs_of_not_box hς hv (fun h => hbox.1 ⟨h, hz⟩)
        (fun h => hbox.2 ⟨h, hz⟩)
      refine ⟨ς, hς, p 0, 16 * (p 1 - ς * profile (p 0)), h0, hs, rfl, by ring, ?_⟩
      rw [h2, height_eq_zero e₁ e₂ hς hs n1 n2, mul_zero]
    rcases hf with hf | hf
    · exact key 1 (Or.inl rfl) (by rwa [one_mul])
    · exact key (-1) (Or.inr rfl) (by rwa [neg_one_mul, sub_neg_eq_add])

/-- Refilling the boxes of the two crossings of a picture with smoothings gives one of the four
pictures `smoothPair`. -/
theorem refill_pairSet {e₁ e₂ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    (i j : Fin 2) :
    (pairSet e₁ e₂ \ (crossChart (-1) e₁ '' crossBox ∪ crossChart 1 (-e₂) '' crossBox)) ∪
        crossChart (-1) e₁ '' (![zeroSmoothing, inftySmoothing] i ∩ crossBox) ∪
        crossChart 1 (-e₂) '' (![zeroSmoothing, inftySmoothing] j ∩ crossBox) =
      smoothPair (if e₁ = 1 then i else 1 - i) (if e₂ = 1 then 1 - j else j) := by
  have hb₁ : crossChart (-1) e₁ '' crossBox = crossChart (-1) 1 '' crossBox :=
    image_crossChart_crossBox _ h₁
  have hb₂ : crossChart 1 (-e₂) '' crossBox = crossChart 1 1 '' crossBox :=
    image_crossChart_crossBox _ (by rcases h₂ with rfl | rfl <;> simp)
  have hs₁ : crossChart (-1) e₁ '' (![zeroSmoothing, inftySmoothing] i ∩ crossBox) =
      crossChart (-1) 1 ''
        (![zeroSmoothing, inftySmoothing] (if e₁ = 1 then i else 1 - i) ∩ crossBox) := by
    rcases h₁ with rfl | rfl
    · rw [if_pos rfl]
    · rw [if_neg (by norm_num), image_crossChart_neg_one_smoothing]
  have hs₂ : crossChart 1 (-e₂) '' (![zeroSmoothing, inftySmoothing] j ∩ crossBox) =
      crossChart 1 1 ''
        (![zeroSmoothing, inftySmoothing] (if e₂ = 1 then 1 - j else j) ∩ crossBox) := by
    rcases h₂ with rfl | rfl
    · rw [if_pos rfl, image_crossChart_neg_one_smoothing]
    · rw [if_neg (by norm_num), neg_neg]
  rw [hb₁, hb₂, hs₁, hs₂, pairSet_diff_boxes h₁ h₂]
  rfl

/-! ### Both crossings smoothed so that the strands stay on their sides -/

/-- Outside the boxes the flat pair of bands runs along the through-going strands. -/
private theorem through_of_flat {u v : ℝ}
    (hf : |v - profile u| ≤ 1 / 16 ∨ |v + profile u| ≤ 1 / 16) (hl : ¬|u + 1| + |v| ≤ 5 / 8)
    (hr : ¬|u - 1| + |v| ≤ 5 / 8) : |(|v|) - throughProfile u| ≤ 1 / 16 := by
  rcases le_or_gt |u| (13 / 16) with hA | hA
  · rw [throughProfile_of_abs_le hA]
    rw [profile_of_abs_le (by linarith)] at hf
    have c1 := corner_le (l := 1 / 8) (by norm_num) u
    rcases hf with hf | hf
    · have hf' := abs_le.1 hf
      rw [abs_of_nonpos (by linarith : v ≤ 0), abs_le]
      constructor <;> linarith
    · have hf' := abs_le.1 hf
      rw [abs_of_nonneg (by linarith : 0 ≤ v), abs_le]
      constructor <;> linarith
  rcases lt_or_ge |u| (19 / 16) with hB | hB
  · exfalso
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu] at hA hB
      have hp : profile u = u - 1 := by
        rw [profile_eq_abs (by rw [abs_of_nonneg hu]; linarith)
          (by rw [abs_of_nonneg hu]; linarith), abs_of_nonneg hu]
      rw [hp] at hf
      apply hr
      have h1 : |u - 1| ≤ 3 / 16 := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : |v| ≤ 1 / 4 := by
        rcases hf with hf | hf
        · have hf' := abs_le.1 hf
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · have hf' := abs_le.1 hf
          exact abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    · rw [abs_of_nonpos hu] at hA hB
      have hp : profile u = -u - 1 := by
        rw [profile_eq_abs (by rw [abs_of_nonpos hu]; linarith)
          (by rw [abs_of_nonpos hu]; linarith), abs_of_nonpos hu]
      rw [hp] at hf
      apply hl
      have h1 : |u + 1| ≤ 3 / 16 := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : |v| ≤ 1 / 4 := by
        rcases hf with hf | hf
        · have hf' := abs_le.1 hf
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · have hf' := abs_le.1 hf
          exact abs_le.2 ⟨by linarith, by linarith⟩
      linarith
  · rw [throughProfile_of_le_abs hB]
    have hp : 3 / 16 ≤ profile u := by
      rcases le_total |u| (29 / 16) with h | h
      · rw [profile_eq_abs (by linarith) h]
        linarith
      · have := (profile_mem_of_le_abs h).1
        linarith
    rcases hf with hf | hf
    · have hf' := abs_le.1 hf
      rw [abs_of_nonneg (by linarith : 0 ≤ v), abs_le]
      constructor <;> linarith
    · have hf' := abs_le.1 hf
      rw [abs_of_nonpos (by linarith : v ≤ 0), abs_le]
      constructor <;> linarith

/-- Outside the boxes the through-going strands run along the flat pair of bands. -/
private theorem flat_of_through {u v : ℝ} (ht : |(|v|) - throughProfile u| ≤ 1 / 16)
    (hl : ¬|u + 1| + |v| ≤ 5 / 8) (hr : ¬|u - 1| + |v| ≤ 5 / 8) :
    |v - profile u| ≤ 1 / 16 ∨ |v + profile u| ≤ 1 / 16 := by
  rcases le_or_gt |u| (13 / 16) with hA | hA
  · rw [throughProfile_of_abs_le hA] at ht
    rw [profile_of_abs_le (by linarith)]
    have ht' := abs_le.1 ht
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv] at ht'
      exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)
    · rw [abs_of_nonpos hv] at ht'
      exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
  rcases lt_or_ge |u| (19 / 16) with hB | hB
  · exfalso
    have ht' := abs_le.1 ht
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu] at hA hB
      have h1 : |u - 1| ≤ 3 / 16 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [throughProfile_near_one (by linarith)] at ht'
      have c1 := corner_le (l := 1 / 8) (by norm_num) (u - 1)
      apply hr
      linarith
    · rw [abs_of_nonpos hu] at hA hB
      have h1 : |u + 1| ≤ 3 / 16 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [throughProfile_near_neg_one (by linarith)] at ht'
      have c1 := corner_le (l := 1 / 8) (by norm_num) (u + 1)
      apply hl
      linarith
  · rw [throughProfile_of_le_abs hB] at ht
    have ht' := abs_le.1 ht
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv] at ht'
      exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
    · rw [abs_of_nonpos hv] at ht'
      exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)

/-- Smoothing both crossings so that the strands stay on their sides gives the through-going
pair. -/
theorem smoothPair_zero_zero : smoothPair 0 0 = throughPair := by
  ext p
  show p ∈ (flatPair \ (crossChart (-1) 1 '' crossBox ∪ crossChart 1 1 '' crossBox)) ∪
    crossChart (-1) 1 '' (zeroSmoothing ∩ crossBox) ∪
    crossChart 1 1 '' (zeroSmoothing ∩ crossBox) ↔ p ∈ throughPair
  simp only [mem_union, mem_sdiff, mem_image_crossChart_crossBox (Or.inl rfl),
    mem_image_one_zeroSmoothing, IsThrough, not_or, sub_neg_eq_add]
  have hz : p 2 = 0 → |p 2| ≤ 5 / 2 := fun h => by rw [h]; norm_num
  constructor
  · rintro ((⟨⟨h2, h0, hf⟩, hnl, hnr⟩ | ⟨h2, hb, ht⟩) | ⟨h2, hb, ht⟩)
    · exact ⟨h2, h0, through_of_flat hf (fun h => hnl ⟨h, hz h2⟩) (fun h => hnr ⟨h, hz h2⟩)⟩
    · have hu : |p 0 + 1| ≤ 13 / 16 := by linarith [abs_nonneg (p 1)]
      have hu' := abs_le.1 hu
      exact ⟨h2, abs_le.2 ⟨by linarith, by linarith⟩, by rwa [throughProfile_near_neg_one hu]⟩
    · have hu : |p 0 - 1| ≤ 13 / 16 := by linarith [abs_nonneg (p 1)]
      have hu' := abs_le.1 hu
      exact ⟨h2, abs_le.2 ⟨by linarith, by linarith⟩, by rwa [throughProfile_near_one hu]⟩
  · rintro ⟨h2, h0, ht⟩
    by_cases hbl : |p 0 + 1| + |p 1| ≤ 5 / 8
    · refine Or.inl (Or.inr ⟨h2, hbl, ?_⟩)
      rwa [throughProfile_near_neg_one (by linarith [abs_nonneg (p 1)])] at ht
    by_cases hbr : |p 0 - 1| + |p 1| ≤ 5 / 8
    · refine Or.inr ⟨h2, hbr, ?_⟩
      rwa [throughProfile_near_one (by linarith [abs_nonneg (p 1)])] at ht
    · exact Or.inl (Or.inl ⟨⟨h2, h0, flat_of_through ht hbl hbr⟩, fun h => hbl h.1,
        fun h => hbr h.1⟩)

/-! ### Both crossings smoothed so that the strands turn back -/

/-- The profile of a point of the flat pair of bands outside the boxes: either on the side of a
turn-back, or in the middle, on the rounded square. -/
private theorem turn_or_loop_of_flat {u v : ℝ}
    (hf : |v - profile u| ≤ 1 / 16 ∨ |v + profile u| ≤ 1 / 16) (hl : ¬|u + 1| + |v| ≤ 5 / 8)
    (hr : ¬|u - 1| + |v| ≤ 5 / 8) :
    (1 ≤ |u| ∧ |profile u - corner (1 / 8) v| ≤ 1 / 16) ∨
      |corner (1 / 8) u + corner (1 / 8) v - 1| ≤ 1 / 16 := by
  have hv : |(|v|) - (|profile u|)| ≤ 1 / 16 := by
    rcases hf with hf | hf
    · exact (abs_abs_sub_abs_le_abs_sub _ _).trans hf
    · have := abs_abs_sub_abs_le_abs_sub v (-profile u)
      rw [abs_neg, sub_neg_eq_add] at this
      exact this.trans hf
  have hv' := abs_le.1 hv
  have c1 := corner_le (l := 1 / 8) (by norm_num) u
  -- the point is at least `3/16` away from the axis `v = 0`
  have hv3 : 3 / 16 ≤ |v| := by
    by_contra hc
    have hc' := not_le.1 hc
    rcases le_total |u| (29 / 16) with h | h
    · rcases lt_or_ge |u| (3 / 16) with h3 | h3
      · rw [profile_of_abs_le h, abs_of_nonpos (by linarith : corner (1 / 8) u - 1 ≤ 0)] at hv'
        linarith
      · rw [profile_eq_abs h3 h] at hv'
        rcases le_total 0 u with hu | hu
        · rw [abs_of_nonneg hu] at hv' h3 h
          apply hr
          linarith
        · rw [abs_of_nonpos hu] at hv' h3 h
          apply hl
          rw [show u + 1 = -(-u - 1) by ring, abs_neg]
          linarith
    · have := (profile_mem_of_le_abs h).1
      rw [abs_of_nonneg (by linarith : 0 ≤ profile u)] at hv'
      linarith
  rw [corner_eq_abs (by norm_num) (U := v) (by linarith)]
  rcases le_or_gt 1 |u| with h1 | h1
  · refine Or.inl ⟨h1, ?_⟩
    have hp : 0 ≤ profile u := by
      rcases le_total |u| (29 / 16) with h | h
      · rw [profile_eq_abs (by linarith) h]
        linarith
      · have := (profile_mem_of_le_abs h).1
        linarith
    rw [abs_of_nonneg hp] at hv'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine Or.inr ?_
    have hp : profile u = corner (1 / 8) u - 1 := profile_of_abs_le (by linarith)
    have hc : corner (1 / 8) u ≤ 1 := by
      rcases lt_or_ge |u| (3 / 16) with h3 | h3
      · linarith
      · rw [corner_eq_abs (by norm_num) (by linarith)]
        exact h1.le
    rw [hp, abs_of_nonpos (by linarith : corner (1 / 8) u - 1 ≤ 0)] at hv'
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- In the box of the crossing over `u = 1` the turned-back strands are a turn-back for `1 ≤ u`
and a part of the rounded square for `u ≤ 1`. -/
private theorem turn_or_loop_of_turn_one {u v : ℝ} (hb : |u - 1| + |v| ≤ 5 / 8)
    (hc : |(|u - 1|) - corner (1 / 8) v| ≤ 1 / 16) :
    (1 ≤ |u| ∧ |u| ≤ 3 ∧ |profile u - corner (1 / 8) v| ≤ 1 / 16) ∨
      |corner (1 / 8) u + corner (1 / 8) v - 1| ≤ 1 / 16 := by
  have hu := abs_le.1 (by linarith [abs_nonneg v] : |u - 1| ≤ 5 / 8)
  have hu0 : |u| = u := abs_of_nonneg (by linarith)
  have hp : profile u = u - 1 := by
    rw [profile_eq_abs (by rw [hu0]; linarith) (by rw [hu0]; linarith), hu0]
  rcases le_total 1 u with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ u - 1)] at hc
    exact Or.inl ⟨by rw [hu0]; exact h, by rw [hu0]; linarith, by rw [hp]; exact hc⟩
  · rw [abs_of_nonpos (by linarith : u - 1 ≤ 0)] at hc
    have hc' := abs_le.1 hc
    refine Or.inr ?_
    rw [corner_eq_abs (by norm_num) (U := u) (by rw [hu0]; linarith), hu0]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- In the box of the crossing over `u = -1` the turned-back strands are a turn-back for
`u ≤ -1` and a part of the rounded square for `-1 ≤ u`. -/
private theorem turn_or_loop_of_turn_neg_one {u v : ℝ} (hb : |u + 1| + |v| ≤ 5 / 8)
    (hc : |(|u + 1|) - corner (1 / 8) v| ≤ 1 / 16) :
    (1 ≤ |u| ∧ |u| ≤ 3 ∧ |profile u - corner (1 / 8) v| ≤ 1 / 16) ∨
      |corner (1 / 8) u + corner (1 / 8) v - 1| ≤ 1 / 16 := by
  have e : |(-u) - 1| = |u + 1| := by rw [show -u - 1 = -(u + 1) by ring, abs_neg]
  have h := turn_or_loop_of_turn_one (u := -u) (v := v) (by rw [e]; exact hb)
    (by rw [e]; exact hc)
  rwa [abs_neg, profile_neg, corner_neg] at h

/-- A point of a turn-back outside the boxes lies on the flat pair of bands. -/
private theorem flat_of_turn {u v : ℝ} (h1 : 1 ≤ |u|)
    (hc : |profile u - corner (1 / 8) v| ≤ 1 / 16) (hl : ¬|u + 1| + |v| ≤ 5 / 8)
    (hr : ¬|u - 1| + |v| ≤ 5 / 8) : |v - profile u| ≤ 1 / 16 ∨ |v + profile u| ≤ 1 / 16 := by
  have hc' := abs_le.1 hc
  have c1 := corner_le (l := 1 / 8) (by norm_num) v
  have hv3 : 3 / 16 ≤ |v| := by
    by_contra hv
    have hv' := not_le.1 hv
    rcases le_total |u| (29 / 16) with h | h
    · rw [profile_eq_abs (by linarith) h] at hc'
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu] at hc' h1
        apply hr
        rw [abs_of_nonneg (by linarith : 0 ≤ u - 1)]
        linarith
      · rw [abs_of_nonpos hu] at hc' h1
        apply hl
        rw [abs_of_nonpos (by linarith : u + 1 ≤ 0)]
        linarith
    · have := (profile_mem_of_le_abs h).1
      linarith
  rw [corner_eq_abs (by norm_num) (U := v) (by linarith)] at hc'
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv] at hc'
    exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
  · rw [abs_of_nonpos hv] at hc'
    exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)

/-- A point of a turn-back in the box of the crossing over `u = 1` lies on the turned-back
strands there. -/
private theorem turn_one_of_turn {u v : ℝ} (h1 : 1 ≤ |u|)
    (hc : |profile u - corner (1 / 8) v| ≤ 1 / 16) (hb : |u - 1| + |v| ≤ 5 / 8) :
    |(|u - 1|) - corner (1 / 8) v| ≤ 1 / 16 := by
  have hu := abs_le.1 (by linarith [abs_nonneg v] : |u - 1| ≤ 5 / 8)
  have hu0 : |u| = u := abs_of_nonneg (by linarith)
  rw [hu0] at h1
  rw [profile_eq_abs (by rw [hu0]; linarith) (by rw [hu0]; linarith), hu0] at hc
  rwa [abs_of_nonneg (by linarith : 0 ≤ u - 1)]

/-- A point of a turn-back in the box of the crossing over `u = -1` lies on the turned-back
strands there. -/
private theorem turn_neg_one_of_turn {u v : ℝ} (h1 : 1 ≤ |u|)
    (hc : |profile u - corner (1 / 8) v| ≤ 1 / 16) (hb : |u + 1| + |v| ≤ 5 / 8) :
    |(|u + 1|) - corner (1 / 8) v| ≤ 1 / 16 := by
  have e : |(-u) - 1| = |u + 1| := by rw [show -u - 1 = -(u + 1) by ring, abs_neg]
  have h := turn_one_of_turn (u := -u) (v := v) (by rwa [abs_neg])
    (by rwa [profile_neg]) (by rw [e]; exact hb)
  rwa [e] at h

/-- The rounded square lies in the open unit cube. -/
private theorem abs_lt_one_of_loop {u v : ℝ}
    (h : |corner (1 / 8) u + corner (1 / 8) v - 1| ≤ 1 / 16) : |u| ≤ 15 / 16 := by
  have h' := abs_le.1 h
  have c1 := abs_le_corner (l := 1 / 8) (by norm_num) u
  have c2 := le_corner (l := 1 / 8) (by norm_num) v
  linarith

/-- A point of the rounded square outside the boxes lies on the flat pair of bands. -/
private theorem flat_of_loop {u v : ℝ} (h : |corner (1 / 8) u + corner (1 / 8) v - 1| ≤ 1 / 16)
    (hl : ¬|u + 1| + |v| ≤ 5 / 8) (hr : ¬|u - 1| + |v| ≤ 5 / 8) :
    |v - profile u| ≤ 1 / 16 ∨ |v + profile u| ≤ 1 / 16 := by
  have hu := abs_lt_one_of_loop h
  have h' := abs_le.1 h
  have c1 := corner_le (l := 1 / 8) (by norm_num) v
  have c2 := corner_le (l := 1 / 8) (by norm_num) u
  have hv3 : 3 / 16 ≤ |v| := by
    by_contra hv
    have hv' := not_le.1 hv
    have h3 : 3 / 16 ≤ |u| := by
      by_contra h3
      linarith [not_le.1 h3]
    rw [corner_eq_abs (by norm_num) (U := u) (by linarith)] at h'
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at h' hu
      apply hr
      rw [abs_of_nonpos (by linarith : u - 1 ≤ 0)]
      linarith
    · rw [abs_of_nonpos hu0] at h' hu
      apply hl
      rw [abs_of_nonneg (by linarith : 0 ≤ u + 1)]
      linarith
  rw [corner_eq_abs (by norm_num) (U := v) (by linarith)] at h'
  rw [profile_of_abs_le (by linarith)]
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv] at h'
    exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)
  · rw [abs_of_nonpos hv] at h'
    exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)

/-- A point of the rounded square in the box of the crossing over `u = 1` lies on the
turned-back strands there. -/
private theorem turn_one_of_loop {u v : ℝ} (h : |corner (1 / 8) u + corner (1 / 8) v - 1| ≤ 1 / 16)
    (hb : |u - 1| + |v| ≤ 5 / 8) : |(|u - 1|) - corner (1 / 8) v| ≤ 1 / 16 := by
  have hu1 := abs_lt_one_of_loop h
  have hu := abs_le.1 (by linarith [abs_nonneg v] : |u - 1| ≤ 5 / 8)
  have hu0 : |u| = u := abs_of_nonneg (by linarith)
  rw [hu0] at hu1
  rw [corner_eq_abs (by norm_num) (U := u) (by rw [hu0]; linarith), hu0] at h
  have h' := abs_le.1 h
  rw [abs_of_nonpos (by linarith : u - 1 ≤ 0)]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A point of the rounded square in the box of the crossing over `u = -1` lies on the
turned-back strands there. -/
private theorem turn_neg_one_of_loop {u v : ℝ}
    (h : |corner (1 / 8) u + corner (1 / 8) v - 1| ≤ 1 / 16) (hb : |u + 1| + |v| ≤ 5 / 8) :
    |(|u + 1|) - corner (1 / 8) v| ≤ 1 / 16 := by
  have e : |(-u) - 1| = |u + 1| := by rw [show -u - 1 = -(u + 1) by ring, abs_neg]
  have h' := turn_one_of_loop (u := -u) (v := v) (by rwa [corner_neg]) (by rw [e]; exact hb)
  rwa [e] at h'

/-- Smoothing both crossings so that the strands turn back gives the two turn-backs and a
rounded square loop between them. -/
theorem smoothPair_one_one : smoothPair 1 1 = capPair ∪ diamondLoop := by
  ext p
  show p ∈ (flatPair \ (crossChart (-1) 1 '' crossBox ∪ crossChart 1 1 '' crossBox)) ∪
    crossChart (-1) 1 '' (inftySmoothing ∩ crossBox) ∪
    crossChart 1 1 '' (inftySmoothing ∩ crossBox) ↔ p ∈ capPair ∪ diamondLoop
  simp only [mem_union, mem_sdiff, mem_image_crossChart_crossBox (Or.inl rfl),
    mem_image_one_inftySmoothing, IsTurn, not_or, sub_neg_eq_add]
  have hz : p 2 = 0 → |p 2| ≤ 5 / 2 := fun h => by rw [h]; norm_num
  constructor
  · rintro ((⟨⟨h2, h0, hf⟩, hnl, hnr⟩ | ⟨h2, hb, ht⟩) | ⟨h2, hb, ht⟩)
    · rcases turn_or_loop_of_flat hf (fun h => hnl ⟨h, hz h2⟩) (fun h => hnr ⟨h, hz h2⟩) with
        ⟨h1, hc⟩ | hc
      · exact Or.inl ⟨h2, h1, h0, hc⟩
      · exact Or.inr ⟨h2, hc⟩
    · rcases turn_or_loop_of_turn_neg_one hb ht with ⟨h1, h0, hc⟩ | hc
      · exact Or.inl ⟨h2, h1, h0, hc⟩
      · exact Or.inr ⟨h2, hc⟩
    · rcases turn_or_loop_of_turn_one hb ht with ⟨h1, h0, hc⟩ | hc
      · exact Or.inl ⟨h2, h1, h0, hc⟩
      · exact Or.inr ⟨h2, hc⟩
  · rintro (⟨h2, h1, h0, hc⟩ | ⟨h2, hc⟩)
    · by_cases hbl : |p 0 + 1| + |p 1| ≤ 5 / 8
      · exact Or.inl (Or.inr ⟨h2, hbl, turn_neg_one_of_turn h1 hc hbl⟩)
      by_cases hbr : |p 0 - 1| + |p 1| ≤ 5 / 8
      · exact Or.inr ⟨h2, hbr, turn_one_of_turn h1 hc hbr⟩
      · exact Or.inl (Or.inl ⟨⟨h2, h0, flat_of_turn h1 hc hbl hbr⟩, fun h => hbl h.1,
          fun h => hbr h.1⟩)
    · by_cases hbl : |p 0 + 1| + |p 1| ≤ 5 / 8
      · exact Or.inl (Or.inr ⟨h2, hbl, turn_neg_one_of_loop hc hbl⟩)
      by_cases hbr : |p 0 - 1| + |p 1| ≤ 5 / 8
      · exact Or.inr ⟨h2, hbr, turn_one_of_loop hc hbr⟩
      · have hu := abs_lt_one_of_loop hc
        exact Or.inl (Or.inl ⟨⟨h2, by linarith, flat_of_loop hc hbl hbr⟩, fun h => hbl h.1,
          fun h => hbr h.1⟩)

/-! ### Where the turn-backs lie -/

/-- The turn-backs lie in the standard ball. -/
theorem capPair_subset_standardBall : capPair ⊆ standardBall := by
  rintro p ⟨h2, -, h0, hc⟩
  have hc' := abs_le.1 hc
  have hm := profile_mem (p 0)
  have c1 := abs_le_corner (l := 1 / 8) (by norm_num) (p 1)
  intro k
  fin_cases k
  · exact h0
  · show |p 1| ≤ 3
    linarith
  · show |p 2| ≤ 3
    rw [h2]
    norm_num

/-- The turn-backs miss the open unit cube. -/
theorem disjoint_capPair_unitCube :
    Disjoint capPair {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 1} :=
  disjoint_left.2 fun _ hp hq => absurd (hq 0) (not_lt.2 hp.2.1)

end TwoStrand

end Skein
