/-
The strands of the `0`-smoothing of the corner model sweep out its picture.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcImage
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerPicture
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrands

/-!
# The strands of the `0`-smoothing of the corner model sweep out its picture

The two strands of the `0`-smoothing of the new crossing of the corner model
(`Canon.Lemmas.Skein.ChebyshevFrobenius.CurlModel`) are glued from pieces of the finger, of the
sag and of the bands of the smoothings.  Over its window each strand sweeps out the union of the
windows of its pieces, and together the two strands, with the clocks of their cells, sweep out
the picture of the `0`-smoothing in the standard ball
(`Canon.Lemmas.Skein.ChebyshevFrobenius.CornerPicture`).

## Main statements

* `Skein.KCF.image_cornerZeroOne`, `Skein.KCF.image_cornerZeroTwo`: the sets swept out by the
  two strands of the `0`-smoothing.
* `Skein.KCF.cornerSmoothing_zeroSmoothing_eq_curlStrands`: the picture of the `0`-smoothing in
  the standard ball is the union of its two strands.
-/

open Set

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-- Two adjacent windows of the plane of the parameters make one window. -/
private theorem Icc_prod_union_Icc_prod {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (I : Set ℝ) :
    Icc a b ×ˢ I ∪ Icc b c ×ˢ I = Icc a c ×ˢ I := by
  rw [← union_prod, Icc_union_Icc_eq_Icc hab hbc]

/-- A transverse parameter of a window lies well inside the width of the glue. -/
private theorem abs_lt_two_of_mem_Icc {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : |s| < 2 := by
  rw [abs_lt]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-! ### The first strand of the `0`-smoothing -/

/-- **The set swept out by the first strand of the `0`-smoothing of the corner model**: the
western stub and the first half of the finger, the corner in the chart of the new crossing, and
the first half of the sag with the southern stub, run through backwards. -/
theorem image_cornerZeroOne :
    cornerZeroOne '' (Icc (-(63 / 4) : ℝ) (63 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      cornerFinger '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) ∪
        cornerCross '' (smoothingStrip (axis 1) (axis 2) ''
          (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) ∪
        cornerSag '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) := by
  have h0 : cornerZeroOne '' (Icc (-(63 / 4) : ℝ) (-(11 / 4)) ×ˢ Icc (-1 : ℝ) 1) =
      cornerFinger '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) := by
    refine image_window_of_piece (e := 1) (f := fun m => (m - 1 / 4) / 4)
      (g := fun τ => 4 * τ + 1 / 4)
      (Or.inl rfl) (fun m hm s hs => ?_) (fun m hm => ?_) (fun τ hτ => ?_)
    · rw [one_mul]
      exact cornerZeroOne_eq_finger (q := (m, s)) (abs_lt_two_of_mem_Icc hs)
        (by linarith [hm.2])
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by ring⟩
  have h1 : cornerZeroOne '' (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      cornerCross '' (smoothingStrip (axis 1) (axis 2) ''
        (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [image_image]
    refine image_congr ?_
    rintro ⟨m, s⟩ ⟨hm, hs⟩
    exact cornerZeroOne_eq_cross (q := (m, s)) (abs_lt_two_of_mem_Icc hs)
      (by linarith [hm.1]) (by linarith [hm.2])
  have h2 : cornerZeroOne '' (Icc (11 / 4 : ℝ) (63 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      cornerSag '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) := by
    refine image_window_of_piece (e := -1) (f := fun m => -(m + 1 / 4) / 4)
      (g := fun τ => -(4 * τ) - 1 / 4)
      (Or.inr rfl) (fun m hm s hs => ?_) (fun m hm => ?_) (fun τ hτ => ?_)
    · rw [neg_one_mul]
      exact cornerZeroOne_eq_sag (q := (m, s)) (abs_lt_two_of_mem_Icc hs)
        (by linarith [hm.1])
    · exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
    · exact ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by ring⟩
  rw [← Icc_prod_union_Icc_prod (b := 11 / 4) (by norm_num) (by norm_num),
    ← Icc_prod_union_Icc_prod (b := -(11 / 4)) (c := 11 / 4) (by norm_num) (by norm_num),
    image_union, image_union, h0, h1, h2]

/-! ### The second strand of the `0`-smoothing -/

/-- **The set swept out by the second strand of the `0`-smoothing of the corner model**: the
band of the flat cross from the eastern to the southern arm, the second half of the sag run
through backwards, the corner in the chart of the new crossing, the second half of the finger,
and the band of the flat cross from the western to the northern arm. -/
theorem image_cornerZeroTwo :
    cornerZeroTwo '' (Icc (-(1695 / 4) : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      (cornerSag '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          smoothingStrip (axis 3) (axis 0) '' (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) ∪
        cornerCross '' (smoothingStrip (axis 0) (axis 3) ''
          (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) ∪
        (cornerFinger '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          smoothingStrip (axis 2) (axis 1) '' (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) := by
  have h0 : cornerZeroTwo '' (Icc (-(1695 / 4) : ℝ) (-(47 / 4)) ×ˢ Icc (-1 : ℝ) 1) =
      smoothingStrip (axis 3) (axis 0) '' (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1) := by
    rw [← image_smoothingStrip_Icc_comm (d := 3) (d' := 0) (Or.inl rfl) (by norm_num)
      (by norm_num), neg_neg]
    refine image_window_of_piece (e := 1) (f := fun m => (m + 815 / 4) / 80)
      (g := fun τ => 80 * τ - 815 / 4)
      (Or.inl rfl) (fun m hm s hs => ?_) (fun m hm => ?_) (fun τ hτ => ?_)
    · rw [one_mul]
      exact cornerZeroTwo_eq_east (q := (m, s)) (abs_lt_two_of_mem_Icc hs)
        (by linarith [hm.2])
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by ring⟩
  have h1 : cornerZeroTwo '' (Icc (-(47 / 4) : ℝ) (-(11 / 4)) ×ˢ Icc (-1 : ℝ) 1) =
      cornerSag '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    refine image_window_of_piece (e := -1) (f := fun m => (1 / 4 - m) / 4)
      (g := fun τ => 1 / 4 - 4 * τ)
      (Or.inr rfl) (fun m hm s hs => ?_) (fun m hm => ?_) (fun τ hτ => ?_)
    · rw [neg_one_mul]
      exact cornerZeroTwo_eq_sag (q := (m, s)) (abs_lt_two_of_mem_Icc hs)
        (by linarith [hm.1]) (by linarith [hm.2])
    · exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
    · exact ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by ring⟩
  have h2 : cornerZeroTwo '' (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      cornerCross '' (smoothingStrip (axis 0) (axis 3) ''
        (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [image_image]
    refine image_congr ?_
    rintro ⟨m, s⟩ ⟨hm, hs⟩
    exact cornerZeroTwo_eq_cross (q := (m, s)) (abs_lt_two_of_mem_Icc hs)
      (by linarith [hm.1]) (by linarith [hm.2])
  have h3 : cornerZeroTwo '' (Icc (11 / 4 : ℝ) (47 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      cornerFinger '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    refine image_window_of_piece (e := 1) (f := fun m => (m + 1 / 4) / 4)
      (g := fun τ => 4 * τ - 1 / 4)
      (Or.inl rfl) (fun m hm s hs => ?_) (fun m hm => ?_) (fun τ hτ => ?_)
    · rw [one_mul]
      exact cornerZeroTwo_eq_finger (q := (m, s)) (abs_lt_two_of_mem_Icc hs)
        (by linarith [hm.1]) (by linarith [hm.2])
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by ring⟩
  have h4 : cornerZeroTwo '' (Icc (47 / 4 : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      smoothingStrip (axis 2) (axis 1) '' (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1) := by
    refine image_window_of_piece (e := 1) (f := fun m => (m - 815 / 4) / 80)
      (g := fun τ => 80 * τ + 815 / 4)
      (Or.inl rfl) (fun m hm s hs => ?_) (fun m hm => ?_) (fun τ hτ => ?_)
    · rw [one_mul]
      exact cornerZeroTwo_eq_north (q := (m, s)) (abs_lt_two_of_mem_Icc hs)
        (by linarith [hm.1])
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by ring⟩
  rw [← Icc_prod_union_Icc_prod (b := 47 / 4) (by norm_num) (by norm_num),
    ← Icc_prod_union_Icc_prod (b := 11 / 4) (c := 47 / 4) (by norm_num) (by norm_num),
    ← Icc_prod_union_Icc_prod (b := -(11 / 4)) (c := 11 / 4) (by norm_num) (by norm_num),
    ← Icc_prod_union_Icc_prod (b := -(47 / 4)) (c := -(11 / 4)) (by norm_num) (by norm_num),
    image_union, image_union, image_union, image_union, h0, h1, h2, h3, h4,
    union_comm (smoothingStrip (axis 3) (axis 0) '' _), union_assoc _ (cornerFinger '' _)]

/-! ### The picture of the `0`-smoothing -/

/-- A strand with the clock of its cell sweeps out, over the window `[-3, 3]` of the cell, what
the strand sweeps out over the window of its own clock. -/
private theorem image_comp_cornerClock {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {lam ρ : ℝ}
    (hlam : 0 < lam) (hρ : 3 * lam ≤ ρ) :
    (fun q : ℝ × ℝ => σ (cornerClock lam ρ q.1, q.2)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      σ '' (Icc (-ρ) ρ ×ˢ Icc (-1 : ℝ) 1) := by
  rw [← cornerClock_image hlam hρ, ← image_id (Icc (-1 : ℝ) 1), prod_image_image_eq, image_image,
    image_id]
  rfl

/-- **The picture of the `0`-smoothing of the crossing of the corner model is the union of its
two strands**: the strand from the western to the southern arm and the strand from the eastern
to the northern arm, with the clocks of their cells. -/
theorem cornerSmoothing_zeroSmoothing_eq_curlStrands :
    cornerSmoothing zeroSmoothing ∩ standardBall =
      curlStrandOne '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        curlStrandTwo '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  have h1 : curlStrandOne '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      cornerZeroOne '' (Icc (-(63 / 4) : ℝ) (63 / 4) ×ˢ Icc (-1 : ℝ) 1) :=
    image_comp_cornerClock (by norm_num) (by norm_num)
  have h2 : curlStrandTwo '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      cornerZeroTwo '' (Icc (-(1695 / 4) : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1) :=
    image_comp_cornerClock (by norm_num) (by norm_num)
  rw [cornerSmoothing_zeroSmoothing_eq_pieces, h1, h2, image_cornerZeroOne, image_cornerZeroTwo]

end Skein.KCF
