/-
The strands of the smoothings of the corner model sweep out the pictures.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerPicture
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerStrandOne
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerStrandTwo

/-!
# The strands of the smoothings of the corner model sweep out the pictures

The strands of the smoothings of the new crossing of the corner model are glued from pieces of
the finger, of the sag and of the bands of the smoothings.  Over its window each strand sweeps
out the union of the windows of its pieces, and together the strands of a smoothing sweep out
its picture in the standard ball (`Canon.Lemmas.Skein.ChebyshevFrobenius.CornerPicture`).

## Main statements

* `Skein.KCF.image_cornerStrandOne`, `Skein.KCF.image_cornerStrandTwo`: the sets swept out by
  the two strands of the `∞`-smoothing.
* `Skein.KCF.cornerSmoothing_inftySmoothing_inter_standardBall`: the picture of the
  `∞`-smoothing in the standard ball is the union of its two strands.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-- A window of the plane of the parameters, cut in four. -/
private theorem Icc_prod_eq_union {a b c d e : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hde : d ≤ e) (I : Set ℝ) :
    Icc a e ×ˢ I = Icc a b ×ˢ I ∪ Icc b c ×ˢ I ∪ Icc c d ×ˢ I ∪ Icc d e ×ˢ I := by
  rw [← union_prod, ← union_prod, ← union_prod, Icc_union_Icc_eq_Icc hab hbc,
    Icc_union_Icc_eq_Icc (hab.trans hbc) hcd, Icc_union_Icc_eq_Icc ((hab.trans hbc).trans hcd) hde]

/-! ### The first strand of the `∞`-smoothing -/

/-- **The set swept out by the first strand of the `∞`-smoothing of the corner model**: the
western stub and the first half of the finger, the corner in the chart of the new crossing, the
second half of the sag, and the band of the flat cross from the southern to the eastern arm. -/
theorem image_cornerStrandOne :
    cornerStrandOne '' (Icc (-(63 / 4) : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      cornerFinger '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) ∪
        cornerCross '' (smoothingStrip (axis 1) (axis 0) ''
          (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) ∪
        (cornerSag '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          smoothingStrip (axis 3) (axis 0) ''
            (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) := by
  have hs2 : ∀ s ∈ Icc (-1 : ℝ) 1, |s| < 2 := fun s hs => by
    rw [abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h0 : cornerStrandOne '' (Icc (-(63 / 4) : ℝ) (-(11 / 4)) ×ˢ Icc (-1 : ℝ) 1) =
      cornerFinger '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) := by
    refine image_window_of_piece (e := 1) (f := fun m => (m - 1 / 4) / 4)
      (g := fun τ => 4 * τ + 1 / 4)
      (Or.inl rfl) (fun m hm s hs => ?_) (fun m hm => ?_) (fun τ hτ => ?_)
    · rw [one_mul]
      exact cornerStrandOne_eq_finger (hs2 s hs) (by linarith [hm.2])
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by ring⟩
  have h1 : cornerStrandOne '' (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      cornerCross '' (smoothingStrip (axis 1) (axis 0) ''
        (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [image_image]
    refine image_congr ?_
    rintro ⟨m, s⟩ ⟨hm, hs⟩
    exact cornerStrandOne_eq_cross (hs2 s hs) (by linarith [hm.1]) (by linarith [hm.2])
  have h2 : cornerStrandOne '' (Icc (11 / 4 : ℝ) (47 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      cornerSag '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    refine image_window_of_piece (e := 1) (f := fun m => (m + 1 / 4) / 4)
      (g := fun τ => 4 * τ - 1 / 4)
      (Or.inl rfl) (fun m hm s hs => ?_) (fun m hm => ?_) (fun τ hτ => ?_)
    · rw [one_mul]
      exact cornerStrandOne_eq_sag (hs2 s hs) (by linarith [hm.1]) (by linarith [hm.2])
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by ring⟩
  have h3 : cornerStrandOne '' (Icc (47 / 4 : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      smoothingStrip (axis 3) (axis 0) '' (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1) := by
    refine image_window_of_piece (e := 1) (f := fun m => (m + 1 / 4) / 80 - 51 / 20)
      (g := fun τ => 80 * (τ + 51 / 20) - 1 / 4)
      (Or.inl rfl) (fun m hm s hs => ?_) (fun m hm => ?_) (fun τ hτ => ?_)
    · rw [one_mul]
      exact cornerStrandOne_eq_arc (hs2 s hs) (by linarith [hm.1])
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by ring⟩
  rw [Icc_prod_eq_union (b := -(11 / 4)) (c := 11 / 4) (d := 47 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), image_union, image_union, image_union, h0, h1, h2, h3,
    union_assoc]

/-! ### The second strand of the `∞`-smoothing -/

/-- **The set swept out by the second strand of the `∞`-smoothing of the corner model**: the
southern stub and the first half of the sag, the corner in the chart of the new crossing, the
second half of the finger, and the band of the flat cross from the western to the northern
arm. -/
theorem image_cornerStrandTwo :
    cornerStrandTwo '' (Icc (-(63 / 4) : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      cornerSag '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) ∪
        cornerCross '' (smoothingStrip (axis 2) (axis 3) ''
          (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) ∪
        (cornerFinger '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          smoothingStrip (axis 2) (axis 1) ''
            (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) := by
  have hs2 : ∀ s ∈ Icc (-1 : ℝ) 1, |s| < 2 := fun s hs => by
    rw [abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h0 : cornerStrandTwo '' (Icc (-(63 / 4) : ℝ) (-(11 / 4)) ×ˢ Icc (-1 : ℝ) 1) =
      cornerSag '' (Icc (-4 : ℝ) (-(3 / 4)) ×ˢ Icc (-1 : ℝ) 1) := by
    refine image_window_of_piece (e := 1) (f := fun m => (m - 1 / 4) / 4)
      (g := fun τ => 4 * τ + 1 / 4)
      (Or.inl rfl) (fun m hm s hs => ?_) (fun m hm => ?_) (fun τ hτ => ?_)
    · rw [one_mul]
      exact cornerStrandTwo_eq_sag (hs2 s hs) (by linarith [hm.2])
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by ring⟩
  have h1 : cornerStrandTwo '' (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      cornerCross '' (smoothingStrip (axis 2) (axis 3) ''
        (Icc (-(11 / 4) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [image_image]
    refine image_congr ?_
    rintro ⟨m, s⟩ ⟨hm, hs⟩
    exact cornerStrandTwo_eq_arc (hs2 s hs) (by linarith [hm.1]) (by linarith [hm.2])
  have h2 : cornerStrandTwo '' (Icc (11 / 4 : ℝ) (47 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      cornerFinger '' (Icc (3 / 4 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    refine image_window_of_piece (e := 1) (f := fun m => (m + 1 / 4) / 4)
      (g := fun τ => 4 * τ - 1 / 4)
      (Or.inl rfl) (fun m hm s hs => ?_) (fun m hm => ?_) (fun τ hτ => ?_)
    · rw [one_mul]
      exact cornerStrandTwo_eq_finger (hs2 s hs) (by linarith [hm.1]) (by linarith [hm.2])
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by ring⟩
  have h3 : cornerStrandTwo '' (Icc (47 / 4 : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1) =
      smoothingStrip (axis 2) (axis 1) '' (Icc (-(12 / 5) : ℝ) (11 / 4) ×ˢ Icc (-1 : ℝ) 1) := by
    refine image_window_of_piece (e := 1) (f := fun m => (m + 1 / 4) / 80 - 51 / 20)
      (g := fun τ => 80 * (τ + 51 / 20) - 1 / 4)
      (Or.inl rfl) (fun m hm s hs => ?_) (fun m hm => ?_) (fun τ hτ => ?_)
    · rw [one_mul]
      exact cornerStrandTwo_eq_exit (hs2 s hs) (by linarith [hm.1])
    · exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by ring⟩
  rw [Icc_prod_eq_union (b := -(11 / 4)) (c := 11 / 4) (d := 47 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), image_union, image_union, image_union, h0, h1, h2, h3,
    union_assoc]

/-! ### The picture of the `∞`-smoothing -/

/-- **The picture of the `∞`-smoothing of the crossing of the corner model is the union of its
two strands**: the strand from the western to the eastern arm and the strand from the southern
to the northern arm, over their windows. -/
theorem cornerSmoothing_inftySmoothing_inter_standardBall :
    cornerSmoothing inftySmoothing ∩ standardBall =
      cornerStrandOne '' (Icc (-(63 / 4) : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1) ∪
        cornerStrandTwo '' (Icc (-(63 / 4) : ℝ) (1695 / 4) ×ˢ Icc (-1 : ℝ) 1) := by
  rw [cornerSmoothing_inftySmoothing_eq_pieces, image_cornerStrandOne, image_cornerStrandTwo]

end Skein.KCF
