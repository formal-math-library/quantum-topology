/-
The pictures with turn-backs of the full twist of three strands lie in the cylinder.
-/
import Canon.Lemmas.Skein.TripleTwistCaps

/-!
# The pictures with turn-backs lie in the cylinder

The turn-backs of the three pairs of strips of the computation of the full twist of three
strands lie in the round tubes of radius `7 s / 2` about the axis and over the zones `A` and
`B`, and the three pictures with one pair of turn-backs lie in the cylinder of radius `16 s`
over the heights `[-δ, δ]`, as the pictures of three strips do.

## Main statements

* `Skein.TripleTwist.capAxis_subset_tubeAxis`, `Skein.TripleTwist.capA_subset_tubeA`,
  `Skein.TripleTwist.capB_subset_tubeB`.
* `Skein.TripleTwist.picAxis_subset_cyl`, `Skein.TripleTwist.picA_subset_cyl`,
  `Skein.TripleTwist.picB_subset_cyl`.
-/

open Set
open Complex (I exp)

noncomputable section

namespace Skein.TripleTwist

open StripTube

variable {s w a δ : ℝ}

/-- The turn-backs of `out` and `far` lie in the tube about the axis. -/
theorem capAxis_subset_tubeAxis (hw : 0 < w) (hws : 32 * w ≤ s) :
    capAxis s w δ ⊆ tubeAxis s δ := by
  refine (aff_image_turnBacks_subset (y₀ := 0) (z₀ := 0) (ε := 1) (ρ := 7 * s / 2) norm_one
    (by linarith) le_rfl (by linarith) (by linarith)).trans ?_
  rw [zero_sub, zero_add]
  exact subset_rfl

/-- The turn-backs of `out` and `inn` lie in the tube of the zone `A`. -/
theorem capA_subset_tubeA (hw : 0 < w) (hws : 32 * w ≤ s) : capA s w a ⊆ tubeA s a := by
  refine (aff_image_turnBacks_subset (y₀ := -(a / 2)) (z₀ := midA s) (ε := exp (tilt * I))
    (ρ := 7 * s / 2) (norm_exp_mul_I tilt) (by linarith) le_rfl (by linarith)
    (by linarith)).trans ?_
  rw [show -(a / 2) - 3 * a / 8 = -(7 * a / 8) by ring,
    show -(a / 2) + 3 * a / 8 = -(a / 8) by ring]
  exact subset_rfl

/-- The turn-backs of `far` and `inn` lie in the tube of the zone `B`. -/
theorem capB_subset_tubeB (hw : 0 < w) (hws : 32 * w ≤ s) : capB s w a ⊆ tubeB s a := by
  have hε : ‖exp (-(tilt : ℂ) * I)‖ = 1 := by
    have h := norm_exp_mul_I (-tilt)
    rwa [Complex.ofReal_neg] at h
  refine (aff_image_turnBacks_subset (y₀ := a / 2) (z₀ := midB s)
    (ε := exp (-(tilt : ℂ) * I)) (ρ := 7 * s / 2) hε (by linarith) le_rfl (by linarith)
    (by linarith)).trans ?_
  rw [show a / 2 - 3 * a / 8 = a / 8 by ring, show a / 2 + 3 * a / 8 = 7 * a / 8 by ring]
  exact subset_rfl

/-- The tube about the axis lies in the cylinder. -/
theorem tubeAxis_subset_cyl (hs : 0 ≤ s) : tubeAxis s δ ⊆ cyl (Icc (-δ) δ) (16 * s) :=
  ctube_subset_cyl subset_rfl (by rw [norm_zero]; linarith)

/-- The tube of the zone `A` lies in the cylinder. -/
theorem tubeA_subset_cyl (hs : 0 ≤ s) (ha : 0 ≤ a) (haδ : a ≤ δ) :
    tubeA s a ⊆ cyl (Icc (-δ) δ) (16 * s) :=
  ctube_subset_cyl (Icc_subset_Icc (by linarith) (by linarith))
    (by rw [norm_midA hs]; linarith)

/-- The tube of the zone `B` lies in the cylinder. -/
theorem tubeB_subset_cyl (hs : 0 ≤ s) (ha : 0 ≤ a) (haδ : a ≤ δ) :
    tubeB s a ⊆ cyl (Icc (-δ) δ) (16 * s) :=
  ctube_subset_cyl (Icc_subset_Icc (by linarith) (by linarith))
    (by rw [norm_midB hs]; linarith)

/-- The picture with the turn-backs of `out` and `far` lies in the cylinder. -/
theorem picAxis_subset_cyl (hs : 0 < s) (hw : 0 < w) (hws : 32 * w ≤ s) :
    picAxis s w δ ⊆ cyl (Icc (-δ) δ) (16 * s) :=
  union_subset
    (sdiff_subset.trans (triPic_subset_cyl hw.le (by linarith) fun k _ =>
      (norm_pos_le hs.le k).trans (by linarith)))
    ((capAxis_subset_tubeAxis hw hws).trans (tubeAxis_subset_cyl hs.le))

/-- The picture with the turn-backs of `out` and `inn` lies in the cylinder. -/
theorem picA_subset_cyl (hs : 0 < s) (hw : 0 < w) (hws : 32 * w ≤ s) (ha : 0 ≤ a)
    (haδ : a ≤ δ) : picA s w a δ ⊆ cyl (Icc (-δ) δ) (16 * s) :=
  union_subset
    (sdiff_subset.trans (triPic_subset_cyl hw.le (by linarith) fun k y => by
      rw [pairPos_zero]
      exact (norm_pos_le hs.le k).trans (by linarith)))
    ((capA_subset_tubeA hw hws).trans (tubeA_subset_cyl hs.le ha haδ))

/-- The picture with the turn-backs of `far` and `inn` lies in the cylinder. -/
theorem picB_subset_cyl (hs : 0 < s) (hw : 0 < w) (hws : 32 * w ≤ s) (ha : 0 ≤ a)
    (haδ : a ≤ δ) : picB s w a δ ⊆ cyl (Icc (-δ) δ) (16 * s) :=
  union_subset
    (sdiff_subset.trans (triPic_subset_cyl hw.le (by linarith) fun k y => by
      rw [pairPos_zero]
      exact (norm_pos_le hs.le k).trans (by linarith)))
    ((capB_subset_tubeB hw hws).trans (tubeB_subset_cyl hs.le ha haδ))

end Skein.TripleTwist
