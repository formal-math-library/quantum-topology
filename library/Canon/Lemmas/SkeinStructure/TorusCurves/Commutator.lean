/-
The commutator of two curves of the torus which meet once.
-/
import Canon.Lemmas.SkeinStructure.TorusCurves.Crossing
import Canon.Lemmas.SkeinStructure.TorusCurves.Stack
import Canon.Lemmas.SkeinStructure.TorusCurves.Staircase

/-!
# The commutator of two curves meeting once

For vectors `(p, q)`, `(r, w)` of `ℤ²` of determinant `1` the two products of the slope curves
differ by one change of a positive crossing, whose smoothing is the curve of slope
`(p + r, q + w)`, framed by the torus.

## Main results

* `SkeinStructure.slopeBand_commutator`: the commutator in the skein algebra of the thickened
  torus.
-/

open scoped Manifold ContDiff
open Skein Homfly

noncomputable section

namespace SkeinStructure

variable {p q r w : ℤ}

/-- The sum of the vectors of an integer frame of determinant `1` is primitive. -/
theorem isCoprime_add_of_det_eq_one (h : p * w - q * r = 1) : IsCoprime (p + r) (q + w) :=
  ⟨w, -r, by linear_combination h⟩

/-- **Two curves meeting once.**  The commutator of the vertical bands over the curves of slopes
`(p, q)` and `(r, w)`, for `p w - q r = 1`, is `z` times the band over the curve of slope
`(p + r, q + w)`. -/
theorem slopeBand_commutator {R : Type*} [CommRing R] (a z δ : R) (h : p * w - q * r = 1) :
    (FramedSkein.mk _ a z δ (slopeBand p q)
          (isBandFamily_slopeBand (isCoprime_of_det_eq_one h).1) :
        FramedSkeinAlgebra Surface.torusOrientation a z δ) *
        FramedSkein.mk _ a z δ (slopeBand r w)
          (isBandFamily_slopeBand (isCoprime_of_det_eq_one h).2) -
      (FramedSkein.mk _ a z δ (slopeBand r w)
          (isBandFamily_slopeBand (isCoprime_of_det_eq_one h).2) :
        FramedSkeinAlgebra Surface.torusOrientation a z δ) *
        FramedSkein.mk _ a z δ (slopeBand p q)
          (isBandFamily_slopeBand (isCoprime_of_det_eq_one h).1) =
      z • FramedSkein.mk _ a z δ (slopeBand (p + r) (q + w))
        (isBandFamily_slopeBand (isCoprime_add_of_det_eq_one h)) := by
  rw [mk_slopeBand_mul_mk_slopeBand a z δ h (l := 1 / 8) (by norm_num) (by norm_num),
    mk_slopeBand_mul_mk_slopeBand_swap a z δ h (l := 1 / 8) (by norm_num) (by norm_num),
    ← mk_staircase a z δ h (l := 1 / 8) (by norm_num) (by norm_num)
      (isCoprime_add_of_det_eq_one h)]
  exact mk_crossBands_sub a z δ (isLatticeCover_frameCover_int h) (preserves_frameCover_int h)

end SkeinStructure

end
