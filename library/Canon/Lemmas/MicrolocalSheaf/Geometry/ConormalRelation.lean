/-
Conormal covectors of the hypersurfaces of a small profile and the transformation they define.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.Transform

/-!
# Conormals of the hypersurfaces of a small profile

A positive multiple of the conormal of the hypersurface of a profile at `(x, x + w)` pairs the
covector at `x` with its transform at `x + w`; the multiple of the parameter differential is the
covariable of the transformation.

## Main statements

* `MicrolocalSheaf.IsSmallProfile.transforms_of_conormal`.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

namespace IsSmallProfile

variable {χ : P × E × E → ℝ} (h : IsSmallProfile χ)
include h

/-- A positive multiple of the conormal at a point of the hypersurface gives a transformed pair,
and the same multiple gives the covariable. -/
theorem transforms_of_conormal {p : P} {x w ξ ζ : E} {a : ℝ} (ha : 0 < a)
    (hw : ‖w‖ ^ 2 = 1 + χ (p, x, w))
    (hξ : ξ = a • ((2 : ℝ) • w + gradBase χ (p, x, w) - gradFib χ (p, x, w)))
    (hζ : ζ = a • ((2 : ℝ) • w - gradFib χ (p, x, w))) :
    Transforms χ p (x, ξ) (x + w, ζ) ∧
      covariable χ (p, x, ξ) = -(a • timeDeriv χ (p, x, w)) := by
  have ht : Transforms χ p (x, ξ) (x + w, ζ) :=
    ⟨a, ha, by simpa using hw, by simpa using hξ, by simpa using hζ⟩
  have hξ0 : ξ ≠ 0 := (h.ne_zero_of_transforms ht).1
  have hd : forwardDisp χ (p, x, ξ) = w :=
    (add_left_cancel (congrArg Prod.fst ((h.transforms_iff_forward hξ0).1 ht))).symm
  refine ⟨ht, ?_⟩
  have hspec := h.forwardDisp_spec (q := (p, x, ξ)) hξ0
  rw [hd] at hspec
  obtain ⟨b1, b2, -, -⟩ := h.forward_bounds (p, x, ξ)
  set s := radialRoot (forwardHeight χ (p, x, ξ) w) (forwardShift χ (p, x, ξ) w) (direction ξ)
  have hs : 0 < s := lt_of_lt_of_le (by norm_num)
    (two_fifths_le_radialRoot (norm_direction hξ0) (b1 w) (b2 w))
  have hwe : w = forwardShift χ (p, x, ξ) w + s • direction ξ := hspec.symm
  have hN : (2 : ℝ) • w + gradBase χ (p, x, w) - gradFib χ (p, x, w) =
      (2 * s) • direction ξ := by
    conv_lhs => arg 1; arg 1; rw [hwe]
    simp only [forwardShift]
    module
  have hnorm : ‖ξ‖ = a * (2 * s) := by
    conv_lhs => rw [hξ, hN, smul_smul, norm_smul, norm_direction hξ0, mul_one,
      Real.norm_of_nonneg (by positivity)]
  have hscale : forwardScale χ (p, x, ξ) = a := by
    rw [forwardScale, hd]
    change ‖ξ‖ / (2 * s) = a
    rw [hnorm, mul_div_assoc, div_self (by positivity), mul_one]
  rw [covariable, hscale, hd]

end IsSmallProfile

end MicrolocalSheaf
