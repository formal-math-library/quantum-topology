/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.VerticalBandData
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Skein.VerticalArc

/-!
# The curve, the heights and the half-width of a vertical knot

A vertical knot over a closed curve `γ` of a surface is a stated tangle without ends swept out
by one vertical band `Skein.verticalBand γ h r : (t, s) ↦ (γ t, h t + r * s)`.  The definition
records neither the heights `h` nor the half-width `r`, and says nothing of `γ` beyond the fact
that the band parametrises a boundary tangle.  This file unpacks it: the half-width may be taken
positive, the curve is a smooth immersed closed curve of period `1` in the interior of the
surface, the heights are smooth of period `1`, and they separate by more than the width of the
band the strands which pass over a double point of the curve.

## Main statements

* `Skein.StatedTangle.IsVerticalKnot.exists_pos_isTangleParam`: heights and a positive half-width
  for a vertical knot, with all that the band says about them and about the curve.
-/

open scoped Manifold ContDiff
open Set Function

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- **The data of a vertical knot.**  Let the stated tangle `K`, with any end locus and any
labels, be a vertical knot over the closed curve `γ`.  Then there are heights `h` and a
half-width `r > 0` such that the vertical band over `γ` with the heights `h` and the half-width
`r` alone parametrises a boundary tangle and sweeps out `K`, which has no ends.  Moreover `γ` is
a smooth immersed closed curve of period `1` in the interior of the surface, `h` is smooth of
period `1`, and the heights at two parameters of one point of the curve which are not congruent
modulo `1` differ by more than `2 * r`.  For the stated tangles of a surface this reads a
hypothesis `K.IsVerticalKnot γ` of `Skein.StatedSurfaceTangle.IsVerticalKnot`. -/
theorem StatedTangle.IsVerticalKnot.exists_pos_isTangleParam {K : StatedTangle I X L}
    {γ : ℝ → S} (hK : K.IsVerticalKnot γ) :
    ∃ (h : ℝ → ℝ) (r : ℝ), 0 < r ∧
      IsTangleParam I X (fun _ : Fin 1 => verticalBand γ h r) (fun j : Fin 0 => j.elim0) ∧
      K.1.1 = bandSet (fun _ : Fin 1 => verticalBand γ h r) ∧ (∀ l, K.1.2 l = ∅) ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ ContDiff ℝ ∞ h ∧ Periodic γ 1 ∧ Periodic h 1 ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) ∧
      (∀ s s', γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨ 2 * r < |h s - h s'|) ∧
      ∀ t, I.IsInteriorPoint (γ t) := by
  obtain ⟨h, r, hT, hB, hE⟩ := hK
  obtain ⟨hγ, hh, hγp, hhp, hr, himm, hsep, hint⟩ := hT.of_verticalBand
  have hpos : 0 < |r| := abs_pos.2 hr
  refine ⟨h, |r|, hpos, isTangleParam_of_isBandFamily
    (isBandFamily_verticalBand_fin_one hpos hγ hh hγp hhp himm hsep hint) _, ?_, hE, hγ, hh, hγp,
    hhp, himm, hsep, hint⟩
  rw [hB, bandSet_verticalBand_fin_one, bandSet_verticalBand_fin_one, abs_abs]

end Skein
