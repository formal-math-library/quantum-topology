/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonHalvesCut
import Canon.Lemmas.Skein.Cut.HalfLineProdReal

/-!
# The two halves of the bigon cut its half-plane copy along the middle line

The bigon `[0, 1] × ℝ` is charted over the product model `[0, ∞) × ℝ`; the cut of a surface
along a wall curve (`Skein.IsWallCut`) is said for surfaces charted over the half-plane.  This
file reads the two halves of the bigon, taken together as one map of two copies of the strip
(`Canon/Lemmas/Skein/BigonHalvesCut.lean`), as a cut of the half-plane copy
`Manifold.HalfLineProdRealOverHalfSpace` of the strip along its middle line.

## Main statements

* `Skein.Bigon.isWallCut_halves`: the map `Sum.elim (half 0) (half 1)` from the disjoint union
  of two strips onto the strip, all charted over the half-plane, cuts the strip along its middle
  line.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace Skein

namespace Bigon

/-- The map `Sum.elim (half 0) (half 1)` from the disjoint union of two strips onto the strip,
all charted over the half-plane, cuts the strip along its middle line. -/
theorem isWallCut_halves :
    IsWallCut
      (HalfLineProdRealOverHalfSpace.orientation (orientation.sum orientation))
      (HalfLineProdRealOverHalfSpace.orientation orientation)
      (fun x => HalfLineProdRealOverHalfSpace.equiv (Icc (0 : ℝ) 1 × ℝ)
        (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)
          ((HalfLineProdRealOverHalfSpace.equiv
            ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))).symm x)))
      (HalfLineProdRealOverHalfSpace.equiv (Icc (0 : ℝ) 1 × ℝ) '' midLine) :=
  isWallCut_halfLineProdRealOverHalfSpace contMDiff_sumElim_half injective_mfderiv_sumElim_half
    surjective_sumElim_half isClosedMap_sumElim_half sumElim_half_mem_midLine_iff
    mem_boundary_of_sumElim_half_mem_boundary eq_or_mem_midLine_of_sumElim_half_eq
    sumElim_half_fibre_le_two eq_of_sumElim_half_eq_of_mem_component isWallCurve_midLine
    preserves_sumElim_half

end Bigon

end Skein
