/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.ReImTopology

/-!
# The standard half-disc and the standard curve read in the plane

The standard half-disc is the rectangle `[0, 3] × [-3, 3]` of the plane, and the standard curve
is the piece of the parabola `4 x = 1 - y²` between `-i` and `i`.

## Main definitions

* `Skein.MullerBasisProof.halfRect`: the rectangle `[0, 3] × [-3, 3]`.
* `Skein.MullerBasisProof.rectParabola`: the parabola `4 x = 1 - y²` between its ends on the
  axis.
-/

open Set

noncomputable section

namespace Skein.MullerBasisProof

/-- The rectangle `[0, 3] × [-3, 3]` of the plane, the standard half-disc read in the plane. -/
def halfRect : Set ℂ := Icc (0 : ℝ) 3 ×ℂ Icc (-3 : ℝ) 3

/-- The arc of the parabola `4 x = 1 - y²` between the points `-i` and `i`, the standard curve
read in the plane. -/
def rectParabola : Set ℂ := {z | 4 * z.re = 1 - z.im ^ 2 ∧ |z.im| ≤ 1}

/-- A point lies in the rectangle when its coordinates lie in the two intervals. -/
theorem mem_halfRect {z : ℂ} :
    z ∈ halfRect ↔ (0 ≤ z.re ∧ z.re ≤ 3) ∧ -3 ≤ z.im ∧ z.im ≤ 3 := Iff.rfl

/-- The rectangle is compact. -/
theorem isCompact_halfRect : IsCompact halfRect :=
  isCompact_Icc.reProdIm isCompact_Icc

end Skein.MullerBasisProof
