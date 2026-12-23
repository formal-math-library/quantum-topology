/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Code
import Canon.Diagram.Projection
import Canon.Lemmas.Skein.Kauffman.StandardCrossing.Basic

/-!
# A crossing of a family of bands in standard position

The four links of a Kauffman quadruple of `ℝ³` are compared through their diagrams after the
quadruple has been moved to a standard position: the chart of the crossing is a diagonal affine
map, the cores of the bands project regularly along the vertical direction, and over the shadow
of the box of the crossing there is nothing but the crossing.

## Main definitions

* `Skein.KauffmanSphere.boxChart`: the affine chart `p ↦ q₀ + (ε p₀, ε p₁, η p₂)`.
* `Skein.KauffmanSphere.crossBox`: the box of half-side `5/2`.
* `Skein.KauffmanSphere.crossArcs`, `oppositeArcs`, `zeroArcs`, `inftyArcs`: the cores of the
  bands of the four standard pictures.
* `Skein.KauffmanSphere.IsStandardCrossing`: a family of bands in standard position at a
  crossing.
-/

open scoped Manifold ContDiff

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- The cores of the two bands of the standard crossing with the other strand on top. -/
def oppositeArcs : Set E3 :=
  {p | p 1 = 0 ∧ p 2 = -hill (p 0)} ∪ {p | p 0 = 0 ∧ p 2 = hill (p 1)}

/-- The family of bands `b` is in standard position at a crossing, for the chart
`boxChart q₀ ε η` and the vertical projection `D` of its cores: the two bands of the standard
crossing are lengthwise pieces of bands of `b`, inside the box `b` is the standard crossing, the
cores project regularly onto `D`, and the points of the cores over the shadow square of the box
lie in the box. -/
structure IsStandardCrossing {n : ℕ} (b : Fin n → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (D : PlaneDiagram n) (q₀ : E3) (ε η : ℝ) : Prop where
  /-- The horizontal scale of the chart is positive. -/
  pos_fst : 0 < ε
  /-- The vertical scale of the chart is positive. -/
  pos_snd : 0 < η
  /-- The upper band of the crossing is a lengthwise piece of a band. -/
  cross_over : IsCrossStrip b (boxChart q₀ ε η) overStrip
  /-- The lower band of the crossing is a lengthwise piece of a band. -/
  cross_under : IsCrossStrip b (boxChart q₀ ε η) underStrip
  /-- Inside the box the bands are the standard crossing. -/
  inter : bandSet b ∩ boxChart q₀ ε η '' crossBox =
    boxChart q₀ ε η '' (crossingTangle ∩ crossBox)
  /-- The cores project regularly onto the plane diagram `D`. -/
  proj : D.IsProjectionOf (coreLink b hb)
  /-- The points of the cores over the shadow square of the box lie in the box. -/
  column : ∀ i s, |b i (s, 0) 0 - q₀ 0| ≤ 5 / 2 * ε → |b i (s, 0) 1 - q₀ 1| ≤ 5 / 2 * ε →
    b i (s, 0) ∈ boxChart q₀ ε η '' crossBox

end KauffmanSphere

end Skein
