/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Diagram.Plane
import Canon.Knot.Basic
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Kauffman.Code.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The box and the cores of a standard crossing

* `Skein.KauffmanSphere.boxChart`: the affine chart `p ↦ q₀ + (ε p₀, ε p₁, η p₂)` of `ℝ³`.
* `Skein.KauffmanSphere.crossBox`: the box of half-side `5/2`.
* `Skein.KauffmanSphere.crossArcs`: the cores of the two bands of the standard crossing.
* `Skein.KauffmanSphere.zeroArcs`: the cores of the two bands of the standard `0`-smoothing.
* `Skein.KauffmanSphere.inftyArcs`: the cores of the two bands of the standard `∞`-smoothing.
-/

open scoped Manifold ContDiff

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

/-- The affine chart `p ↦ q₀ + (ε p₀, ε p₁, η p₂)` of `ℝ³`. -/
def boxChart (q₀ : E3) (ε η : ℝ) (p : E3) : E3 :=
  q₀ + !₂[ε * p 0, ε * p 1, η * p 2]

/-- The box of half-side `5/2`.  Outside the box of half-side `2` the four standard pictures are
the same flat cross along the first two axes. -/
def crossBox : Set E3 := {p | ∀ k, |p k| ≤ 5 / 2}

/-- The cores of the two bands of the standard crossing. -/
def crossArcs : Set E3 := {p | p 1 = 0 ∧ p 2 = hill (p 0)} ∪ {p | p 0 = 0 ∧ p 2 = -hill (p 1)}

/-- The cores of the two bands of the standard `0`-smoothing. -/
def zeroArcs : Set E3 := {p | p 2 = 0 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)}

/-- The cores of the two bands of the standard `∞`-smoothing. -/
def inftyArcs : Set E3 := {p | p 2 = 0 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)}

end KauffmanSphere

end Skein
