/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Clasper.FramedSurgery
import Canon.Knot.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Passes of a knot across a core of surgered tubes

For solid tori `κ x` in the 3-sphere a knot off their cores is considered up to isotopy in the
complement of the cores. A pass replaces a short arc of the knot that runs along a meridian
circle of a small solid torus by the arc that runs once round the parallel meanwhile: the knot
is banded to a parallel of the core. In the surgered manifold it is the crossing of a new core.

## Main definitions

* `SkeinStructure.NullType.IsOffCores κ K`: the knot misses the cores.
* `SkeinStructure.NullType.IsotopicOff κ K K'`: isotopy through such knots.
* `SkeinStructure.NullType.IsPass κ K K'`: the pass.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace SkeinStructure.NullType

variable {ι : Type*} (κ : ι → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The knot `K` misses the cores of the solid tori. -/
def IsOffCores (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∀ t, K 0 t ∉ Clasper.GraphClasper.tubeCores κ

/-- The knots are isotopic through knots that miss the cores: `Knot.Link.IsotopicOff` for the union
of the cores, with the smoothness of the family spelled out. -/
def IsotopicOff (K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ G : ℝ → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun p : ℝ × ℝ => G p.1 0 p.2) ∧
      G 0 = K ∧ G 1 = K' ∧ ∀ u, IsOffCores κ (G u)

/-- A pass: on `[a, b]` the knot `K` runs along the meridian circle of radius `r` at the angle
`θ` of the solid torus `κ x`, from the direction `φ` to `φ + l`, and `K'` runs meanwhile `ε = ±1`
times round the parallel; outside they agree and lie in none of the closed tubes of radius `r`. -/
def IsPass (K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ (x : ι) (θ φ l r a b ε : ℝ), (ε = 1 ∨ ε = -1) ∧ l ≠ 0 ∧ |l| < π ∧ 0 < r ∧ r < 1 ∧
    a < b ∧ b < a + 2 * π ∧
    (∀ t ∈ Set.Icc a b,
      K 0 t = κ x (θ, (r : ℂ) * Circle.exp (φ + l * ((t - a) / (b - a)))) ∧
      K' 0 t = κ x (θ + ε * (2 * π) * smoothTransition ((t - a) / (b - a)),
        (r : ℂ) * Circle.exp (φ + l * ((t - a) / (b - a))))) ∧
    ∀ t ∈ Set.Ioo b (a + 2 * π),
      K' 0 t = K 0 t ∧ ∀ y, K 0 t ∉ κ y '' (Set.univ ×ˢ closedBall (0 : ℂ) r)

end SkeinStructure.NullType

end
