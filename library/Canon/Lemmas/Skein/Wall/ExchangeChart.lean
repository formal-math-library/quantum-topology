/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Exchange charts

The normal form of two strands of a germ of a tangle which cross a wall near each other: a chart
of the surface in which the shadows of the two cores are the lines `x₁ = 1` and `x₁ = -1`, the
wall being the line `x₀ = 0` (`Skein.KRel.IsExchangeChart`).

## Main definitions

* `Skein.KRel.IsExchangeChart e c a k₁ k₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ h L`: in the chart `e` the two arcs
  `[α₁, β₁]`, `[α₂, β₂]` of the cores of the components `k₁`, `k₂` are the graphs of the heights
  `ζ₁`, `ζ₂` over the segments `|x₀| ≤ 5` of the lines `x₁ = 1`, `x₁ = -1`, and they are the only
  points of the cores over the square `|x₀|, |x₁| ≤ 5` with height within `L` of `h`.
-/

open scoped ContDiff
open Set

namespace Skein.KRel

variable {S : Type*} {n m : ℕ}

/-- **Exchange chart.**  In the chart `e` of the surface the core of the component `k₁`, for the
parameters in `[α₁, β₁]`, runs over the line `x₁ = 1` as the graph of the height `ζ₁` over
`|x₀| ≤ 5`; the core of `k₂`, for the parameters in `[α₂, β₂]`, runs over the line `x₁ = -1` as
the graph of `ζ₂`; and these two arcs are the only points of the cores over the square
`|x₀| ≤ 5`, `|x₁| ≤ 5` whose height is within `L` of `h`. -/
structure IsExchangeChart [TopologicalSpace S]
    (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (k₁ k₂ : Fin n ⊕ Fin m)
    (α₁ β₁ α₂ β₂ : ℝ) (ζ₁ ζ₂ : ℝ → ℝ) (h L : ℝ) : Prop where
  /-- The first height is a smooth function of the coordinate across the wall. -/
  contDiff₁ : ContDiff ℝ ∞ ζ₁
  /-- The second height is a smooth function of the coordinate across the wall. -/
  contDiff₂ : ContDiff ℝ ∞ ζ₂
  /-- The parameters of the first arc are interior parameters. -/
  subset₁ : Icc α₁ β₁ ⊆ interior (coreDom (n := n) (m := m) k₁)
  /-- The parameters of the second arc are interior parameters. -/
  subset₂ : Icc α₂ β₂ ⊆ interior (coreDom (n := n) (m := m) k₂)
  /-- The first arc is the graph of `ζ₁` over a part of the line `x₁ = 1`. -/
  arc₁ : ∀ s ∈ Icc α₁ β₁, (core c a k₁ s).1 ∈ e.source ∧ |e (core c a k₁ s).1 0| ≤ 5 ∧
    e (core c a k₁ s).1 1 = 1 ∧ (core c a k₁ s).2 = ζ₁ (e (core c a k₁ s).1 0)
  /-- The second arc is the graph of `ζ₂` over a part of the line `x₁ = -1`. -/
  arc₂ : ∀ s ∈ Icc α₂ β₂, (core c a k₂ s).1 ∈ e.source ∧ |e (core c a k₂ s).1 0| ≤ 5 ∧
    e (core c a k₂ s).1 1 = -1 ∧ (core c a k₂ s).2 = ζ₂ (e (core c a k₂ s).1 0)
  /-- The two ends of the first arc lie over the ends `|x₀| = 5` of the segment. -/
  ends₁ : |e (core c a k₁ α₁).1 0| = 5 ∧ |e (core c a k₁ β₁).1 0| = 5
  /-- The two ends of the second arc lie over the ends `|x₀| = 5` of the segment. -/
  ends₂ : |e (core c a k₂ α₂).1 0| = 5 ∧ |e (core c a k₂ β₂).1 0| = 5
  /-- The first arc covers the segment `|x₀| ≤ 5` of the line `x₁ = 1`. -/
  surj₁ : ∀ x ∈ Icc (-5 : ℝ) 5, ∃ s ∈ Icc α₁ β₁, e (core c a k₁ s).1 0 = x
  /-- The second arc covers the segment `|x₀| ≤ 5` of the line `x₁ = -1`. -/
  surj₂ : ∀ x ∈ Icc (-5 : ℝ) 5, ∃ s ∈ Icc α₂ β₂, e (core c a k₂ s).1 0 = x
  /-- The two arcs are the only points of the cores in the box. -/
  isolated : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ e.source →
    |e (core c a k s).1 0| ≤ 5 → |e (core c a k s).1 1| ≤ 5 → |(core c a k s).2 - h| ≤ L →
    (∃ s' ∈ Icc α₁ β₁, SameParam k k₁ s s') ∨ ∃ s' ∈ Icc α₂ β₂, SameParam k k₂ s s'

end Skein.KRel
