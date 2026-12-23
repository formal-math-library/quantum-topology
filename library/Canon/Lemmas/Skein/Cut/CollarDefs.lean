/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.BoundaryTangle
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Band charts and transitions into them

Two half bands of a cut surface whose ends lie over the same segment of the wall fit to one
smooth band because both are pieces of one band of the glued surface.  To say this for a
rectangle and for a closed band at once, a band of a subset `B` of a thickened surface is read
in a chart on the strip `ℝ × [-1, 1]`, which need not be injective.

## Main definitions

* `Skein.IsBandChart B b`: the map `b` of the strip `ℝ × [-1, 1]` is smooth with injective
  differential, has its values in `B`, and is open into `B`.
* `Skein.IsBandTransition b f θ`: the rectangle `f` is `b ∘ θ` for a map `θ` of the rectangle
  into the strip which is smooth with injective differential and sends the long edges of the
  rectangle to the edges of the strip.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The map `b` is a *band chart* of the subset `B` of the thickened surface: it is smooth on
the strip `ℝ × [-1, 1]` with injective differential there, it sends the strip into `B`, and it is
open into `B`: the image of a neighbourhood of a point `p` of the strip, in the strip, contains
all points of `B` near `b p`.  A band chart need not be injective: a closed band is the image of
a band chart which is periodic in the first variable. -/
structure IsBandChart (B : Set (S × ℝ)) (b : ℝ × ℝ → S × ℝ) : Prop where
  /-- The chart is smooth on the strip. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b
    ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)
  /-- The differential of the chart along the strip is injective. -/
  injective_mfderivWithin : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, Injective
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) p)
  /-- The chart sends the strip into the set. -/
  image_subset : b '' ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ⊆ B
  /-- The chart is open into the set. -/
  exists_nhds : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, ∀ U ∈ 𝓝 p,
    ∃ O ∈ 𝓝 (b p), O ∩ B ⊆ b '' (U ∩ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)

/-- The map `θ` is a *transition* of the rectangle `f` into the band chart `b`: on the rectangle
`[0, 1] × [-1, 1]` it is smooth with injective differential, it has its values in the strip
`ℝ × [-1, 1]`, the rectangle `f` is `b ∘ θ`, and the long edges `s = ± 1` of the rectangle go to
the edges of the strip. -/
structure IsBandTransition {M : Type*} (b f : ℝ × ℝ → M) (θ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The transition is smooth on the rectangle. -/
  contDiffOn : ContDiffOn ℝ ∞ θ bandRect
  /-- The differential of the transition along the rectangle is injective. -/
  injective_fderivWithin : ∀ p ∈ bandRect, Injective (fderivWithin ℝ θ bandRect p)
  /-- The transition has its values in the strip. -/
  abs_snd_le : ∀ p ∈ bandRect, |(θ p).2| ≤ 1
  /-- The rectangle is the chart after the transition. -/
  apply_eq : ∀ p ∈ bandRect, b (θ p) = f p
  /-- The long edges of the rectangle go to the edges of the strip. -/
  abs_snd_eq_one : ∀ p ∈ bandRect, |p.2| = 1 → |(θ p).2| = 1

end Skein
