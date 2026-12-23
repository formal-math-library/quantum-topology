/-
Charts of the cusp regions of a space with a group action.
-/
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Cusp charts

Let a group `G` act on a space `X`, as the fundamental group of a punctured surface acts on its
universal cover.  The part of `X` near a cusp over a puncture in the interior of the surface is a
horoball: a strip `ℝ × (0, 1]`, the cusp lying at the height `0`, on which the stabiliser of the
cusp acts by the integral translations; its translates under the other elements of the group
are the horoballs of the other cusps over the same puncture.  Near a cusp over a puncture on
the boundary the picture is the half strip `[0, 1] × (0, 1]`, with trivial stabiliser.

This file fixes the two notions of chart used to normalise a homeomorphism of `X` near the
cusps.

## Main definitions

* `Surface.IsCuspChart γ χ`: the map `χ` of the strip `ℝ × (0, 1]` to `X` is the chart of a
  horoball on which `γ` acts as the translation by `1`.
* `Surface.IsBoundaryCuspChart G χ`: the map `χ` of the half strip `[0, 1] × (0, 1]` to `X` is
  the chart of the region near a cusp with trivial stabiliser.

This file contains definitions only; they are auxiliary notions for the lemmas that use them.
-/

open Set Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]

/-- The map `χ` of the strip `ℝ × (0, 1]` to the space `X` is a *cusp chart* for the element `γ`
of the group acting on `X`: it is a closed embedding, the image of the part of the strip below
the height `1` is open in `X`, the translation by `1` of the strip corresponds to the action of
`γ`, and an element of the group that moves the image of `χ` to a set meeting this image is a
power of `γ`. -/
structure IsCuspChart (γ : G) (χ : ℝ × Ioc (0 : ℝ) 1 → X) : Prop where
  /-- The chart is a closed embedding of the strip. -/
  isClosedEmbedding : IsClosedEmbedding χ
  /-- The part of the horoball below the height `1` is open. -/
  isOpen_image : IsOpen (χ '' {q | (q.2 : ℝ) < 1})
  /-- The translation by `1` corresponds to the action of `γ`. -/
  map_add_one : ∀ q : ℝ × Ioc (0 : ℝ) 1, χ (q.1 + 1, q.2) = γ • χ q
  /-- Only the powers of `γ` move the horoball to a set that meets it. -/
  mem_zpowers : ∀ g : G, ((fun z => g • z) '' range χ ∩ range χ).Nonempty →
    g ∈ Subgroup.zpowers γ

/-- The map `χ` of the half strip `[0, 1] × (0, 1]` to the space `X` is a *boundary cusp chart*
for the action of the group `G` on `X`: it is a closed embedding, the image of the part of the
half strip below the height `1` is open in `X`, and only the identity of the group moves the
image of `χ` to a set meeting this image. -/
structure IsBoundaryCuspChart (G : Type*) [Group G] [MulAction G X]
    (χ : Icc (0 : ℝ) 1 × Ioc (0 : ℝ) 1 → X) : Prop where
  /-- The chart is a closed embedding of the half strip. -/
  isClosedEmbedding : IsClosedEmbedding χ
  /-- The part of the region below the height `1` is open. -/
  isOpen_image : IsOpen (χ '' {q | (q.2 : ℝ) < 1})
  /-- Only the identity moves the region to a set that meets it. -/
  eq_one : ∀ g : G, ((fun z => g • z) '' range χ ∩ range χ).Nonempty → g = 1

end Surface
