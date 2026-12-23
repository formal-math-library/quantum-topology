/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.StrandParam

/-!
# Swap charts: the vocabulary

Two ends of a family of pairwise disjoint arcs of a surface which lie on one boundary component
exchange their heights inside the box of a chart at the boundary in which the two arcs are
straight.  This file fixes the two notions which the construction of such a chart and the
exchange of the heights share.

## Main definitions

* `Skein.IsTransverseEnd γ t`: the arc `γ`, read on `[0, 1]`, meets the boundary transversally at
  the parameter `t`.
* `Skein.IsSwapChart o γ a b ψ ca cb`: the half-disc chart `ψ` straightens the arcs of the two
  ends `a` and `b`, and no arc enters it elsewhere, except near an end on the boundary component
  of `a`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

open KRel (fromEnd)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The curve `γ`, read on `[0, 1]`, meets the boundary of the surface *transversally* at the
parameter `t`: near the point `γ t` the boundary is the zero set of a smooth function `φ`, and
`φ ∘ γ` has a nonzero derivative at `t` within `[0, 1]`.  This is the one-sided form of
`Skein.IsTransverseAtB`, for an arc which ends at the parameter `t`. -/
def IsTransverseEnd (γ : ℝ → S) (t : ℝ) : Prop :=
  ∃ U ∈ 𝓝 (γ t), ∃ φ : S → ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ φ U ∧
    (𝓡∂ 2).boundary S ∩ U = {z ∈ U | φ z = 0} ∧
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivWithinAt (φ ∘ γ) d (Icc 0 1) t

/-- The chart `ψ` is a *swap chart* for the ends `a` and `b` of the arcs `γ j`, read on `[0, 1]`:
an orientation-preserving half-disc chart in which the arc of `a` is the line `x₁ = -1` and the
arc of `b` the line `x₁ = 1`, the end `a` being the boundary point `(0, -1)` and the end `b` the
boundary point `(0, 1)`.  Along the two lines the coordinate `x₀` is proportional to the distance
of the parameter from the end, with the factors `1 / ca` and `1 / cb`, and the parts of the two
arcs in the standard half-disc lie within `1 / 3` of the ends.  The arcs enter the image of the
standard half-disc only along these two lines and within `1 / 3` of an end, other than `a` and
`b`, which lies on the boundary component of the end `a`. -/
structure IsSwapChart (o : Manifold.Orientation (𝓡∂ 2) S) {m : ℕ} (γ : Fin m → ℝ → S)
    (a b : Fin m × Bool) (ψ : EuclideanHalfSpace 2 → S) (ca cb : ℝ) : Prop where
  isOrientedHalfDisc : IsOrientedHalfDisc o ψ
  pos_left : 0 < ca
  pos_right : 0 < cb
  le_left : ca ≤ 1 / 9
  le_right : cb ≤ 1 / 9
  left : ∀ x ∈ Icc (0 : ℝ) 3, ψ (halfPlanePt x (-1)) = γ a.1 (fromEnd a.2 (ca * x))
  right : ∀ x ∈ Icc (0 : ℝ) 3, ψ (halfPlanePt x 1) = γ b.1 (fromEnd b.2 (cb * x))
  mem_imp : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ j t ∈ ψ '' standardHalfDisc →
    (j = a.1 ∧ ∃ x ∈ Icc (0 : ℝ) 3, t = fromEnd a.2 (ca * x)) ∨
    (j = b.1 ∧ ∃ x ∈ Icc (0 : ℝ) 3, t = fromEnd b.2 (cb * x)) ∨
    ∃ e : Bool, (j, e) ≠ a ∧ (j, e) ≠ b ∧ |t - endParam e| ≤ 1 / 3 ∧
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ j (endParam e)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2))

end Skein
