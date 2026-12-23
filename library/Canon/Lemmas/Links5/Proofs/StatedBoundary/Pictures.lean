/-
The pictures of the boundary relations in a given chart and at given heights.
-/
import Canon.Lemmas.Skein.Wall.StandardRibbon
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.MatchedPush

/-!
# The pictures of the boundary relations

An exchange of states, and the union with a trivial arc, are given by standard pictures in a chart
at the boundary, moved by a change of heights.  Here the chart and the change of heights are named.

## Main definitions

* `Links5.IsExchangeIn ψ f μ ν T₁ T₂ T₃`: the tangles are related by an exchange of states in the
  picture of `ψ` and `f`.
* `Links5.IsArcUnionIn ψ f μ ν T T'`: the tangle `T'` is `T` with the trivial arc of the picture.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The change of heights that puts the pictures in the middle of the interval `(0, 1)`. -/
def slotHeight (h : ℝ) : ℝ := 1 / 2 + h / 16

theorem isHeightChange_slotHeight : IsHeightChange slotHeight := by
  have h : ∀ t, HasDerivAt slotHeight (1 / 16) t := fun t =>
    ((hasDerivAt_id t).div_const 16).const_add (1 / 2)
  refine ⟨contDiff_const.add (contDiff_id.div_const 16), fun t => ?_⟩
  rw [(h t).deriv]
  norm_num

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The tangles `T₁`, `T₂`, `T₃` are related by an exchange of states in the picture given by the
chart `ψ` and the change of heights `f`. -/
structure IsExchangeIn (ψ : EuclideanHalfSpace 2 → F) (f : ℝ → ℝ) (μ ν : ℤˣ)
    (T₁ T₂ T₃ : StatedSurfaceTangle (𝓡∂ 2) F) : Prop where
  /-- The first tangle has two strands in the half-ball. -/
  strands : T₁.1.1 ∩ Prod.map ψ f '' standardHalfBall =
    Prod.map ψ f '' (endStrands ∩ standardHalfBall)
  /-- The third tangle has a cap in the half-ball. -/
  cap : T₃.1.1 ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (endCap ∩ standardHalfBall)
  /-- Outside the half-ball the two tangles coincide. -/
  outside : T₁.1.1 \ Prod.map ψ f '' standardHalfBall = T₃.1.1 \ Prod.map ψ f '' standardHalfBall
  /-- The first two tangles have the same bands. -/
  bands : T₂.1.1 = T₁.1.1
  /-- The two ends are consecutive. -/
  gap : NoEndBetween (𝓡∂ 2) T₃.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd)
  /-- The states of the first tangle. -/
  states : T₁.1.2 =
    addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν
  /-- The states of the second tangle. -/
  states' : T₂.1.2 =
    addEnds T₃.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ν μ

/-- The tangle `T'` is `T` with a trivial arc at the boundary, in the picture given by the chart `ψ`
and the change of heights `f`. -/
structure IsArcUnionIn (ψ : EuclideanHalfSpace 2 → F) (f : ℝ → ℝ) (μ ν : ℤˣ)
    (T T' : StatedSurfaceTangle (𝓡∂ 2) F) : Prop where
  /-- The half-ball misses the first tangle. -/
  disjoint : Disjoint (Prod.map ψ f '' standardHalfBall) T.1.1
  /-- The two ends are consecutive. -/
  gap : NoEndBetween (𝓡∂ 2) T.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd)
  /-- The bands of the second tangle. -/
  bands : T'.1.1 = T.1.1 ∪ Prod.map ψ f '' returnArc
  /-- The states of the second tangle. -/
  states : T'.1.2 =
    addEnds T.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν

variable {o : Manifold.Orientation (𝓡∂ 2) F} {μ ν : ℤˣ}
  {T T' T₁ T₂ T₃ : StatedSurfaceTangle (𝓡∂ 2) F}

theorem isStateExchange_iff : StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃ ↔
    ∃ ψ f, IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧ IsExchangeIn ψ f μ ν T₁ T₂ T₃ := by
  refine ⟨fun ⟨ψ, f, hψ, hf, h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨ψ, f, hψ, hf, h1, h2, h3, h4, h5, h6, h7⟩, fun ⟨ψ, f, hψ, hf, h⟩ =>
    ⟨ψ, f, hψ, hf, h.strands, h.cap, h.outside, h.bands, h.gap, h.states, h.states'⟩⟩

theorem isTrivialArcUnion_iff : StatedTangle.IsTrivialArcUnion o μ ν T T' ↔
    ∃ ψ f, IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧ IsArcUnionIn ψ f μ ν T T' :=
  ⟨fun ⟨ψ, f, hψ, hf, h1, h2, h3, h4⟩ => ⟨ψ, f, hψ, hf, h1, h2, h3, h4⟩,
    fun ⟨ψ, f, hψ, hf, h⟩ => ⟨ψ, f, hψ, hf, h.disjoint, h.gap, h.bands, h.states⟩⟩

end Links5
