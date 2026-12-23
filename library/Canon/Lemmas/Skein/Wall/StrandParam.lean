/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.StandardPicture
import Canon.Lemmas.Skein.TangleEnds

/-!
# Parametrisations with two standard strands

In the picture of an exchange of states at the boundary (`Skein.StatedTangle.IsStateExchange`)
the first tangle has two strands which end on the boundary.  A parametrisation of this tangle
has *standard strands* (`Skein.KRel.IsStrandParam`) when two of its rectangles leave two of
their ends along the two strands, with constant speeds and with the vertical transversals of the
strands, as far as `x₀ ≤ 5/2`.

## Main definitions

* `Skein.KRel.fromEnd e τ`: the lengthwise parameter of a rectangle at the distance `τ` from
  its end `e`.
* `Skein.KRel.IsStrandParam o ψ f c a ju jl eu el μu μl`: the parametrisation `(c, a)` has
  standard strands in the picture `(ψ, f)`: the rectangle `ju` leaves its end `eu` along the
  upper strand with speed `μu`, the rectangle `jl` leaves its end `el` along the lower strand
  with speed `μl`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- The lengthwise parameter of a rectangle at the distance `τ` from its end `e`: `τ` for the
end `t = 0` (`e = false`), `1 - τ` for the end `t = 1` (`e = true`). -/
def fromEnd (e : Bool) (τ : ℝ) : ℝ :=
  cond e (1 - τ) τ

@[simp]
theorem fromEnd_false (τ : ℝ) : fromEnd false τ = τ :=
  rfl

@[simp]
theorem fromEnd_true (τ : ℝ) : fromEnd true τ = 1 - τ :=
  rfl

/-- At the distance `0` from an end the parameter is the parameter of the end. -/
theorem fromEnd_zero (e : Bool) : fromEnd e 0 = endParam e := by
  cases e <;> simp [endParam]

/-- The parameter at a distance from an end is an involution: the distance from the end `e` of
the parameter at the distance `τ` from `e` is `τ`. -/
theorem fromEnd_fromEnd (e : Bool) (τ : ℝ) : fromEnd e (fromEnd e τ) = τ := by
  cases e <;> simp

/-- The distance `τ` from the other end is the distance `1 - τ` from the end. -/
theorem fromEnd_not (e : Bool) (τ : ℝ) : fromEnd (!e) τ = fromEnd e (1 - τ) := by
  cases e <;> simp

theorem fromEnd_mem_Icc (e : Bool) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    fromEnd e τ ∈ Icc (0 : ℝ) 1 := by
  cases e
  · exact hτ
  · exact ⟨by simp [hτ.2], by simp [hτ.1]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The parametrisation `(c, a)` of a boundary tangle has *standard strands* in the picture of
the chart `ψ` at the boundary and the change of heights `f`: inside the image of the standard
half-ball its bands are the two standard strands; the rectangle `ju` leaves its end `eu` along
the upper strand, `a ju (t, s)` at the distance `τ` from the end being the point of the strand
over `x₀ = μu τ` at the height `s / 4` above the middle line, as far as `x₀ ≤ 5/2`; and the
rectangle `jl` leaves its end `el` along the lower strand in the same way, with the speed
`μl`. -/
structure IsStrandParam (o : Manifold.Orientation I S)
    (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (ju jl : Fin m) (eu el : Bool) (μu μl : ℝ) : Prop where
  /-- The bands are a parametrisation of a boundary tangle of the surface. -/
  param : IsTangleParam I (I.boundary S) c a
  /-- The chart of the picture. -/
  chart : IsOrientedHalfDisc o ψ
  /-- The change of heights of the picture. -/
  height : IsHeightChange f
  /-- Inside the half-ball the bands are the two standard strands. -/
  inter : bandSystemSet c a ∩ Prod.map ψ f '' standardHalfBall =
    Prod.map ψ f '' (endStrands ∩ standardHalfBall)
  /-- The upper strand is run through as far as `x₀ = 5/2` before the rectangle ends. -/
  speed_upper : 5 / 2 ≤ μu
  /-- The lower strand is run through as far as `x₀ = 5/2` before the rectangle ends. -/
  speed_lower : 5 / 2 ≤ μl
  /-- The rectangle `ju` leaves its end `eu` along the upper strand. -/
  upper : ∀ τ ∈ Icc (0 : ℝ) (5 / 2 / μu), ∀ s ∈ Icc (-1 : ℝ) 1,
    a ju (fromEnd eu τ, s) = upperStrand ψ f (μu * τ, s)
  /-- The rectangle `jl` leaves its end `el` along the lower strand. -/
  lower : ∀ τ ∈ Icc (0 : ℝ) (5 / 2 / μl), ∀ s ∈ Icc (-1 : ℝ) 1,
    a jl (fromEnd el τ, s) = lowerStrand ψ f (μl * τ, s)

end Skein.KRel
