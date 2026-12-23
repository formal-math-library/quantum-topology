/-
Charts at the crossings of a diagram over a triangulated surface, and the heights near them.
-/
import Canon.Lemmas.QuantumTrace.Unique.Diagram

/-!
# Charts at the crossings of a diagram

The skein relation at a crossing of a diagram of a stated tangle over a triangulated surface
(`Skein.IsTangleDiagram`) is the skein relation of the standard crossing of ribbons in an
oriented ball of the thickened surface.  This file fixes the vocabulary of that step, for
diagrams all of whose curves lie in one face: a chart of the plane of barycentric coordinates
in which the two branches through the crossing are the two coordinate axes, and the heights of
the standard crossing over the two branches.

## Main definitions

* `Skein.planeJac κ q`: the Jacobian determinant of a map of the plane to the plane of
  barycentric coordinates.
* `Skein.IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂`: the map `κ` is a chart at the crossing of
  the curve `k₁` at the time `τ₁` with the curve `k₂` at the time `τ₂`, in which the two
  branches are the coordinate axes, run at the speeds `c₁` and `c₂`.
* `Skein.IsHillAt`: the heights over the two branches are those of the standard crossing of
  ribbons.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {n m : ℕ}

/-- The Jacobian determinant at `q` of a map `κ` of the plane to the plane of barycentric
coordinates, in the plane coordinates `1` and `2` of the triangle. -/
def planeJac (κ : ℝ × ℝ → Fin 3 → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ κ q (1, 0) 1 * fderiv ℝ κ q (0, 1) 2 - fderiv ℝ κ q (1, 0) 2 * fderiv ℝ κ q (0, 1) 1

/-- The map `κ` of the plane to the plane of barycentric coordinates is a *chart at the
crossing* of the curve `k₁` of the diagram at the time `τ₁` with the curve `k₂` at the time
`τ₂`, for a diagram all of whose curves lie in one face: it is smooth, and on the square
`[-4, 4] × [-4, 4]` it is injective and has its values in the open triangle; the first axis of
the square is the piece of the curve `k₁` about `τ₁`, run at the constant speed `c₁ ≠ 0`, and
the second axis the piece of the curve `k₂` about `τ₂`, run at the speed `c₂ = ± c₁`; the two
pieces do not reach the ends of an arc; and the curves of the diagram meet the image of the
square in these two pieces only. -/
structure IsCrossingChart (y : Fin n → ℝ → Fin 3 → ℝ) (x : Fin m → ℝ → Fin 3 → ℝ)
    (κ : ℝ × ℝ → Fin 3 → ℝ) (k₁ k₂ : Fin n ⊕ Fin m) (τ₁ τ₂ c₁ c₂ : ℝ) : Prop where
  mem₁ : τ₁ ∈ diagramDom n m k₁
  mem₂ : τ₂ ∈ diagramDom n m k₂
  ne : (k₁, τ₁) ≠ (k₂, τ₂)
  speed_ne : c₁ ≠ 0
  speed : c₂ = c₁ ∨ c₂ = -c₁
  contDiff : ContDiff ℝ ∞ κ
  injOn : InjOn κ (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4)
  pos : ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-4 : ℝ) 4, ∀ i, 0 < κ (u, v) i
  sum_eq : ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-4 : ℝ) 4,
    κ (u, v) 0 + κ (u, v) 1 + κ (u, v) 2 = 1
  axis₁ : ∀ u ∈ Icc (-4 : ℝ) 4, κ (u, 0) = diagramCurve y x k₁ (τ₁ + c₁ * u)
  axis₂ : ∀ v ∈ Icc (-4 : ℝ) 4, κ (0, v) = diagramCurve y x k₂ (τ₂ + c₂ * v)
  window₁ : k₁.isRight → 0 < τ₁ - 4 * |c₁| ∧ τ₁ + 4 * |c₁| < 1
  window₂ : k₂.isRight → 0 < τ₂ - 4 * |c₂| ∧ τ₂ + 4 * |c₂| < 1
  column : ∀ (k : Fin n ⊕ Fin m) (τ : ℝ), τ ∈ diagramDom n m k →
    ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-4 : ℝ) 4, diagramCurve y x k τ = κ (u, v) →
      (v = 0 ∧ KRel.SameParam k k₁ τ (τ₁ + c₁ * u)) ∨
        (u = 0 ∧ KRel.SameParam k k₂ τ (τ₂ + c₂ * v))

/-- The heights are those of the *standard crossing of ribbons*, scaled by `ρ` about the height
`h₀`, at the crossing of the curve `k₁` at the time `τ₁` with the curve `k₂` at the time `τ₂`:
over the first branch, run at the speed `c₁`, the height is `h₀ + ρ * hill u` at the chart
distance `u` from the crossing, and over the second branch it is `h₀ - ρ * hill u`, for `u` in
`[-3, 3]`; so the first branch passes over the second. -/
def IsHillAt (ηc : Fin n → ℝ → ℝ) (ηa : Fin m → ℝ → ℝ) (k₁ k₂ : Fin n ⊕ Fin m)
    (τ₁ τ₂ c₁ c₂ h₀ ρ : ℝ) : Prop :=
  ∀ u ∈ Icc (-3 : ℝ) 3, diagramHeight ηc ηa k₁ (τ₁ + c₁ * u) = h₀ + ρ * hill u ∧
    diagramHeight ηc ηa k₂ (τ₂ + c₂ * u) = h₀ - ρ * hill u

end Skein
