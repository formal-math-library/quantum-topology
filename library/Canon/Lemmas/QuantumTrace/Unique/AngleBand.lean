/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.DiagramCrossing
import Canon.Lemmas.Skein.Wall.GermOfTangle

/-!
# Bands over a diagram which turn against the vertical

The bands of a stated tangle whose cores lie over a diagram (`Skein.IsCoreDiagram`) need not be
vertical: along each core the transversal direction turns against the vertical.  This file
fixes the vocabulary of the normal form through which such a tangle is made vertical over a
diagram with curls: the band over a curve of barycentric coordinates whose transversal makes a
prescribed angle with the vertical, the angle being measured towards the quarter turn of the
velocity of the curve in the plane of barycentric coordinates; the data of such bands over a
diagram, with the number of full turns of every component; and the chart of a window of a curve
of a diagram in which one full turn is traded for a curl.

## Main definitions

* `Skein.baryTurn v`: the quarter turn of a direction of the plane of barycentric coordinates.
* `Skein.angleShadow y φ`, `Skein.angleBand lam f y η φ`: the band over the curve `y` of the
  face `f` with the heights `η` whose transversal makes the angle `φ` with the vertical.
* `Skein.loopAngleBands`, `Skein.arcAngleBands`: these bands over the curves of a diagram.
* `Skein.IsTwistData lam g y f x ηc ηa φc φa kc ka`: heights and angles over a diagram whose
  bands form a germ of a tangle, the component `k` making `kc i`, `ka j` full turns.
* `Skein.twistTotal kc ka`: the total number of full turns.
* `Skein.twistRamp`: a smooth ramp from `0` to `2 π` along `[-2, 2]`.
* `Skein.IsWindowChart y x κ k₀ s₀ ℓ`: the map `κ` of the plane to the plane of barycentric
  coordinates is a chart along a window of the curve `k₀` of a diagram, met by no other piece
  of the diagram.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}

/-- The *quarter turn* of a direction `v` of the plane of barycentric coordinates (a vector
whose coordinates add up to zero): the vector with the coordinates `v (i + 2) - v (i + 1)`.
Its coordinates add up to zero again, and in the coordinates `(b₁, b₂)` of the plane the pair
`(v, baryTurn v)` has the positive determinant `2 (v₁² + v₁ v₂ + v₂²)`. -/
def baryTurn (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => v (i + 2) - v (i + 1)

/-- The shadow of the band over the curve `y` of barycentric coordinates whose transversal
makes the angle `φ` with the vertical: the point `y τ` moved along the quarter turn of the
velocity by the clamped transversal variable times the sine of the angle, scaled by the
product of the coordinates of `y τ` so that the point stays in the ideal triangle, with the
same vanishing coordinates. -/
def angleShadow (y : ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  y p.1 + (KRel.bandClamp p.2 * Real.sin (φ p.1) * (y p.1 0 * y p.1 1 * y p.1 2) /
    (4 * (1 + ∑ i, deriv y p.1 i ^ 2))) • baryTurn (deriv y p.1)

/-- The band over the curve `y` of the face `f`, with the heights `η` along the core, whose
transversal makes the angle `φ` with the vertical: at the parameter `(τ, s)` it is the point of
the face with the barycentric coordinates `angleShadow y φ (τ, s)`, at the height
`η τ + s cos (φ τ)`.  Where the sine of the angle vanishes and its cosine is `1` this is the
vertical band of half-width `1` over the curve. -/
def angleBand (lam : Surface.IdealTriangulation S F E) (f : F) (y : ℝ → Fin 3 → ℝ)
    (η φ : ℝ → ℝ) (p : ℝ × ℝ) : S × ℝ :=
  (lam.arcCurve f (fun _ => angleShadow y φ p) 0, η p.1 + p.2 * Real.cos (φ p.1))

/-- The bands over the closed curves of a diagram with the heights `ηc i` whose transversals
make the angles `φc i` with the vertical. -/
def loopAngleBands (lam : Surface.IdealTriangulation S F E) (g : Fin n → F)
    (y : Fin n → ℝ → Fin 3 → ℝ) (ηc φc : Fin n → ℝ → ℝ) : Fin n → ℝ × ℝ → S × ℝ :=
  fun i => angleBand lam (g i) (y i) (ηc i) (φc i)

/-- The bands over the arcs of a diagram with the heights `ηa j` whose transversals make the
angles `φa j` with the vertical. -/
def arcAngleBands (lam : Surface.IdealTriangulation S F E) (f : Fin m → F)
    (x : Fin m → ℝ → Fin 3 → ℝ) (ηa φa : Fin m → ℝ → ℝ) : Fin m → ℝ × ℝ → S × ℝ :=
  fun j => angleBand lam (f j) (x j) (ηa j) (φa j)

/-- The heights `ηc`, `ηa` and the angles `φc`, `φa` are *twist data* over the diagram of the
closed curves `y i` and the arcs `x j`, with the numbers of full turns `kc i` and `ka j`: the
heights and the angles are smooth, the heights of the closed curves have the period `1` and
their angles increase by `kc i` full turns over a period, the angle of the arc `j` vanishes
near its first end and is `ka j` full turns near its last end, and the bands over the curves
with these heights and angles form a germ of a tangle of the surface. -/
structure IsTwistData [ChartedSpace (EuclideanHalfSpace 2) S]
    (lam : Surface.IdealTriangulation S F E) (g : Fin n → F) (y : Fin n → ℝ → Fin 3 → ℝ)
    (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ) (ηc : Fin n → ℝ → ℝ) (ηa : Fin m → ℝ → ℝ)
    (φc : Fin n → ℝ → ℝ) (φa : Fin m → ℝ → ℝ) (kc : Fin n → ℤ) (ka : Fin m → ℤ) : Prop where
  isTangleDiagram : IsTangleDiagram lam g y f x
  contDiff_loopHeight : ∀ i, ContDiff ℝ ∞ (ηc i)
  loopHeight_add_one : ∀ i τ, ηc i (τ + 1) = ηc i τ
  contDiff_arcHeight : ∀ j, ContDiff ℝ ∞ (ηa j)
  contDiff_loopAngle : ∀ i, ContDiff ℝ ∞ (φc i)
  loopAngle_add_one : ∀ i τ, φc i (τ + 1) = φc i τ + kc i * (2 * Real.pi)
  contDiff_arcAngle : ∀ j, ContDiff ℝ ∞ (φa j)
  arcAngle_ends : ∀ j, ∃ δ : ℝ, 0 < δ ∧ (∀ τ ≤ δ, φa j τ = 0) ∧
    ∀ τ, 1 - δ ≤ τ → φa j τ = ka j * (2 * Real.pi)
  isTangleGerm : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S) (loopAngleBands lam g y ηc φc)
    (arcAngleBands lam f x ηa φa)

/-- The total number of full turns of twist data: the sum of the absolute values of the numbers
of full turns of the components. -/
def twistTotal (kc : Fin n → ℤ) (ka : Fin m → ℤ) : ℕ :=
  ∑ i, (kc i).natAbs + ∑ j, (ka j).natAbs

/-- A smooth ramp of one full turn: `0` up to `-2`, `2 π` from `2` on. -/
def twistRamp (x : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition ((x + 2) / 4)

/-- The map `κ` of the plane to the plane of barycentric coordinates is a *chart along a
window* of the curve `k₀` of the diagram, about the time `s₀` and of the scale `ℓ`: it is
smooth, and on the rectangle `[-4, 4] × [-3, 3]` it is injective with a positive Jacobian and
has its values in the open triangle; the first axis of the rectangle is the piece of the curve
`k₀` about `s₀`, run at the constant speed `ℓ`, and no other point of the diagram lies in the
image of the rectangle; the window of times `[s₀ - 4 ℓ, s₀ + 4 ℓ]` lies inside `(0, 1)`, also
for a closed curve. -/
structure IsWindowChart (y : Fin n → ℝ → Fin 3 → ℝ) (x : Fin m → ℝ → Fin 3 → ℝ)
    (κ : ℝ × ℝ → Fin 3 → ℝ) (k₀ : Fin n ⊕ Fin m) (s₀ ℓ : ℝ) : Prop where
  pos_scale : 0 < ℓ
  window : 0 < s₀ - 4 * ℓ ∧ s₀ + 4 * ℓ < 1
  contDiff : ContDiff ℝ ∞ κ
  injOn : InjOn κ (Icc (-4 : ℝ) 4 ×ˢ Icc (-3 : ℝ) 3)
  pos : ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-3 : ℝ) 3, ∀ i, 0 < κ (u, v) i
  sum_eq : ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-3 : ℝ) 3,
    κ (u, v) 0 + κ (u, v) 1 + κ (u, v) 2 = 1
  jac_pos : ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-3 : ℝ) 3, 0 < planeJac κ (u, v)
  axis : ∀ u ∈ Icc (-4 : ℝ) 4, κ (u, 0) = diagramCurve y x k₀ (s₀ + ℓ * u)
  column : ∀ (k : Fin n ⊕ Fin m) (τ : ℝ), τ ∈ diagramDom n m k →
    ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-3 : ℝ) 3, diagramCurve y x k τ = κ (u, v) →
      v = 0 ∧ KRel.SameParam k k₀ τ (s₀ + ℓ * u)

end Skein
