import Canon.Lemmas.Skein.SLnCut.VertexShape

/-!
# Generic position of a web for a sweep of the wall

In the coordinates `(x, y, h)` of a window a web is generic for the sweep of the levels
`|x| ≤ δ` when the critical points of `x` on its circles and edges are nondegenerate, all
vertices are standard, so that their half-edges leave them with increasing `x`, and two such events
on one level are at one point.

## Main definitions

* `Skein.SLnCut.sweepEvents`, `Skein.SLnCut.IsSweepGeneric`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SLnCut

open Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {nC nE : ℕ}

/-- The events of the sweep of the levels `|x| ≤ δ` of the window `U`: the critical points of `x`
on the circles and edges and the ends of the edges, in coordinates. -/
def sweepEvents (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (δ : ℝ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q ∈ U ∧ |q 0| ≤ δ ∧ ((∃ i t, (c i t).proj = ψ q ∧ deriv (coordX ψ (c i)) t = 0) ∨
    (∃ j, ∃ t ∈ Ioo (0 : ℝ) 1, (e j t).proj = ψ q ∧ deriv (coordX ψ (e j)) t = 0) ∨
    ∃ x, (endFrame e x).proj = ψ q)}

/-- The circles `c` and edges `e` are generic for the sweep of the levels `|x| ≤ δ` of the
window `U`. -/
structure IsSweepGeneric (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (δ : ℝ)
    (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  /-- Critical points of `x` on circles are nondegenerate. -/
  circle : ∀ i t, (c i t).proj ∈ ψ '' U → |coordX ψ (c i) t| ≤ δ →
    deriv (coordX ψ (c i)) t = 0 → deriv (deriv (coordX ψ (c i))) t ≠ 0
  /-- Critical points of `x` on edges are nondegenerate. -/
  edge : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj ∈ ψ '' U → |coordX ψ (e j) t| ≤ δ →
    deriv (coordX ψ (e j)) t = 0 → deriv (deriv (coordX ψ (e j))) t ≠ 0
  /-- At a vertex `x` increases into the edges that start there. -/
  tail : ∀ j, (e j 0).proj ∈ ψ '' U → |coordX ψ (e j) 0| ≤ δ →
    0 < derivWithin (coordX ψ (e j)) (Icc 0 1) 0
  /-- At a vertex `x` increases into the edges that end there. -/
  head : ∀ j, (e j 1).proj ∈ ψ '' U → |coordX ψ (e j) 1| ≤ δ →
    derivWithin (coordX ψ (e j)) (Icc 0 1) 1 < 0
  /-- The vertices are standard. -/
  vertex : IsStandardVertices ψ U δ e
  /-- Two events on one level are at one point. -/
  levels : ∀ p ∈ sweepEvents ψ U δ c e, ∀ q ∈ sweepEvents ψ U δ c e, p 0 = q 0 → p = q

end Skein.SLnCut
