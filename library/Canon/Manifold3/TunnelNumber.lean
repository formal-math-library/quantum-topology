/-
Tunnel systems and the tunnel number of a knot in a smooth three-manifold.
-/
import Canon.Knot.Tube
import Canon.Manifold3.SmoothHandlebody
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.ENat.Lattice

/-!
# Tunnels and the tunnel number of a knot

Let `K` be a knot and `τ₁, …, τ_t` be arcs which meet `K` in their end points.  A regular
neighbourhood of the graph `K ∪ τ₁ ∪ ⋯ ∪ τ_t` is a closed tube around `K` together with tubes
around the parts of the arcs outside it, with the corners rounded.  Near the part of one arc
outside the tube around `K` we use a chart `ℝ³ → M` in which the tube around `K` is `1 ≤ |z|`, the
part of the arc is the segment `|z| ≤ 1` of the axis, and the rounded union is a fixed model.

## Main definitions

* `Manifold3.tunnelModel`: the union of `1 ≤ |z|` with a rounded tube about the axis.
* `Knot.Link.IsTunnelNeighbourhood K τ N`: the arcs `τ` are disjoint arcs with their end points on
  the knot `K`, and `N` is a regular neighbourhood of their union with `K`.
* `Knot.Link.tunnelNumber K`: the least number of arcs for which the closure of the complement of
  such a neighbourhood is a handlebody.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold3

/-- The region of `ℝ³` with `1 ≤ z² + 2 (1 - χ (x² + y²))`, `χ` the smooth transition from `0` to
`1`.  It is `1 ≤ |z|` away from the cylinder `x² + y² < 1` and contains a neighbourhood of the
whole axis, so it is the union of `1 ≤ |z|` and a tube about the segment `|z| ≤ 1` of the axis,
with the corners rounded. -/
def tunnelModel : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | 1 ≤ q 2 ^ 2 + 2 * (1 - Real.smoothTransition (q 0 ^ 2 + q 1 ^ 2))}

end Manifold3

namespace Knot.Link

open Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The arcs `τ i : [0, 1] → M` are pairwise disjoint arcs, each meeting the knot `K` exactly in
its two end points, and `N` is a regular neighbourhood, in a normal form, of the union of `K` with
the arcs.  In a closed three-manifold the normal form costs nothing: if the exterior of some regular
neighbourhood of `K` with any disjoint smooth arcs is a handlebody, then so is that of one in normal
form, `Checks.Tunnels.IsArcSystem.exists_isTunnelNeighbourhood`; and conversely,
`Checks.Tunnels.exists_isSmoothRegularNeighbourhood_isSmoothHandlebody`.

Convention: the regular neighbourhood of a knot with disjoint attached arcs, in a normal form: a tube around the knot, arcs straight inside it, and rounded tubes around their outer parts; no condition on the exterior. 

In a closed oriented three-manifold, disjoint smooth arcs that meet `K` exactly in their end points
and are not tangent to it there have such a neighbourhood:
`Checks.Tunnels.IsSmoothSystem.exists_isTunnelNeighbourhood`.

For some tubular neighbourhood `T` of `K` and some charts `φ i : ℝ³ → M`, diffeomorphisms onto
pairwise disjoint open sets: the closed tube is `1 ≤ |z|` in each chart; the `i`-th arc is the
union of the image of the segment `|z| ≤ 1` of the axis of the `i`-th chart and two radial
segments of meridian discs of the closed tube, which run from `K` to the boundary torus; and `N`
is the union of the closed tube and the images of `Manifold3.tunnelModel`.

Everything is smooth, and only the values of `τ i` on `[0, 1]` matter.  Nothing is asked of the
exterior of `N`: that it be a handlebody is the condition in `Knot.Link.tunnelNumber`.

See more: standard textbooks -/
def IsTunnelNeighbourhood (K : Knot.Link (𝓡 3) M 1) {t : ℕ} (τ : Fin t → ℝ → M) (N : Set M) :
    Prop :=
  (∀ i, ContinuousOn (τ i) (Icc 0 1) ∧ InjOn (τ i) (Icc 0 1) ∧
    Icc (0 : ℝ) 1 ∩ τ i ⁻¹' range (K 0) = {0, 1}) ∧
  Pairwise (fun i j => Disjoint (τ i '' Icc 0 1) (τ j '' Icc 0 1)) ∧
  ∃ (T : Knot.Tube K) (φ : Fin t → EuclideanSpace ℝ (Fin 3) → M),
    (∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ i) ∧ Function.Injective (φ i)) ∧
    Pairwise (fun i j => Disjoint (range (φ i)) (range (φ j))) ∧
    (∀ i, φ i ⁻¹' T.closedTube = {q | 1 ≤ |q 2|}) ∧
    (∀ i, ∃ (a b : ℝ) (v w : ℂ), ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      τ i '' Icc 0 1 = φ i '' {q | q 0 = 0 ∧ q 1 = 0 ∧ |q 2| ≤ 1} ∪
        ((fun r : ℝ => T 0 (a, (r : ℂ) * v)) '' Icc 0 1 ∪
          (fun r : ℝ => T 0 (b, (r : ℂ) * w)) '' Icc 0 1)) ∧
    N = T.closedTube ∪ ⋃ i, φ i '' tunnelModel

/-- The **tunnel number** of the knot `K`: the least `t ≥ 0` for which there are `t` pairwise
disjoint arcs, each meeting `K` exactly in its two end points, such that the closure of the
complement of a regular neighbourhood of the union of `K` with the arcs is a handlebody,
necessarily of genus `t + 1`.  In a closed three-manifold the arcs may be any smooth arcs, the
neighbourhoods any smooth regular neighbourhoods and the genus any number:
`Checks.Tunnels.tunnelNumber_eq`.

See more: standard textbooks
Convention: ⊤ if no such arcs exist; the genus t + 1, forced for a knot in the 3-sphere, is part of the condition; smooth knots and handlebodies; the arcs are straight inside a tube around the knot (no restriction up to isotopy), the regular neighbourhood is this tube with rounded tubes around them. -/
def tunnelNumber [IsManifold (𝓡 3) ∞ M] [T2Space M] (K : Knot.Link (𝓡 3) M 1) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : ∃ (τ : Fin t → ℝ → M) (N : Set M),
    K.IsTunnelNeighbourhood τ N ∧ IsSmoothHandlebody (t + 1) (closure Nᶜ)), (t : ℕ∞)

end Knot.Link
