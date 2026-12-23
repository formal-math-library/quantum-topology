/-
Null-homologous knots and Heegaard diagrams compatible with a knot.
-/
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Knot.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Heegaard diagrams of knots

A knot in a three-manifold is presented by a Heegaard diagram with two kinds of basepoints.
The knot meets the Heegaard surface in `2 k` points, at which it passes from one handlebody to
the other; in each handlebody it consists of `k` unknotted arcs that can be pushed into the
surface away from the circles of that handlebody.

## Main definitions

* `Knot.Link.IsNullHomologous K`: the knot `K` is trivial in the first homology of the ambient
  space.
* `Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K`: the circles and the two families of basepoints
  form a Heegaard diagram compatible with the knot `K`.
-/

open Set Topology

open scoped Manifold

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The loop of a knot: the closed path `t ↦ K (2 π t)`, for `t` from `0` to `1`, based at the
point of parameter `0`. -/
noncomputable def loop (K : Link I M 1) : Path (K 0 0) (K 0 0) where
  toFun t := K 0 (2 * Real.pi * t)
  continuous_toFun := (K.contMDiff 0).continuous.comp (by fun_prop)
  source' := by simp
  target' := by
    have h := K.periodic 0 0
    simpa using h

/-- The knot `K` is *null-homologous* in the space `M`: its class in the first homology of `M`
is zero.  The first homology of the path component of the knot is the abelianisation of the
fundamental group at a point of the knot, and the condition says that the class there of the
loop of the knot is trivial.

See more: sarkar-wang-algorithm-heegaard-floer p.2
Convention: first homology with integer coefficients is taken as the abelianised fundamental group at the point of parameter 0 of the knot, which is the first homology of the path component of the knot. -/
def IsNullHomologous (K : Link I M 1) : Prop :=
  Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk K.loop)) = 1

end Link

end Knot

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The lower circles `α`, the upper circles `β` and the two families of basepoints `w` and `z`
form a *Heegaard diagram compatible with the knot `K`*, of genus `g` with `k` basepoints of each
kind, on the Heegaard splitting `(H₁, H₂)` of `M`.

This means: with either family of basepoints the circles form a pointed Heegaard diagram, so
every component of the surface without the lower circles, and every component of the surface
without the upper circles, holds exactly one point of `w` and exactly one point of `z`; no
point is a basepoint of both kinds; the knot meets the Heegaard surface exactly in the `2 k`
basepoints; at every point of `w` the knot passes from the lower handlebody `H₁` to the upper
handlebody `H₂`, and at every point of `z` from `H₂` to `H₁`; and in each handlebody the knot
consists of `k` unknotted arcs pushed off the surface away from the circles of that handlebody:
there are `k` disjoint discs embedded in `H₁`, each bounded by an arc of the knot and an arc of
the surface that meets no lower circle and meeting the surface and the knot only along these
arcs, which together contain all of the knot in `H₁`; and likewise in `H₂`, with the upper
circles.

So the knot is obtained by joining the basepoints by arcs of the surface off the lower circles,
pushed into `H₁`, and by arcs off the upper circles, pushed into `H₂`.  This is the description
of the diagrams that come from a self-indexing Morse function with `k` minima and `k` maxima and
a gradient-like flow for which the knot is a union of flow lines through all minima and maxima:
the two flow lines from a minimum to the surface form such an arc, and the flow sweeps out its
disc from an arc of the surface that joins their end points off the lower circles.

See more: manolescu-ozsvath-sarkar-combinatorial p.6 ; manolescu-ozsvath-sarkar-combinatorial p.7
See more: sarkar-wang-algorithm-heegaard-floer p.3
Convention: compatibility is stated with attaching circles: the knot consists of arcs in the two handlebodies, each pushed off an arc of the surface that misses the circles of that handlebody, not through a Morse function; the surface is oriented as the boundary of `H₁`, so `w` is where the knot leaves `H₁`. -/
structure IsKnotDiagram [T2Space M] (g k : ℕ) (H₁ H₂ : Set M)
    (α β : Fin (g + k - 1) → Circle → M) (w z : Fin k → M) (K : Knot.Link I M 1) : Prop where
  /-- With either family of basepoints the circles form a pointed Heegaard diagram. -/
  isPointed : IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧ IsPointedHeegaardDiagram g k H₁ H₂ α β z
  /-- At every point of `w` the knot passes from the lower to the upper handlebody, and at
  every point of `z` from the upper to the lower handlebody. -/
  crosses : ∀ i, ∃ s t ε : ℝ, 0 < ε ∧ K 0 s = w i ∧ K 0 t = z i ∧ ∀ u ∈ Ioo 0 ε,
    K 0 (s - u) ∉ H₂ ∧ K 0 (s + u) ∉ H₁ ∧ K 0 (t - u) ∉ H₁ ∧ K 0 (t + u) ∉ H₂
  /-- No point is a basepoint of both kinds. -/
  disjoint_basepoints : Disjoint (range w) (range z)
  /-- The knot meets the Heegaard surface exactly in the basepoints. -/
  carrier_inter : K.carrier ∩ (H₁ ∩ H₂) = range w ∪ range z
  /-- In the lower handlebody the knot consists of `k` arcs, each of which bounds a disc together
  with an arc of the surface off the lower circles. -/
  lower_arcs : ∃ D : Fin k → Metric.closedBall (0 : ℂ) 1 → M,
    (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ H₁ \ circleSet α) ∧
    (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
    (∀ i (x : Metric.closedBall (0 : ℂ) 1), D i x ∈ H₂ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
    (∀ i (x : Metric.closedBall (0 : ℂ) 1),
      D i x ∈ K.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
    K.carrier ∩ H₁ ⊆ ⋃ i, range (D i)
  /-- In the upper handlebody the knot consists of `k` arcs, each of which bounds a disc together
  with an arc of the surface off the upper circles. -/
  upper_arcs : ∃ D : Fin k → Metric.closedBall (0 : ℂ) 1 → M,
    (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ H₂ \ circleSet β) ∧
    (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
    (∀ i (x : Metric.closedBall (0 : ℂ) 1), D i x ∈ H₁ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
    (∀ i (x : Metric.closedBall (0 : ℂ) 1),
      D i x ∈ K.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
    K.carrier ∩ H₂ ⊆ ⋃ i, range (D i)

end Manifold3
