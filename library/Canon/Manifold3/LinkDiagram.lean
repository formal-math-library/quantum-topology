/-
Heegaard diagrams with two kinds of basepoints that are compatible with an oriented link.
-/
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Knot.Basic

/-!
# Heegaard diagrams of links

An oriented link in a three-manifold is presented by a Heegaard diagram with `k` basepoints `w`
and `k` basepoints `z`.  The link crosses the Heegaard surface at these `2 k` points, from the
lower to the upper handlebody at the points `w` and back at the points `z`, and in each
handlebody it is a family of `k` unknotted arcs, which can be pushed into the surface without
meeting the circles of that handlebody.  The number of basepoints of each kind is at least the
number of components of the link; when the two numbers agree every component carries one
basepoint of each kind, which is the kind of diagram from which link Floer homology is defined.

## Main definitions

* `Manifold3.IsLinkDiagram g k H₁ H₂ α β w z L`: the circles and the two families of basepoints
  form a Heegaard diagram compatible with the oriented link `L`.

For a knot this is `Manifold3.IsKnotDiagram`.
-/

open Set Topology

open scoped Manifold

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The lower circles `α`, the upper circles `β` and the basepoints `w` and `z` form a
*Heegaard diagram compatible with the oriented link `L`*, with `2 k` basepoints and of genus
`g`, on the Heegaard splitting `(H₁, H₂)` of `M`.

The conditions are the following.  The circles together with the points `w`, and also together
with the points `z`, are a pointed Heegaard diagram with `k` basepoints: each piece of the
surface cut along the lower circles, and each piece of the surface cut along the upper circles,
contains one point of `w` and one point of `z`.  The two kinds of basepoints have no point in
common.  The link and the Heegaard surface meet in the basepoints and nowhere else.  A component
of the link runs through each point of `w`, where it leaves the lower handlebody `H₁` and enters
the upper handlebody `H₂`, and through each point of `z`, where it comes back from `H₂` to `H₁`.
In `H₁` there are `k` pairwise disjoint embedded discs away from the lower circles, each with
boundary made of an arc of the link and an arc of the surface and touching the link and the
surface nowhere else, and the arcs of the link on these discs are all of the link in `H₁`.  In
`H₂` there are `k` such discs away from the upper circles.

So the link is recovered from the diagram: the basepoints are joined in pairs by `k` arcs of the
surface that avoid the lower circles, pushed into `H₁`, and by `k` arcs of the surface that
avoid the upper circles, pushed into `H₂`; the link is oriented from `z` to `w` along the first
arcs and from `w` to `z` along the second.  The number `l` of components of the link is not
fixed by `k`, and a component may carry several basepoints of each kind.

See more: manolescu-ozsvath-sarkar-combinatorial p.6 ; manolescu-ozsvath-sarkar-combinatorial p.7
Convention: the diagram is given by attaching circles on a Heegaard splitting of the ambient space, and compatibility is stated through discs that push the arcs of the link in each handlebody into the surface off the circles of that handlebody; the surface is oriented as the boundary of `H₁`, so `w` is where the link leaves `H₁`; the two families of basepoints are numbered independently of each other and of the components of the link. -/
structure IsLinkDiagram [T2Space M] (g k : ℕ) {l : ℕ} (H₁ H₂ : Set M)
    (α β : Fin (g + k - 1) → Circle → M) (w z : Fin k → M) (L : Knot.Link I M l) : Prop where
  /-- With either family of basepoints the circles form a pointed Heegaard diagram. -/
  isPointed : IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧ IsPointedHeegaardDiagram g k H₁ H₂ α β z
  /-- Through every point of `w` a component of the link passes from the lower to the upper
  handlebody, and through every point of `z` from the upper to the lower handlebody. -/
  crosses : ∀ i, ∃ (c d : Fin l) (s t ε : ℝ), 0 < ε ∧ L c s = w i ∧ L d t = z i ∧
    ∀ u ∈ Ioo 0 ε, L c (s - u) ∉ H₂ ∧ L c (s + u) ∉ H₁ ∧ L d (t - u) ∉ H₁ ∧ L d (t + u) ∉ H₂
  /-- No point is a basepoint of both kinds. -/
  disjoint_basepoints : Disjoint (range w) (range z)
  /-- The link meets the Heegaard surface exactly in the basepoints. -/
  carrier_inter : L.carrier ∩ (H₁ ∩ H₂) = range w ∪ range z
  /-- In the lower handlebody the link consists of `k` arcs, each of which bounds a disc together
  with an arc of the surface off the lower circles. -/
  lower_arcs : ∃ D : Fin k → Metric.closedBall (0 : ℂ) 1 → M,
    (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ H₁ \ circleSet α) ∧
    (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
    (∀ i (x : Metric.closedBall (0 : ℂ) 1), D i x ∈ H₂ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
    (∀ i (x : Metric.closedBall (0 : ℂ) 1),
      D i x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
    L.carrier ∩ H₁ ⊆ ⋃ i, range (D i)
  /-- In the upper handlebody the link consists of `k` arcs, each of which bounds a disc together
  with an arc of the surface off the upper circles. -/
  upper_arcs : ∃ D : Fin k → Metric.closedBall (0 : ℂ) 1 → M,
    (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ H₂ \ circleSet β) ∧
    (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
    (∀ i (x : Metric.closedBall (0 : ℂ) 1), D i x ∈ H₁ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
    (∀ i (x : Metric.closedBall (0 : ℂ) 1),
      D i x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
    L.carrier ∩ H₂ ⊆ ⋃ i, range (D i)

end Manifold3
