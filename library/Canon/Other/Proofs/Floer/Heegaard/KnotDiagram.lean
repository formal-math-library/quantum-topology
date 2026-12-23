import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Other.Proofs.Manifold.BoundaryOrientation
import Canon.Other.Proofs.Manifold.Morse.GradientLike
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Heegaard diagrams of knots in three-manifolds

A pointed Heegaard diagram with a second set of base points is a diagram of a knot in a closed
oriented three-manifold when it is read off from a self-indexing Morse function and a
gradient-like flow for which the knot is a union of flow lines.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

namespace PointedHeegaardDiagram

/-- The diagram `H`, with the surface placed in `M` by `ι`, is read off from the self-indexing
Morse function `f` and the gradient-like vector field `X`: the surface is the level `3/2`,
oriented as the boundary of the part below it; there are as many critical points of index `0`,
and of index `3`, as base points; the alpha circles are the points of the surface that flow down
to the points of index one, one circle for each, and the beta circles those that flow up to the
points of index two. -/
def IsMorseDiagram (H : PointedHeegaardDiagram) (M : ClosedOrientedManifold 3)
    (f : M.carrier → ℝ) (X : M.carrier → EuclideanSpace ℝ (Fin 3))
    (ι : H.surface → M.carrier) : Prop :=
  IsSelfIndexing 3 f ∧ IsGradientLike f X ∧
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι ∧ range ι = f ⁻¹' {3 / 2} ∧
    (∀ y, PreservesOrientation (normalFirstMap (𝓡 3) (𝓡 2) ι y (X (ι y))).toLinearMap
      (prodOrientation realOrientation (H.orientation.orient y)) (M.orientation.orient (ι y))) ∧
    Nat.card {p // IsCriticalPoint (𝓡 3) f p ∧ f p = 0} = H.numBasepoints ∧
    Nat.card {p // IsCriticalPoint (𝓡 3) f p ∧ f p = 3} = H.numBasepoints ∧
    (∃ p : Fin (H.genus + H.numBasepoints - 1) ≃ {p // IsCriticalPoint (𝓡 3) f p ∧ f p = 1},
      ∀ i, ι '' H.curves.alpha i = {x ∈ range ι | ∃ γ : ℝ → M.carrier,
        IsMIntegralCurve (I := 𝓡 3) γ X ∧ γ 0 = x ∧ Tendsto γ atBot (𝓝 (p i).1)}) ∧
    ∃ q : Fin (H.genus + H.numBasepoints - 1) ≃ {q // IsCriticalPoint (𝓡 3) f q ∧ f q = 2},
      ∀ i, ι '' H.curves.beta i = {x ∈ range ι | ∃ γ : ℝ → M.carrier,
        IsMIntegralCurve (I := 𝓡 3) γ X ∧ γ 0 = x ∧ Tendsto γ atTop (𝓝 (q i).1)}

/-- `(H, z)` is a diagram compatible with the oriented knot `K` in `M`: `K` is a smoothly embedded
circle and, for some self-indexing Morse function `f` and gradient-like vector field from which
`H` is read off, `K` is a union of flow lines through every critical point of index `0` and `3`
and no other critical point; it meets the surface in the base points `w` of `H`, where it crosses positively, and in the further
base points `z`, where it crosses negatively.


-/
def IsCompatibleWithKnot (H : PointedHeegaardDiagram) (z : Fin H.numBasepoints → H.surface)
    (M : ClosedOrientedManifold 3) (K : Circle → M.carrier) : Prop :=
  Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K ∧
  ∃ (f : M.carrier → ℝ) (X : M.carrier → EuclideanSpace ℝ (Fin 3)) (ι : H.surface → M.carrier),
    H.IsMorseDiagram M f X ι ∧
    (∀ p, IsCriticalPoint (𝓡 3) f p → (p ∈ range K ↔ f p = 0 ∨ f p = 3)) ∧
    (∀ x ∈ range K, ∀ γ : ℝ → M.carrier, IsMIntegralCurve (I := 𝓡 3) γ X → γ 0 = x →
      range γ ⊆ range K) ∧
    ι ⁻¹' range K = range H.curves.base ∪ range z ∧ Injective z ∧
    (∀ i θ, K (Circle.exp θ) = ι (H.curves.base i) →
      0 < deriv (fun s => f (K (Circle.exp s))) θ) ∧
    ∀ i θ, K (Circle.exp θ) = ι (z i) → deriv (fun s => f (K (Circle.exp s))) θ < 0

end PointedHeegaardDiagram

end Canon.Floer.Heegaard

end
