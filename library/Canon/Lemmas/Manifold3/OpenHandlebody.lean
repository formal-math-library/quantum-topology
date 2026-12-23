/-
Open handlebodies with a product neighbourhood of their boundary surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.SmoothDiagram
import Canon.Manifold3.Handlebody

/-!
# Open handlebodies

A handlebody with attaching circles on a surface, extended beyond its boundary by an open collar.
In this form handlebodies are glued to other manifolds along open sets.

## Main definitions

* `Manifold3.IsOpenHandlebody oS oV a k`: the manifold `V` is an open handlebody, with the product
  neighbourhood `k` of the surface.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
  [IsManifold (𝓡 3) 1 V] {d : ℕ}

/-- The three-manifold `V` is an *open handlebody* with the attaching circles `a` on the surface
`S`: the map `k` is a product neighbourhood of `S` in `V` that preserves the orientations, what
remains of `V` at the times up to zero is a handlebody with the boundary `S × 0`, and the circles
bound discs there. -/
structure IsOpenHandlebody (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S)
    (oV : Manifold.Orientation (𝓡 3) V) (a : Fin d → Circle → S) (k : S × ℝ → V) : Prop where
  /-- The product neighbourhood is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k
  /-- It is injective. -/
  injective : Injective k
  /-- It preserves the orientations. -/
  preserves : (oS.prod FloerAnalysis.Diag.lineOrientation).Preserves oV k
  /-- The surface recedes to infinity: the points at the times from zero on form a closed set. -/
  isClosed : IsClosed (k '' (univ ×ˢ Ici 0))
  /-- What remains at the times up to zero is compact. -/
  isCompact : IsCompact (k '' (univ ×ˢ Ioi 0))ᶜ
  /-- It is a handlebody, with the surface at the time zero as its boundary. -/
  exists_homeomorph : ∃ e : ↥(k '' (univ ×ˢ Ioi 0))ᶜ ≃ₜ handlebody d,
    ∀ x : ↥(k '' (univ ×ˢ Ioi 0))ᶜ,
      (x : V) ∈ k '' (univ ×ˢ {0}) ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody d)
  /-- The circles bound discs in it. -/
  exists_disc : ∀ i, ∃ F : closedBall (0 : ℂ) 1 → V, IsEmbedding F ∧
    range F ⊆ (k '' (univ ×ˢ Ioi 0))ᶜ ∧
    (∀ w, F w ∈ k '' (univ ×ˢ {0}) ↔ ‖(w : ℂ)‖ = 1) ∧
    ∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = k (a i u, 0)

end Manifold3
