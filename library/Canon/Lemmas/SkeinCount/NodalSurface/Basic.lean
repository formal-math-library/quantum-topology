/-
Nodal surfaces with boundary as spaces with smooth points and nodes.
-/
import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.Lemmas.SkeinCount.NodalSurface.Model

/-!
# Nodal surfaces

A nodal surface with boundary is a space which is a Riemann surface with boundary off finitely many
points, the nodes, and looks like the model of a node near each of them.  A map of a nodal surface
is smooth if it is smooth on the Riemann surface and on the branches of the nodes.

## Main definition

* `SkeinsOnBranes.IsNodalSurface`: smooth maps of nodal surfaces.
-/

open EuclideanHalfSpace Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SkeinsOnBranes

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {R Z : Type} [TopologicalSpace R] [ChartedSpace (EuclideanHalfSpace 2) R]
  [TopologicalSpace Z]

/-- The chart `ξ` shows that the point `d` of the space `Z`, which contains the Riemann surface `R`
with boundary by `ι`, is **a node of the kind `k`**: it maps a neighbourhood of `d` to one of the
origin in the model, it is holomorphic on `R`, and it takes the boundary of `R` to real points of a
hyperbolic node.  On each branch of the node the map `f` is smooth at `d`. -/
structure IsNodeChart (ι : R → Z) (f : Z → X) (d : Z) (k : NodeKind)
    (ξ : OpenPartialHomeomorph Z k.model) : Prop where
  mem_source : d ∈ ξ.source
  apply_eq : (ξ d : ℂ × ℂ) = 0
  differentiableOn : ∀ c ∈ atlas (EuclideanHalfSpace 2) R, DifferentiableOn ℂ
    (fun z => (ξ (ι (c.symm (ofComplex z))) : ℂ × ℂ))
    {z | 0 < z.im ∧ ofComplex z ∈ c.target ∧ ι (c.symm (ofComplex z)) ∈ ξ.source}
  im_eq_zero : ∀ x ∈ (𝓡∂ 2).boundary R, ι x ∈ ξ.source →
    k = .hyperbolic ∧ (ξ (ι x) : ℂ × ℂ).1.im = 0
  exists_contMDiffWithinAt : ∀ i, ∃ g : ℂ → X, ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ g k.half 0 ∧
    ∀ z ∈ ξ.source, ∀ t ∈ k.half, (ξ z : ℂ × ℂ) = t • k.dir i → f z = g t

/-- The map `f` is **a smooth map of a nodal surface**: the space `Z` consists of the open part `R`,
a Riemann surface with boundary, and of finitely many nodes, and `f` is smooth on `R` and on the
branches of the nodes. -/
structure IsNodalSurface (ι : R → Z) (f : Z → X) : Prop where
  isOpenEmbedding : IsOpenEmbedding ι
  finite_compl_range : (range ι)ᶜ.Finite
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f ∘ ι)
  exists_isNodeChart : ∀ d ∉ range ι, ∃ k ξ, IsNodeChart E ι f d k ξ

end SkeinsOnBranes
