/-
The loop condition of incompressibility in its homotopy form.
-/
import Canon.Manifold3.Incompressible

/-!
# Compressing discs with null-homotopic boundary

`Manifold3.IsLoopIncompressible S` asks that the boundary circle of every disc of `M` that meets
`S` exactly in that circle bounds an embedded disc in `S`.  Retractions, coverings and
fundamental groups give less at first: the boundary loop extends to a continuous map of the disc
into `S`, that is, it is null-homotopic in `S`.  This is the condition
`Manifold3.IsLoopContractible S`.  It follows from the loop condition, and it gives the loop
condition back for the subsets whose null-homotopic simple closed curves bound discs, such as
tori, spheres, discs and annuli (`Canon.Lemmas.Manifold3.Compressible`,
`Canon.Lemmas.Manifold3.IncompressibleExclusions`).
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The loop condition in its homotopy form, for a subset `S` of a space `M`: for every
topological embedding `d` of the closed disc `D²` into `M` that meets `S` exactly along the
boundary circle (`d ⁻¹' S = ∂D²`), the boundary loop of `d` extends to a continuous map of the
disc into `S`, that is, it is null-homotopic in `S`. -/
def IsLoopContractible (S : Set M) : Prop :=
  ∀ d : Metric.closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding d →
    d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} →
    ∃ g : Metric.closedBall (0 : ℂ) 1 → M, Continuous g ∧ Set.range g ⊆ S ∧
      ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g z = d z

end Manifold3
