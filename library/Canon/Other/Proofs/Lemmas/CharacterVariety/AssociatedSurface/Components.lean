import Canon.Other.Proofs.CharacterVariety.AssociatedSurface
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# Components of Culler–Shalen surfaces
-/

open scoped Manifold ContDiff

namespace Canon.CharacterVariety

/-- In a compact irreducible manifold no component of a Culler–Shalen surface is a sphere, as it
would be two-sided and so bound a ball. -/
theorem IsCullerShalenSurface.isEmpty_sphere {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] {S : Set M}
    (h : IsCullerShalenSurface S) (hM : IsIrreducible M) (x : M) (hx : x ∈ S) :
    IsEmpty (connectedComponentIn S x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun e => h.sphere_not_boundsBall x hx ⟨e⟩ (hM.2 _ ⟨e⟩ (h.smooth.component x).isTwoSided)⟩

end Canon.CharacterVariety
