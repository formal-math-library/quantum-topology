/-
Witness surfaces of Haken manifolds are injective on fundamental groups.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Bridge.Proofs.Surface.LoopCondition
import Canon.Manifold3.TopologicalHaken

/-!
# Witness surfaces are injective on fundamental groups

## Main results

* `NormalSurfaces.Haken.Hierarchy.isPi1Injective_of_isWitness`: by the loop theorem.
-/

open Set Function Topology Manifold3

namespace NormalSurfaces.Haken.Hierarchy

variable {M : Type} [TopologicalSpace M]

/-- A witness surface is injective on fundamental groups. -/
theorem isPi1Injective_of_isWitness (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M}
    (hw : IsTopologicalHaken.IsWitness S) : Canon.IsPi1Injective S := by
  obtain ⟨-, h2, hinc⟩ := hw
  obtain ⟨-, hS, -, hScl, -, -, -, -, hloop⟩ := hinc
  exact (isLoopIncompressible_iff_isPi1Injective_of_isTwoSided hM.toOther
    (h2.isProperlyEmbeddedSurface hM hS hScl) (h2.toOther hM hS)).1 hloop

end NormalSurfaces.Haken.Hierarchy
