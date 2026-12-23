/-
A parametrisation of the boundary of a surface with one boundary circle.
-/
import Canon.Lemmas.StableMappingClass.BirmanCraggs.BoundaryCircle
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BasedCapping

/-!
# The boundary circle of a surface of type `(g, 1, 0)`

The boundary is the rim of a capping disc, so it is an injectively parametrised circle.

## Main results

* `StableMappingClass.Assembly.exists_boundaryCircle_of_isOfType`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Assembly

open Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

/-- A surface with one boundary circle has a parametrised boundary. -/
theorem exists_boundaryCircle_of_isOfType (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : IsOfType S g 1 0) :
    ∃ c : C(Circle, S), Injective c ∧ range c = (𝓡∂ 2).boundary S := by
  have := hS.compactSpace
  obtain ⟨x₀, hx₀⟩ := (BirmanCraggs.isPathConnected_boundary_of_isOfType hS).nonempty
  rw [hS.topManifold_boundary_eq_setOf_not_isPlanarAt,
    ← boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at hx₀
  obtain ⟨κ, -, -⟩ := exists_basedCapping o hS hx₀
  obtain ⟨c, hci, hc, -⟩ := exists_boundaryCircle κ
  exact ⟨c, hci, hc⟩

end StableMappingClass.Assembly
