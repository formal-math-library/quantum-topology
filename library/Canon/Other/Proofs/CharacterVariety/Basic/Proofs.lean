import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Manifold.ThreeManifold.Small
import Canon.Other.Proofs.Manifold.TopologicalOrientation
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.PositiveDimensionSurface
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Proof of the theorem of Culler and Shalen

An ideal point of a component of positive dimension gives a nontrivial action on a tree, whose
surface simplifies to one with π₁-injective components that are neither spheres bounding balls nor
boundary parallel.
-/

open scoped Manifold ContDiff

namespace Canon.CharacterVariety

/-- A character variety with a component of positive dimension forbids that every incompressible
surface is parallel to the boundary.

Route: an ideal point of a curve in the component and the nontrivial action at it is `exists_idealPoint_isNontrivialAction`; Stallings' surface of an action, simplified, is `BassSerreTree.exists_reduced_surface`; that it has π₁-injective components rests on the loop theorem through `IsLabelledSurface.exists_lt_of_not_isPi1Injective`. Departure: surfaces and compressions are smooth level sets, and the loop theorem is applied to a piecewise-linear approximation of one side. -/
theorem not_hasOnlyBoundaryParallel_of_exists_positiveDimensional_component_proved {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] (hM : IsOrientableManifold 3 M) (x₀ : M)
    (h : ∃ P ∈ componentIdeals (FundamentalGroup M x₀),
      1 ≤ subvarietyDim (FundamentalGroup M x₀) P) :
    ¬ HasOnlyBoundaryParallelIncompressibleSurfaces M := by
  have : T2Space M := hM.1.t2Space
  have := fundamentalGroup_fg_of_isCompact (𝓡∂ 3) x₀
  exact not_hasOnlyBoundaryParallel_of_positiveDimensional x₀ h

end Canon.CharacterVariety
