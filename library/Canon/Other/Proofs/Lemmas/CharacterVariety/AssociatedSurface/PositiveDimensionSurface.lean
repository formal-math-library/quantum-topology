import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.PositiveDimension
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.OfAction
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Manifold.ThreeManifold.Small

/-!
# Positive-dimensional character varieties give incompressible surfaces

An ideal point of a positive-dimensional component gives an action on a tree without fixed vertex,
hence a reduced surface, which is π₁-injective; a component of it shows that not every
incompressible surface is parallel to the boundary.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff MatrixGroups

namespace Canon.CharacterVariety

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A component of positive dimension contradicts smallness: not every incompressible surface is
parallel to the boundary. -/
theorem not_hasOnlyBoundaryParallel_of_positiveDimensional (x₀ : M)
    [Group.FG (FundamentalGroup M x₀)]
    (h : ∃ P ∈ componentIdeals (FundamentalGroup M x₀),
      1 ≤ subvarietyDim (FundamentalGroup M x₀) P) :
    ¬ HasOnlyBoundaryParallelIncompressibleSurfaces M := by
  intro hsmall
  obtain ⟨Q, hQ, y, hy, hn⟩ := exists_idealPoint_isNontrivialAction h
  have := hy.toIsSmoothModelPoint.isDiscreteValuationRing
  obtain ⟨S, -, hS, ⟨z, hz⟩, -, -, hinj, hred⟩ := BassSerreTree.exists_reduced_surface
    (tautologicalRepresentation Q) hn
    (W₀ := ∅) { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
                map_path := fun x _ hx => hx.elim }
    (Or.inl rfl)
  exact (hred z hz).2 (hsmall _ (hS.component z).isProperlyEmbeddedSurface
    (hS.component z).1.isCompact (isConnected_connectedComponentIn_iff.2 hz)
    (hS.component z).isTwoSided (hinj.connectedComponentIn z) (hred z hz).1)

end Canon.CharacterVariety
