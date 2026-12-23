import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CapCollapse
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Deletion
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology

/-!
# Capping at the boundary makes a surface smaller

If a smooth two-sided surface maps onto another by collapsing one connected piece of its boundary
to a point inside the manifold and is injective elsewhere, the second surface is smaller.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S S' : Set M}

/-- A surface obtained by collapsing a connected piece of the boundary to an interior point is
smaller. -/
theorem surfaceMeasure_lt_of_collapse (hS : IsSmoothTwoSidedSurface S)
    (hS' : IsSmoothTwoSidedSurface S') (h : C(S, S')) {C : Set S} {p : S'} (hC : IsConnected C)
    (hCb : ∀ x ∈ C, (x : M) ∈ manifoldBoundary 3 M) (hp : (p : M) ∉ manifoldBoundary 3 M)
    (hhC : h '' C ⊆ {p}) (hinj : ∀ a b, h a = h b → a = b ∨ a ∈ C ∧ b ∈ C)
    (hsurj : Surjective h) : surfaceMeasure S' < surfaceMeasure S := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have := isCompact_iff_compactSpace.1 hS.1.isCompact
  have := isCompact_iff_compactSpace.1 hS'.1.isCompact
  rw [surfaceMeasure, surfaceMeasure, Prod.Lex.toLex_lt_toLex]
  exact Or.inl (surfaceWeight_lt_of_collapse hS.isTopologicalManifoldWithBoundary
    hS'.isTopologicalManifoldWithBoundary hC (fun x hx => (hS.mem_boundary_iff x).2 (hCb x hx))
    (not_not.1 fun hb => hp ((hS'.mem_boundary_iff p).1 hb)) hhC hinj hsurj)

end Canon
