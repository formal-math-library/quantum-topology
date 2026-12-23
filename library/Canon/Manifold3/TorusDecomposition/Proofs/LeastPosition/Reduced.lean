import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Annuli
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Back
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Interior
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.ReducedSegments
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.ReturningArc

/-!
# A reduced position

The tori of a second decomposition can be moved so that they run along the lines of a collar of
those of a smallest decomposition, and so that every segment of them between those tori is an
essential annulus of its piece.

* `NormalSurfaces.TorusUniqueness.exists_isMovedTo_isReduced`: this position exists.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Manifold3 (IsTorusDecomposition)

namespace NormalSurfaces.TorusUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- **A reduced position**: the tori of a decomposition can be moved to be vertical in a collar of
those of a minimal one, with essential annuli as their segments. -/
theorem exists_isMovedTo_isReduced (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    {𝒯 𝒯' : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯')
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮) :
    ∃ B, IsMovedTo univ (⋃₀ 𝒯') B ∧ ∃ c : ↥(⋃₀ 𝒯) × ℝ → M, IsOpenEmbedding c ∧
      (∀ x, c (x, 0) = x) ∧ range c ⊆ (𝓡∂ 3).interior M ∧ IsVertical c B ∧
      IsReduced B (cutSet c) := by
  obtain ⟨N, _, _, _, _, _, _, ι, ⟨o⟩, hι, hr, hb, hπ₂⟩ := exists_interiorSpace hM hirr
  obtain ⟨𝒮, h𝒮, hl⟩ := exists_isLeastPosition h h'
  obtain ⟨⟨X⟩, -⟩ := hl.2.1.exists_crossing
  have hBO : ⋃₀ 𝒮 ⊆ Canon.manifoldInterior 3 M := fun _ hx =>
    mem_manifoldInterior (hl.2.1.subset_right hx)
  obtain ⟨c, -, -, -, hc, h0, hcr, hv, -, ε, hε, hband⟩ := exists_verticalCollar X
    hl.2.1.isCompact_left hl.2.1.isCompact_right
    (fun _ hx => mem_manifoldInterior (hl.2.1.subset_left hx)) hBO
  refine ⟨⋃₀ 𝒮, hl.1, c, hc, h0, fun p hp => ?_, hv, ?_⟩
  · rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
    exact fun hb => hb (hcr hp)
  exact isReduced_of_segments X hl.2.1.isCompact_left hBO hc hcr
    ⟨ε, hε, fun y b hb => (hband y b hb).1⟩
    (fun _ hy => exists_isOpen_subset_segment h𝒮 hl.2.1 hc hv hy)
    (fun _ hx hfr => exists_annulus_component h𝒮 hl.2.1 (hl.isPi1Injective_inter hι hr o hb h h𝒮)
      hc h0 hv hx hfr)
    fun _ _ _ hai har hae η hη => hl.not_homotopic_ends hι hr o hb hπ₂ h h𝒮
      (exists_return hM hirr h hleast hι hr) hc h0 hcr hv hai har hae η hη

end NormalSurfaces.TorusUniqueness
