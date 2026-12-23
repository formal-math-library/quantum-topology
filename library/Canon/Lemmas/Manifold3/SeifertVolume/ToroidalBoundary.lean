/-
The boundary of a compact oriented Seifert fibred space consists of tori.
-/
import Canon.Lemmas.Manifold3.SeifertVolume.BoundaryCircles
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.BoundaryNotKlein
import Canon.Lemmas.Topology.FinCopies
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Manifold3.ToroidalBoundary

/-!
# The boundary of a compact oriented Seifert fibred space

The boundary splits into mapping tori of the identity or the inversion of the circle, and the
second kind, Klein bottles, does not occur in an oriented manifold; so it consists of tori.

## Main results

* `Manifold3.SeifertFibration.hasToroidalBoundary`: empty or toroidal boundary.
-/

noncomputable section

open Set Topology TopManifold

universe u

namespace Manifold3

/-- **A compact oriented Seifert fibred space has empty or toroidal boundary.** -/
theorem SeifertFibration.hasToroidalBoundary {S : Type u} [TopologicalSpace S] [CompactSpace S]
    (F : SeifertFibration S) (μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 S)ᶜ) :
    HasToroidalBoundary S := by
  have hM : IsTopologicalManifold 3 S := isTopologicalManifold_iff_nonempty_chartedSpace.2
    ⟨F.isOrientableManifold.2.1, F.isOrientableManifold.1, ⟨F.isOrientableManifold.2.2.choose⟩⟩
  have : T2Space S := hM.t2Space
  obtain ⟨k, Y, hYc, hYd, hYu, hYq⟩ := F.exists_boundary_presentations
  have htorus : ∀ i, Nonempty (↥(Y i) ≃ₜ Circle × Circle) := fun i => by
    obtain ⟨q, hq | hq⟩ := hYq i
    · exact ⟨hq.homeomorph (MappingTorusB.isPresentation_prod_circle Circle)⟩
    · refine absurd hq (not_isPresentation_inv_boundary hM μ (hYc i) ⟨_, (q (1, 0)).2⟩
        (hYu ▸ subset_iUnion Y i) ?_ q)
      have hcompl : (Subtype.val ⁻¹' Y i : Set ↥(TopManifold.boundary 3 S)) =
          (Subtype.val ⁻¹' ⋃ j ∈ {j | j ≠ i}, Y j)ᶜ := by
        ext ⟨x, hx⟩
        simp only [mem_preimage, mem_compl_iff, mem_iUnion, exists_prop, mem_ofPred_eq, not_exists,
          not_and]
        refine ⟨fun hxi j hj hxj => disjoint_left.1 (hYd hj) hxj hxi, fun h => ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hYu.symm.subset hx)
        by_contra hxi
        exact h j (fun hji => hxi (hji ▸ hj)) hj
      rw [hcompl]
      exact (((Set.toFinite _).isClosed_biUnion fun j _ => hYc j).preimage
        continuous_subtype_val).isOpen_compl
  obtain ⟨g⟩ := nonempty_homeomorph_fin_prod hYd htorus
  exact ⟨k, ⟨(Homeomorph.setCongr hYu.symm).trans g⟩⟩

end Manifold3
