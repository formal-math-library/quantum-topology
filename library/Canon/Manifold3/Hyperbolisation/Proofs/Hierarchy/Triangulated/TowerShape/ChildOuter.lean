/-
The pieces of a cut have boundary outside the cusps.
-/
import Canon.Lemmas.TopManifold.Double
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerLevel

/-!
# Boundary of the pieces outside the cusps

Each component of a connected level cut along a connected surface contains one whole copy of the
surface: otherwise its image would be open and closed in the level.  So it has boundary over an
inner point of the surface, which is outside the cusp part.

## Main results

* `Manifold3.Hyperbolisation.not_setBoundary_subset_cusp`
-/

noncomputable section

open Set Function Topology TopManifold

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **No piece of a cut has all its boundary in the cusps.** -/
theorem not_setBoundary_subset_cusp {A C L P S H : Set E} {A' : Set (E × ℝ)}
    (hl : IsTowerLevel A C L P) (hconn : IsConnected A) (hband : IsPolyhedralBand A S H)
    (hA' : IsBandCut A S A') (x : A') :
    ¬ setBoundary (connectedComponentIn A' x) ⊆
      connectedComponentIn A' x ∩ (A' ∩ Prod.fst ⁻¹' C) := by
  intro hsub
  set q := hA'.mapsTo.restrict
  have hq := hA'.isSplitting
  have hA'c : IsCompact A' :=
    Canon.GluingSpines.isCompact_of_isCompactPolyhedron hA'.isCompactPolyhedron
  have : CompactSpace A' := isCompact_iff_compactSpace.1 hA'c
  have : LocallyConnectedSpace A' := by
    have := hA'.isManifold.toOther.locallyPathConnectedSpace
    infer_instance
  have : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.1 hconn.isPreconnected
  set U := connectedComponent x
  have hU : IsClopen U := isClopen_connectedComponent
  set S₁ : Set A := Subtype.val ⁻¹' S
  -- a point of the component over the surface
  obtain ⟨z, hzU, hzS⟩ : (U ∩ q ⁻¹' S₁).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    have hoff : ∀ y ∈ U, q y ∉ S₁ := fun y hy h => (hemp.le ⟨hy, h⟩ : y ∈ (∅ : Set A'))
    have hcl : ∀ K : Set A', IsClosed K → IsClosed (q '' K) := fun K hK =>
      (hK.isCompact.image hq.continuous).isClosed
    have hcompl : (q '' U)ᶜ = q '' Uᶜ := by
      refine Subset.antisymm (fun a ha => ?_) ?_
      · obtain ⟨y, rfl⟩ := hq.surjective a
        exact ⟨y, fun hy => ha ⟨y, hy, rfl⟩, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩ ⟨u, hu, hua⟩
        refine hy (hq.injOn_compl (hoff u hu) ?_ hua ▸ hu)
        exact fun h : q y ∈ S₁ => hoff u hu (hua ▸ h)
    have hopen : IsOpen (q '' U) := by
      rw [← isClosed_compl_iff, hcompl]
      exact hcl _ hU.2.isClosed_compl
    have huniv : q '' U = univ := IsClopen.eq_univ ⟨hcl _ hU.1, hopen⟩
      ⟨_, mem_image_of_mem q mem_connectedComponent⟩
    obtain ⟨s, hs⟩ := hband.isConnected.nonempty
    obtain ⟨y, hy, hys⟩ := huniv.ge (mem_univ (⟨s, hA'.surface_subset hs⟩ : A))
    exact hoff y hy (hys ▸ hs)
  -- its copy of the surface, and an inner point
  obtain ⟨y, hyU, hyS, hyb⟩ : ∃ y ∈ U, q y ∈ S₁ ∧ q y ∉ boundary 3 A := by
    have hS := hband.witness.2.2.2.1
    have hpre : IsPreconnected S₁ := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hA'.surface_subset]
      exact hband.isConnected.isPreconnected
    obtain ⟨s, hs⟩ : ∃ s : S₁, (s : A) ∉ boundary 3 A := by
      have : Nonempty S₁ := ⟨⟨q z, hzS⟩⟩
      obtain ⟨s, hs⟩ :=
        (dense_compl_boundary_of_forall_exists_chart hS.exists_halfSpace_chart).nonempty
      exact ⟨s, fun h => hs ((hband.witness.1.mem_boundary_subtype_iff s).2 h)⟩
    have hcopy : ∀ K : Set A', IsClosed K → z ∈ K → q '' K = S₁ → InjOn q K →
        ∃ y ∈ U, q y ∈ S₁ ∧ q y ∉ boundary 3 A := fun K hK hzK himage hinj => by
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
      have hKpre : IsPreconnected K := by
        let φ : K → S₁ := fun y => ⟨q y, himage ▸ mem_image_of_mem q y.2⟩
        have hφ : Bijective φ := ⟨fun a b h => Subtype.ext (hinj a.2 b.2 congr(Subtype.val $h)),
          fun t => (himage.ge t.2).elim fun y hy => ⟨⟨y, hy.1⟩, Subtype.ext hy.2⟩⟩
        let e : K ≃ₜ S₁ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ)
          ((hq.continuous.comp continuous_subtype_val).subtype_mk _)
        have := isPreconnected_iff_preconnectedSpace.1 hpre
        exact isPreconnected_iff_preconnectedSpace.2
          (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)
      obtain ⟨y, hy, hys⟩ := himage.ge s.2
      exact ⟨y, hKpre.subset_isClopen hU ⟨z, hzK, hzU⟩ hy, hys ▸ s.2, hys ▸ hs⟩
    rcases hq.preimage_eq.le hzS with hz | hz
    · exact hcopy _ hq.isClosed_left hz hq.image_left hq.injOn_left
    · exact hcopy _ hq.isClosed_right hz hq.image_right hq.injOn_right
  -- it is boundary of the component, outside the cusps
  have hyb' : y ∈ boundary 3 A' := hq.boundary_eq.ge <| by
    rcases hq.preimage_eq.le hyS with h | h
    exacts [.inl (.inr h), .inr h]
  have hsubA : connectedComponentIn A' x ⊆ A' := connectedComponentIn_subset _ _
  have hU' : U = Subtype.val ⁻¹' connectedComponentIn A' x := by
    rw [connectedComponentIn_eq_image x.2, preimage_image_eq _ Subtype.val_injective]
  have hi : IsOpenEmbedding (inclusion hsubA) :=
    ⟨IsEmbedding.inclusion hsubA, by
      rw [range_inclusion]
      exact (hU' ▸ hU.2 :)⟩
  have hyU' : (y : E × ℝ) ∈ connectedComponentIn A' x := hU'.le hyU
  have hmem : (y : E × ℝ) ∈ setBoundary (connectedComponentIn A' x) :=
    ⟨⟨y, hyU'⟩, (mem_boundary_iff_of_isOpenEmbedding hi ⟨y, hyU'⟩).1 hyb', rfl⟩
  obtain ⟨w, hw, hwe⟩ := hl.cusp_subset (hsub hmem).2.2
  exact hyb ((Subtype.ext hwe : w = q y) ▸ hw)

end Manifold3.Hyperbolisation

end
