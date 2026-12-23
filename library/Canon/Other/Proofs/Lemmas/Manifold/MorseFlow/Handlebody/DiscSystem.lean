import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.MiddleSurface

/-!
# Slabs on a side of the level zero

The slabs of the saddles below a time above all tubes, brought to the level zero by the flow, cut
the closed low side into a closed ball. The middles of their rims are the sets of feet of the orbits
coming from the saddles.

## Main results

* `HeegaardFlow.MiddleSurface.exists_slabs_sideBelow_zero`.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The low side of the level zero is cut into a closed ball by slabs over the saddles of index
one, the middles of whose rims are the sets of feet coming from them. -/
theorem exists_slabs_sideBelow_zero {g : ℕ} (e : Fin g ≃ H.zeros 1) :
    ∃ s : Fin g → SlabDomain → M.carrier,
      SlabsInBody s (m.sideBelow 0) (m.collar '' (univ ×ˢ {0})) ∧
      (∀ i, s i '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (w.2 : ℝ) = 0} =
        (fun p => m.collar (p, 0)) '' m.comingFrom (e i).1) ∧
      ∀ z ∈ slabComplement s (m.sideBelow 0),
        Nonempty (connectedComponentIn (slabComplement s (m.sideBelow 0)) z ≃ₜ
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨B⟩ := m.nonempty_saddleBands
  obtain ⟨c, hc⟩ := B.exists_isAboveTubes
  set f := (H.isFlow.timeDiffeo (-c)).toHomeomorph
  have hU : f '' m.sideBelow c = m.sideBelow 0 := by
    rw [m.sideBelow_eq c, m.sideBelow_eq 0,
      show H.flow (-(0 : ℝ)) = id from funext fun x => by rw [neg_zero, H.isFlow.map_zero]; rfl,
      preimage_id]
    exact image_preimage_eq _ f.surjective
  have hlev : ∀ p, f (m.collar (p, c)) = m.collar (p, 0) := fun p =>
    (m.flow_collar p c (-c)).trans (by rw [neg_add_cancel])
  have hF : f '' (m.collar '' (univ ×ˢ {c})) = m.collar '' (univ ×ˢ {0}) := by
    simp only [prod_singleton, image_image, hlev]
  obtain ⟨hman, hbd⟩ := m.isTopologicalManifoldWithBoundary_sideBelow 0
  set s : Fin g → SlabDomain → M.carrier := fun i => f ∘ B.slab (e i) c
  have hs : SlabsInBody s (m.sideBelow 0) (m.collar '' (univ ×ˢ {0})) :=
    { isManifold := hman
      isCompact := m.isCompact_sideBelow 0
      boundary_eq := hbd
      isEmbedding := fun i => f.isEmbedding.comp ((B.continuous_slab (e i)).isClosedEmbedding
        fun w w' h => (B.slab_injective (e i) hc h).2).isEmbedding
      range_subset := fun i => range_subset_iff.2 fun w =>
        hU ▸ mem_image_of_mem f (B.slab_mem_sideBelow hc (e i) w)
      mem_iff := fun i w => by
        rw [← hF, show s i w = f (B.slab (e i) c w) from rfl, f.injective.mem_set_image,
          B.slab_mem_level_iff hc]
      disjoint := fun i j hij => disjoint_left.2 fun x ⟨w, hw⟩ ⟨w', hw'⟩ => hij (e.injective
        (B.slab_injective (e i) hc (f.injective (hw.trans hw'.symm))).1) }
  have hcomp : slabComplement s (m.sideBelow 0) = f '' B.slabFreePart c := by
    simp only [slabComplement, SaddleBands.slabFreePart, image_sdiff f.injective, image_iUnion,
      hU, slabInterior, SaddleBands.openSlab, s, image_comp]
    exact congrArg _ (e.surjective.iUnion_comp fun q =>
      f '' (B.slab q c '' {w | |(w.2 : ℝ)| < 1}))
  refine ⟨s, hs, fun i => ?_, fun z hz => ?_⟩
  · rw [image_comp, B.image_slab_rim, image_image, B.range_core]
    simp only [hlev]
  · obtain ⟨E, hE⟩ := H.exists_isBasinChart
    obtain ⟨φ, -⟩ := B.exists_homeomorph_slabFreePart hc hE
    rw [hcomp] at hz ⊢
    have hpre : IsPreconnected (B.slabFreePart c) := by
      have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
      have h := isPreconnected_range (continuous_subtype_val.comp φ.continuous)
      rwa [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_coe] at h
    rw [(hpre.image f f.continuous.continuousOn).connectedComponentIn hz]
    exact ⟨(f.image _).symm.trans φ.symm⟩

end Canon.HeegaardFlow.MiddleSurface
