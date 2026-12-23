import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Compressible
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.CutBands
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Preconnected
import Canon.Other.Proofs.Lemmas.Manifold.Inward.PushAway
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Exists

/-!
# Surfaces as half planes with bands

The surface is pushed into its interior, where a network of segments cuts what it covers into
cells and a circle round the crossings cuts the segments into arcs. The half plane inside the
circle and bands along the arcs hold the network, so thin sets move into them.

## Main results

* `Canon.exists_bandSurface_isCompressible`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- Every compact connected surface under an oriented cylinder, with finitely many distinct
interior points, is a half plane with disjoint bands into which every compact set without inner
points moves. -/
theorem exists_bandSurface_isCompressible [CompactSpace S] [ConnectedSpace S]
    (o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)) {n : ℕ} (x : Fin n → S)
    (hx : ∀ i, I.IsInteriorPoint (x i)) (hxi : Injective x) :
    ∃ B : BandSurface I x, B.IsCompressible ∧
      Pairwise fun q q' => Disjoint (B.band q '' bandStrip) (B.band q' '' bandStrip) := by
  obtain ⟨X, _, _, _, _, ι, hι, he, hr⟩ := exists_interiorManifold I S
  obtain ⟨oX⟩ := exists_orientation_of_cylinder o hι
  -- the surface pushed into its interior, away from the points
  obtain ⟨g, hg, hgx, hgi⟩ := exists_inward_family_away (I := I) (finite_range x)
    (forall_mem_range.2 hx)
  have : Nonempty S := inferInstance
  obtain ⟨s₀⟩ := this
  have : Nonempty X := by
    obtain ⟨y, hy⟩ : g 1 s₀ ∈ range ι := hr ▸ hgi 1 one_ne_zero s₀
    exact ⟨y⟩
  have : ConnectedSpace X := by
    refine connectedSpace_iff_univ.2 ⟨univ_nonempty, ?_⟩
    rw [← he.isInducing.isPreconnected_image, image_univ, hr]
    exact isPreconnected_manifold_interior
  have hsub : g 1 '' univ ∪ range x ⊆ range ι := by
    rw [hr]
    rintro z (⟨y, -, rfl⟩ | ⟨i, rfl⟩)
    exacts [hgi 1 one_ne_zero y, hx i]
  set K₀ := ι ⁻¹' (g 1 '' univ ∪ range x) with hK₀
  have hK₀c : IsCompact K₀ := he.isInducing.isCompact_preimage'
    ((isCompact_univ.image (hg.contMDiff_apply 1).continuous).union
      (finite_range x).isCompact) hsub
  choose p hp using fun i => (Set.ext_iff.1 hr (x i)).2 (hx i)
  have hPfin : (ι ⁻¹' range x).Finite := (finite_range x).preimage he.injective.injOn
  obtain ⟨G, M, hN, hKM⟩ := exists_isSegmentNetwork hK₀c hPfin
  obtain ⟨C⟩ := exists_circleCut hN.finite hN.finite_inter hPfin
  obtain ⟨B, hB, hBd⟩ := exists_bandSurface_of_circleCut (I' := I) oX hι he.injective hr.subset
    (p := p) (fun i j h => hxi (by rw [← hp i, ← hp j, h])) hp
    (P := ι ⁻¹' range x) (range_subset_iff.2 fun i => ⟨i, (hp i).symm⟩) C
  exact ⟨B, B.isCompressible_of_segmentNetwork hι he hr hg hgx (hgi 1 one_ne_zero) hN
    ((preimage_mono subset_union_left).trans hKM) ((preimage_mono subset_union_right).trans hKM)
    hB, hBd⟩

end Canon
