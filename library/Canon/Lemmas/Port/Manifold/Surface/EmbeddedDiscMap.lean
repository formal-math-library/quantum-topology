import Canon.Lemmas.Port.Manifold.DiscProductRegion
import Canon.Lemmas.Port.Manifold.Surface.PlanarRegion
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.Complex.Isometry

/-!
# Disc maps and embedded discs

An embedded closed disc of the Euclidean plane is a disc map of the complex plane, and two disc
maps with the same rim that meet in it alone form a sphere.

## Main results

* `Port.BoundsDiscIn.exists_discMap`
* `Port.IsDiscMap.nonempty_homeomorph_sphere_union`
-/

noncomputable section

open Set Metric Function Topology

namespace Port

variable {X : Type*} [TopologicalSpace X]

/-- Two disc maps with the same rim that meet in it alone form a sphere. -/
theorem IsDiscMap.nonempty_homeomorph_sphere_union [T2Space X] {f g : ℂ → X} (hf : IsDiscMap f)
    (hg : IsDiscMap g) (hrim : f '' sphere 0 1 = g '' sphere 0 1)
    (hint : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ g '' closedBall 0 1 → ‖z‖ = 1) :
    Nonempty ((f '' closedBall 0 1 ∪ g '' closedBall 0 1 : Set X) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  set L := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  let ι : planeDisc → ℂ := fun v => L.symm v.1
  have : CompactSpace planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hι : ∀ v, ι v ∈ closedBall (0 : ℂ) 1 := fun v => mem_closedBall_zero_iff.2
    ((L.symm.norm_map v.1).trans_le (mem_closedBall_zero_iff.1 v.2))
  have hιs : ∀ w ∈ closedBall (0 : ℂ) 1, ∃ v, ι v = w := fun w hw =>
    ⟨⟨L w, mem_closedBall_zero_iff.2 ((L.norm_map w).trans_le (mem_closedBall_zero_iff.1 hw))⟩,
      L.symm_apply_apply w⟩
  have hemb : ∀ {g : ℂ → X}, IsDiscMap g → IsEmbedding (g ∘ ι) := fun hg =>
    ((hg.continuousOn.comp_continuous (by fun_prop) hι).isClosedEmbedding fun a b h =>
      Subtype.ext (L.symm.injective (hg.injOn (hι a) (hι b) h))).isEmbedding
  have himg : ∀ g : ℂ → X, range (g ∘ ι) = g '' closedBall 0 1 := fun g => by
    rw [range_comp]
    exact congrArg (g '' ·) (Subset.antisymm (range_subset_iff.2 hι) fun w hw => hιs w hw)
  have himgs : ∀ g : ℂ → X, (g ∘ ι) '' {v | ‖v.1‖ = 1} = g '' sphere 0 1 := fun g => by
    rw [image_comp]
    refine congrArg (g '' ·) (Set.ext fun w => ⟨?_, fun hw => ?_⟩)
    · rintro ⟨v, hv, rfl⟩
      exact mem_sphere_zero_iff_norm.2 ((L.symm.norm_map v.1).trans hv)
    · obtain ⟨v, rfl⟩ := hιs w (sphere_subset_closedBall hw)
      exact ⟨v, (L.symm.norm_map v.1).symm.trans (mem_sphere_zero_iff_norm.1 hw), rfl⟩
  obtain ⟨φ⟩ := nonempty_homeomorph_sphere_of_discs (hemb hf) (hemb hg)
    (by rw [himgs, himgs, hrim]) (by
      rw [himg, himg, himgs]
      rintro _ ⟨⟨w, hw, rfl⟩, hx⟩
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (hint w hw hx)))
  exact ⟨(Homeomorph.setCongr (by rw [himg, himg])).trans φ⟩

end Port
