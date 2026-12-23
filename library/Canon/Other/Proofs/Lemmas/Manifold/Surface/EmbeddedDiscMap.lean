import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.Complex.Isometry

/-!
# Disc maps and embedded discs

An embedded closed disc of the Euclidean plane is a disc map of the complex plane, and two disc
maps with the same rim that meet in it alone form a sphere.

## Main results

* `Canon.BoundsDiscIn.exists_discMap`
* `Canon.IsDiscMap.nonempty_homeomorph_sphere_union`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A set that bounds a disc in `A` is the rim of a disc map into `A`. -/
theorem BoundsDiscIn.exists_discMap {A γ : Set X} (h : BoundsDiscIn A γ) :
    ∃ q : ℂ → X, IsDiscMap q ∧ MapsTo q (closedBall 0 1) A ∧ q '' sphere 0 1 = γ := by
  classical
  obtain ⟨g, hg, hgA, hgr⟩ := h
  set L := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, L z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z hz => mem_closedBall_zero_iff.2 ((L.norm_map z).trans_le (mem_closedBall_zero_iff.1 hz))
  let q : ℂ → X := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then g ⟨L z, hmem z hz⟩
    else g ⟨L 0, hmem 0 (mem_closedBall_self zero_le_one)⟩
  have hq : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), q z = g ⟨L z, hmem z hz⟩ := fun z hz => dif_pos hz
  refine ⟨q, ⟨?_, fun a ha b hb hab => ?_⟩, fun z hz => (hq z hz) ▸ hgA (mem_range_self _), ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun z : closedBall (0 : ℂ) 1 => g ⟨L z.1, hmem z.1 z.2⟩ :=
      hg.continuous.comp ((L.continuous.comp continuous_subtype_val).subtype_mk
        fun z : closedBall (0 : ℂ) 1 => hmem z.1 z.2)
    refine hc.congr fun z => ?_
    rw [Set.domRestrict_apply, hq z.1 z.2]
  · rw [hq a ha, hq b hb] at hab
    exact L.injective (congrArg Subtype.val (hg.injective hab))
  · rw [← hgr]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨L z, hmem z (sphere_subset_closedBall hz)⟩, ?_,
        (hq z (sphere_subset_closedBall hz)).symm⟩
      show ‖L z‖ = 1
      exact (L.norm_map z).trans (mem_sphere_zero_iff_norm.1 hz)
    · rintro ⟨v, hv, rfl⟩
      have hv' : L.symm v.1 ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 ((L.symm.norm_map v.1).trans hv)
      refine ⟨L.symm v.1, hv', ?_⟩
      rw [hq _ (sphere_subset_closedBall hv')]
      simp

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

end Canon
