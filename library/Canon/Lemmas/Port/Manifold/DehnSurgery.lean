import Canon.Lemmas.Port.Manifold.Tube.Exterior
import Canon.Lemmas.Port.Notions.Manifold.DehnFilling

/-!
# Surgeries with known result

Surgery along the meridian gives the space back, and in the standard genus one splitting of the
3-sphere the slopes `1 / n` of the unknot give the 3-sphere again.
-/

noncomputable section

open Topology

namespace Port

open SolidTorus

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

/-- Surgery along a tube, given by a homeomorphism onto the exterior of a second tube: the slope
is that of the curve carried to the meridian of the second tube. -/
theorem IsTube.isDehnSurgery_of_homeomorph_exterior {Y : Type*} [TopologicalSpace Y] [T2Space X]
    [T2Space Y] (h : IsTube τ) {σ : SolidTorus → Y} (hσ : IsTube σ)
    (φ : knotExterior τ ≃ₜ knotExterior σ) (g : Torus ≃ₜ Torus)
    (hφ : ∀ t, φ (h.isTubeFamily.boundaryTorus () t) = hσ.isTubeFamily.boundaryTorus () (g t))
    (s : Slope) (hs : s.IsRepresentedBy (g ⁻¹' SolidTorus.meridian)) :
    IsDehnSurgery τ s Y := by
  refine ⟨h.isTubeFamily, fun x => (φ x : Y), fun _ => σ, ?_⟩
  have hval : ∀ t, (φ (h.isTubeFamily.boundaryTorus () t) : Y) = σ (boundaryMap (g t)) :=
    fun t => congrArg Subtype.val (hφ t)
  have hbd : Set.range (fun x => (φ x : Y)) = knotExterior σ := by
    rw [show (fun x => (φ x : Y)) = Subtype.val ∘ φ from rfl, φ.surjective.range_comp,
      Subtype.range_coe]
  refine
    { isEmbedding := fun _ => ?_
      isClosedEmbedding := hσ.isClosed_knotExterior.isClosedEmbedding_subtypeVal.comp
        φ.isClosedEmbedding
      isClosedEmbedding_solidTorus := fun _ => hσ.isEmbedding.continuous.isClosedEmbedding
        hσ.isEmbedding.injective
      disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      union_eq_univ := by rw [Set.iUnion_const, hbd, hσ.knotExterior_union_range]
      inter_eq := fun _ => by rw [hbd, hσ.knotExterior_inter_range]
      image_torus := fun _ => ?_
      meridian_slope := fun _ => ?_ }
  · exact IsEmbedding.of_comp ((h.isEmbedding.continuous.comp continuous_boundaryMap).subtype_mk _)
      continuous_subtype_val (h.isEmbedding.comp
        (continuous_boundaryMap.isClosedEmbedding boundaryMap_injective).isEmbedding)
  · rw [← Set.range_comp, SolidTorus.boundary, ← Set.range_comp]
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨g t, (hval t).symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨g.symm t, (hval _).trans (by rw [g.apply_symm_apply]; rfl)⟩
  · convert hs using 1
    ext t
    simp only [Set.mem_preimage, Set.mem_image, Function.comp_apply, hval]
    exact ⟨fun ⟨u, hu, e⟩ => boundaryMap_injective (hσ.isEmbedding.injective e) ▸ hu,
      fun ht => ⟨g t, ht, rfl⟩⟩

end Port
