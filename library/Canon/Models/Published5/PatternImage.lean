/-
Boundary patterns under homeomorphisms.
-/
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.MarkedSurface.Naturality
import Canon.Published5.BoundaryPattern

/-!
# Boundary patterns under homeomorphisms

## Main results

* `Published5.isBoundaryPattern_image_iff`, `Published5.isTrivialSide_image_iff`: a homeomorphism
  preserves and reflects boundary patterns and trivial sides.
* `Published5.isUseful_image_iff`: usefulness of a pattern drawn on a model of the boundary.
-/

open Set Topology MarkedSurface

namespace Published5

variable {S T X : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace X]
  {P C E : Set S}

theorem planarAt_image_iff (h : S ≃ₜ T) {x : S} {A : Set ℂ} :
    PlanarAt (h '' P) (h x) A ↔ PlanarAt P x A := by
  refine ⟨fun hP => ?_, PlanarAt.image h⟩
  simpa only [h.symm_apply_apply, image_image, image_id'] using hP.image h.symm

theorem transverse_image_iff (h : S ≃ₜ T) :
    Transverse ∅ (h '' P) (h '' C) ↔ Transverse ∅ P C := by
  refine ⟨fun hP => ?_, fun hP => image_empty h ▸ hP.image h⟩
  simpa only [h.symm_apply_apply, image_image, image_id', image_empty] using hP.image h.symm

theorem isBoundaryPattern_image_iff (h : S ≃ₜ T) :
    IsBoundaryPattern (h '' P) ↔ IsBoundaryPattern P := by
  simp only [IsBoundaryPattern, h.isCompact_image, forall_mem_image, planarAt_image_iff]

theorem IsTrivialSide.image (h : S ≃ₜ T) (hE : IsTrivialSide P C E) :
    IsTrivialSide (h '' P) (h '' C) (h '' E) := by
  obtain ⟨e, dirs, he, rfl, rfl, hdirs, heP⟩ := hE
  refine ⟨h ∘ e, dirs, h.isEmbedding.comp he, range_comp h e, image_comp h e _, hdirs, ?_⟩
  rw [preimage_comp, h.injective.preimage_image, heP]

theorem isTrivialSide_image_iff (h : S ≃ₜ T) :
    IsTrivialSide (h '' P) (h '' C) (h '' E) ↔ IsTrivialSide P C E := by
  refine ⟨fun hE => ?_, IsTrivialSide.image h⟩
  simpa only [h.symm_apply_apply, image_image, image_id'] using hE.image h.symm

/-- Let `h` be a homeomorphism of a surface with the boundary of a 3-manifold.  A pattern of the
surface is useful in the 3-manifold if every properly embedded disc with at most three crossings has
a trivial side in the surface. -/
theorem isUseful_image_iff (h : S ≃ₜ TopManifold.boundary 3 X) :
    IsUseful (h '' P) ↔ IsBoundaryPattern P ∧ ∀ D : Set X, Manifold3.IsProperDisc D →
      Transverse ∅ P {x | (h x : X) ∈ D} → (P ∩ {x | (h x : X) ∈ D}).encard ≤ 3 →
        ∃ E, IsTrivialSide P {x | (h x : X) ∈ D} E := by
  refine and_congr (isBoundaryPattern_image_iff h) (forall₂_congr fun D _ => ?_)
  have hD : Subtype.val ⁻¹' D = h '' {x | (h x : X) ∈ D} := (h.image_preimage _).symm
  rw [hD, transverse_image_iff, ← image_inter h.injective, h.injective.encard_image]
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  exact (h.surjective.image_surjective.exists (p := fun E => IsTrivialSide (h '' P) _ E)).trans
    (exists_congr fun E => isTrivialSide_image_iff h)

/-- A homeomorphism of 3-manifolds preserves and reflects useful patterns. -/
theorem isUseful_homeomorph_iff {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    {P : Set (TopManifold.boundary 3 X)} :
    IsUseful {y : TopManifold.boundary 3 Y | ∃ x ∈ P, e x = y} ↔ IsUseful P := by
  let h : TopManifold.boundary 3 X ≃ₜ TopManifold.boundary 3 Y :=
    (e.image _).trans (Homeomorph.setCongr (TopManifold.image_boundary e))
  have hP : {y : TopManifold.boundary 3 Y | ∃ x ∈ P, e x = y} = h '' P := by
    ext y
    exact exists_congr fun x => and_congr_right fun _ => (Subtype.ext_iff (a1 := h x)).symm
  rw [hP, isUseful_image_iff, IsUseful]
  refine and_congr_right fun _ => (e.surjective.image_surjective.forall).trans
    (forall_congr' fun D => ?_)
  have hD : {x | (h x : Y) ∈ e '' D} = Subtype.val ⁻¹' D :=
    Set.ext fun x => e.injective.mem_set_image
  rw [hD, Manifold3.isProperDisc_image_iff]

end Published5
