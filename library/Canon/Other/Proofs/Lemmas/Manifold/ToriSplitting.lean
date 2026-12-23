import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Handlebody
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Canon.Other.Proofs.Manifold.SolidTorus

/-!
# The genus-one Heegaard splitting of the three-sphere

The standard solid torus and the solid torus with the planes exchanged split the three-sphere.
-/

noncomputable section

open Metric Set Topology WithLp Module

namespace Canon

/-- The standard solid torus and its complementary solid torus split the 3-sphere in genus one. -/
theorem isHeegaardSplitting_standardTori :
    IsHeegaardSplitting 1 (range standardTube) (range (planeSwap ∘ standardTube)) := by
  have hτ := isTube_standardTube
  have hb : manifoldBoundary 3 SolidTorus = SolidTorus.boundary := by
    ext p
    rw [mem_manifoldBoundary_solidTorus_iff]
    constructor
    · intro hp
      exact ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp⟩), rfl⟩
    · rintro ⟨t, rfl⟩
      simp [SolidTorus.boundaryMap, Circle.norm_coe]
  have key : ∀ {f : SolidTorus → SphereThree}, IsEmbedding f →
      IsClosed (range f) ∧ IsHandlebody 1 (range f) ∧
        Subtype.val '' manifoldBoundary 3 (range f) = f '' SolidTorus.boundary := by
    intro f hf
    have : CompactSpace ClosedDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine ⟨(isCompact_range hf.continuous).isClosed, ?_, ?_⟩
    · obtain ⟨e⟩ := SolidTorus.isHandlebody_one
      exact ⟨hf.toHomeomorph.symm.trans e⟩
    · rw [← image_manifoldBoundary hf.toHomeomorph, hb, image_image]
      rfl
  obtain ⟨hU, hU', hUb⟩ := key hτ.isEmbedding
  obtain ⟨hV, hV', hVb⟩ := key (planeSwap.isEmbedding.comp hτ.isEmbedding)
  have hi : range standardTube ∩ range (planeSwap ∘ standardTube) =
      standardTube '' SolidTorus.boundary := by
    rw [← knotExterior_standardTube, inter_comm, hτ.knotExterior_inter_range]
  refine ⟨hU, hV, ?_, hU', hV', hUb.trans hi.symm, hVb.trans (Eq.trans ?_ hi.symm)⟩
  · rw [← knotExterior_standardTube, union_comm, hτ.knotExterior_union_range]
  · simp only [SolidTorus.boundary, ← range_comp]
    ext q
    constructor
    · rintro ⟨⟨z, w⟩, rfl⟩
      exact ⟨(w, z), (planeSwap_standardTube_boundaryMap z w).symm⟩
    · rintro ⟨⟨z, w⟩, rfl⟩
      exact ⟨(w, z), planeSwap_standardTube_boundaryMap w z⟩

end Canon

end
