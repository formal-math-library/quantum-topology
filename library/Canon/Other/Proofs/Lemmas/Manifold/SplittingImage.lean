import Canon.Other.Proofs.Lemmas.Floer.Heegaard.DiscSystem
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Homeomorphic images of Heegaard splittings

A homeomorphism carries a Heegaard splitting to a Heegaard splitting and a disc system to a disc
system.
-/

noncomputable section

open Set Function

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A homeomorphism carries a Heegaard splitting to a Heegaard splitting. -/
theorem IsHeegaardSplitting.image {g : ℕ} {U V : Set M} (hs : IsHeegaardSplitting g U V)
    (h : M ≃ₜ N) : IsHeegaardSplitting g (h '' U) (h '' V) := by
  have hb : ∀ W : Set M, Subtype.val '' manifoldBoundary 3 (h '' W) =
      h '' (Subtype.val '' manifoldBoundary 3 W) := fun W => by
    rw [← image_manifoldBoundary (h.image W), image_image, image_image]
    rfl
  exact
    { isClosed_left := h.isClosed_image.2 hs.isClosed_left
      isClosed_right := h.isClosed_image.2 hs.isClosed_right
      union_eq_univ := by rw [← image_union, hs.union_eq_univ, image_univ, h.surjective.range_eq]
      isHandlebody_left := hs.isHandlebody_left.map fun e => (h.image U).symm.trans e
      isHandlebody_right := hs.isHandlebody_right.map fun e => (h.image V).symm.trans e
      inter_eq_boundary_left := by rw [hb, hs.inter_eq_boundary_left, image_inter h.injective]
      inter_eq_boundary_right := by rw [hb, hs.inter_eq_boundary_right, image_inter h.injective] }

namespace Floer.Heegaard

/-- A homeomorphism carries a disc system to a disc system. -/
theorem BoundsDiscSystem.imageHomeomorph {m : ℕ} {U F : Set M} {c : Fin m → Set M}
    (hU : BoundsDiscSystem U F c) (h : M ≃ₜ N) :
    BoundsDiscSystem (h '' U) (h '' F) fun i => h '' c i :=
  (hU.image (h.isEmbedding.comp Topology.IsEmbedding.subtypeVal)).congr_boundary fun x hx => by
    obtain ⟨u, hu, rfl⟩ := hx
    simp [h.injective.mem_set_image, hu]

end Floer.Heegaard

end Canon

end
