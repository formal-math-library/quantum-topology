import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# A connected complement of a sphere bounding a ball

A ball is open off its sphere, so when the complement of the sphere is connected the ball is the
whole manifold.

## Main results

* `Canon.BoundsBall.nonempty_homeomorph_closedBall`
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- In a boundaryless 3-manifold a set bounding a ball and having connected complement makes the
manifold a ball. -/
theorem BoundsBall.nonempty_homeomorph_closedBall {N : Type*} [TopologicalSpace N] [T2Space N]
    (hN : manifoldInterior 3 N = univ) {S : Set N} (hS : BoundsBall S) (hns : IsConnected Sᶜ) :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ N) := by
  obtain ⟨f, hf, hfS⟩ := hS
  let g : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → N := f ∘ inclusion ball_subset_closedBall
  have hgi : Function.Injective g := hf.injective.comp (inclusion_injective _)
  have hopen : IsOpenMap g := isOpenMap_of_injective_interior (n := 3)
    (fun x =>
      have : Nonempty (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨x⟩
      ⟨IsOpenEmbedding.toOpenPartialHomeomorph _ isOpen_ball.isOpenEmbedding_subtypeVal,
        mem_univ x⟩)
    (fun y => eq_univ_iff_forall.1 hN y) (hf.continuous.comp (continuous_inclusion _)) hgi
  have hcomp : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hsplit : ∀ p, f p ∉ S → f p ∈ range g := fun p hp => by
    have h1 : ‖(p : EuclideanSpace ℝ (Fin 3))‖ < 1 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2) fun h => hp (hfS ▸ mem_image_of_mem f h)
    exact ⟨⟨p, mem_ball_zero_iff.2 h1⟩, rfl⟩
  have hgS : range g ⊆ Sᶜ := by
    rintro _ ⟨q, rfl⟩ h
    obtain ⟨p, hp, hpq⟩ := hfS.symm.subset h
    rw [hf.injective hpq] at hp
    exact (ne_of_lt (mem_ball_zero_iff.1 q.2)) hp
  have hsub : Sᶜ ⊆ range g := by
    refine hns.isPreconnected.subset_left_of_subset_union hopen.isOpen_range hcomp.isOpen_compl
      (disjoint_compl_right.mono_left ?_) (fun x hx => ?_) ?_
    · rintro _ ⟨q, rfl⟩
      exact mem_range_self _
    · by_cases h : x ∈ range f
      · obtain ⟨p, rfl⟩ := h
        exact .inl (hsplit p hx)
      · exact .inr h
    · exact ⟨g ⟨0, mem_ball_self one_pos⟩, hgS (mem_range_self _), mem_range_self _⟩
  have hsurj : Function.Surjective f := fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨p, -, hp⟩ := hfS.symm.subset hx
      exact ⟨p, hp⟩
    · obtain ⟨q, hq⟩ := hsub hx
      exact ⟨_, hq⟩
  exact ⟨hf.toHomeomorphOfSurjective hsurj⟩

end Canon

end
