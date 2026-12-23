import Canon.Lemmas.Manifold3.AttachingCircles
import Canon.Published3.Manifold3.AttachingCircles

/-!
# Attaching circles of the pieces of a splitting

The proofs call closed curves on the common part `H ∩ H'` of two pieces attaching circles of `H`,
`Manifold3.IsAttachingCircles`, whatever the pieces are. The official notion
`Published3.IsAttachingCircles` also says that `H` is a handlebody with the boundary surface
`H ∩ H'`, of as many handles as there are circles. For Heegaard splittings the two agree.

## Main results

* `Published3.Links.AttachingCircles.iff_and_exists_homeomorph`: the comparison for any two pieces.
* `Published3.Links.AttachingCircles.isAttachingCircles_iff`: the agreement for the first piece of a
  Heegaard splitting.
-/

open Set Topology

namespace Published3.Links.AttachingCircles

variable {M : Type*} [TopologicalSpace M] {g : ℕ}

/-- Curves are attaching circles of a handlebody `H` with the boundary surface `H ∩ H'` exactly when
they are attaching circles of the piece `H` in the sense of the proofs and `H` is a handlebody with
this boundary surface. -/
theorem iff_and_exists_homeomorph (H H' : Set M) (γ : Fin g → Circle → M) :
    Published3.IsAttachingCircles H (H ∩ H') γ ↔
      Manifold3.IsAttachingCircles H H' γ ∧ ∃ e : H ≃ₜ Manifold3.handlebody g,
        ∀ x : H, (x : M) ∈ H' ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) := by
  have hx : ∀ x : H, (x : M) ∈ H ∩ H' ↔ (x : M) ∈ H' := fun x => and_iff_right x.2
  have hF : ∀ F : Metric.closedBall (0 : ℂ) 1 → M, range F ⊆ H → ∀ z, F z ∈ H ∩ H' ↔ F z ∈ H' :=
    fun F h z => and_iff_right (h (mem_range_self z))
  constructor
  · intro h
    refine ⟨⟨h.isEmbedding, h.range_subset, h.disjoint, fun i => ?_, h.isConnected⟩, ?_⟩
    · obtain ⟨F, h1, h2, h3, h4⟩ := h.exists_disc i
      exact ⟨F, h1, h2, fun z => (hF F h2 z).symm.trans (h3 z), h4⟩
    · obtain ⟨e, he⟩ := h.exists_homeomorph
      exact ⟨e, fun x => (hx x).symm.trans (he x)⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, e, he⟩
    refine ⟨inter_subset_left, ⟨e, fun x => (hx x).trans (he x)⟩, h1, h2, h3, fun i => ?_, h5⟩
    obtain ⟨F, k1, k2, k3, k4⟩ := h4 i
    exact ⟨F, k1, k2, fun z => (hF F k2 z).trans (k3 z), k4⟩

/-- **Attaching circles.** For a Heegaard splitting of genus `g` into `H₁` and `H₂`, a family of `g`
curves consists of attaching circles of `H₁` in the sense of the proofs exactly when it does so for
the handlebody `H₁` with the boundary surface `H₁ ∩ H₂`. -/
theorem isAttachingCircles_iff [T2Space M] {H₁ H₂ : Set M}
    (h : Manifold3.IsHeegaardSplitting g H₁ H₂) (γ : Fin g → Circle → M) :
    Manifold3.IsAttachingCircles H₁ H₂ γ ↔ Published3.IsAttachingCircles H₁ (H₁ ∩ H₂) γ := by
  rw [iff_and_exists_homeomorph, and_iff_left h.exists_homeomorph_fst]

end Published3.Links.AttachingCircles
