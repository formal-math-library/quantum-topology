import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets

/-!
# Fillings of moved pieces

A filling of a piece is one of each piece with the same sets, and of the piece pulled back by a
diffeomorphism.

## Main results

* `Canon.Sutured.IsFilling.hasSameSets`, `Canon.Sutured.IsFilling.comap`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
variable {ι : N → M} {γ : ℝ → M} {P P' : Piece N} {Q : Piece M}

/-- A filling is one of each piece with the same sets. -/
theorem IsFilling.hasSameSets (h : IsFilling ι γ P Q) (hPP' : P.HasSameSets P') :
    IsFilling ι γ P' Q := by
  obtain ⟨e, τ, hch, hconst, hdisj, hcov⟩ := h.exists_charts
  obtain ⟨U, hU, hPU, hemb, hs, hd⟩ := h.exists_nhds
  refine ⟨h.filled, h.continuous_core, h.periodic_core, fun s => hPP'.side_eq ▸ h.core_notMem s,
    ⟨U, hU, hPP'.side_eq ▸ hPU, hemb, hs, hd⟩, hPP'.side_eq ▸ h.subset, ⟨e, τ, ?_, ?_, ?_, ?_⟩,
    fun x hx hxQ => ?_⟩
  · intro x hx
    rw [hPP'.filled_eq] at hx
    have H := hch x hx
    exact ⟨H.contMDiffOn, H.isOpenEmbedding, H.bijective, by rw [hPP'.filled_eq]; exact H.circle,
      by rw [hPP'.side_eq]; exact H.mem_side, fun p hp y hy hyp => by
        rw [hPP'.edge_eq] at hy
        rw [hPP'.sign_pos_iff hy, hPP'.sign_eq_zero_iff hy]
        exact H.sign_edge p hp y hy hyp,
      H.axis, H.core, H.isHandleProfile, H.mem_filling, H.sign_cap⟩
  · simpa only [hPP'.filled_eq] using hconst
  · simpa only [hPP'.filled_eq] using hdisj
  · simpa only [hPP'.filled_eq, hPP'.side_eq] using hcov
  · rw [hPP'.edge_eq] at hx
    rw [hPP'.sign_pos_iff hx, hPP'.sign_eq_zero_iff hx]
    exact h.sign x hx hxQ

variable {N' : Type} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']

/-- A filling is one of the piece pulled back by a diffeomorphism. -/
theorem IsFilling.comap (h : IsFilling ι γ P Q) (d : N' ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) :
    IsFilling (ι ∘ d) γ (P.comap d) Q := by
  obtain ⟨e, τ, hch, hconst, hdisj, hcov⟩ := h.exists_charts
  obtain ⟨U, hU, hPU, hemb, hs, hd⟩ := h.exists_nhds
  have himg : ∀ S : Set N, (ι ∘ d) '' (d ⁻¹' S) = ι '' S := fun S => by
    rw [image_comp, image_preimage_eq (f := ⇑d) S d.surjective]
  have hcomp : ∀ x, d ⁻¹' connectedComponentIn P.filled (d x) =
      connectedComponentIn (P.comap d).filled x := fun x => by
    by_cases hx : d x ∈ P.filled
    · have := d.toHomeomorph.symm.image_connectedComponentIn hx
      rw [Homeomorph.image_symm] at this
      simpa using this
    · rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty (by exact hx),
        preimage_empty]
  refine ⟨h.filled, h.continuous_core, h.periodic_core, fun s => ?_,
    ⟨d ⁻¹' U, hU.preimage d.continuous, preimage_mono hPU, ?_,
      hs.comp d.contMDiff.contMDiffOn fun y hy => hy, fun y hy => ?_⟩, ?_,
    ⟨e ∘ d, τ ∘ d, fun x hx => ?_, fun x hx y hy => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩,
    fun x hx => h.sign (d x) hx⟩
  · rw [Piece.comap_side, himg]
    exact h.core_notMem s
  · exact hemb.comp ((d.toHomeomorph.subtype fun y => Iff.rfl :
      ↥(d ⁻¹' U) ≃ₜ ↥U).isOpenEmbedding)
  · have hm : MDifferentiableAt (𝓡 3) (𝓡 3) ι (d y) :=
      (hs.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    rw [mfderiv_comp y hm (d.mdifferentiable (by simp) y), ContinuousLinearMap.coe_comp]
    exact (hd _ hy).comp
      ((d.mfderivToContinuousLinearEquiv (by simp) y).bijective)
  · rw [Piece.comap_side, himg]
    exact h.subset
  · have H := hch (d x) hx
    exact ⟨H.contMDiffOn, H.isOpenEmbedding, H.bijective,
      by rw [← hcomp, himg]; exact H.circle,
      by rw [Piece.comap_side, himg]; exact H.mem_side,
      fun p hp y hy hyp => H.sign_edge p hp (d y) hy hyp,
      H.axis, H.core, H.isHandleProfile, H.mem_filling, H.sign_cap⟩
  · rw [← hcomp x] at hy
    exact hconst (d x) hx (d y) hy
  · rw [← hcomp x] at hxy
    exact hdisj (d x) hx (d y) hy hxy
  · rw [Piece.comap_side, himg] at hy
    obtain ⟨x, hx, hxy⟩ := hcov y hy
    exact ⟨d.symm x, by simpa using hx, by simpa using hxy⟩

end Canon.Sutured

end
