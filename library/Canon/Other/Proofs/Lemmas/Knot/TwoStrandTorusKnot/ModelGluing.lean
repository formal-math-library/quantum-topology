import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Diffeomorph
import Canon.Other.Proofs.Lemmas.Knot.Seifert.TubeGerm
import Canon.Other.Proofs.Lemmas.Knot.Tube.SmoothSurgeryTransport
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.ModelIsotopy
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.ModelTubeSmooth

/-!
# Surgery on the torus knot along the model tube

A surgery on the torus knot of type `(2, 2n + 1)` is also one on the model knot, glued along the
model tube.

## Main results

* `Canon.TwoStrandTorusKnot.exists_modelGluing`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.TwoStrandTorusKnot

variable (n : ℕ)

/-- An orientation-preserving diffeomorphism of the sphere carries the torus knot onto the
model. -/
theorem exists_diffeomorph_image_torusLink :
    ∃ g : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) g ∧
        g '' (Link.torusLink 2 (2 * n + 1)).sphereImage = knot n := by
  obtain ⟨ψ, hψ⟩ := exists_isotopy_image_torusLink n
  obtain ⟨g, hg, hgv⟩ := (ψ.trans (dilationIsotopy (Real.log (1 / √3)))
    ).exists_preserving_sphereDiffeomorph (Link.torusLink 2 (2 * n + 1)).isCompact_image
  refine ⟨g, hg, ?_⟩
  rw [← hψ, Link.sphereImage, image_image]
  exact image_congr fun x hx => hgv x hx

/-- A surgery on the torus knot is glued along the model tube of the model knot. -/
theorem exists_modelGluing {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : ManifoldOrientation (𝓡 3) N} {p q : ℤ}
    (h : IsSmoothRationalSurgery o (Link.torusLink 2 (2 * n + 1)).sphereImage p q) :
    ∃ σ ψ, IsRationalSurgeryGluing o (knot n) p q (modelTubeMap n) σ ψ := by
  obtain ⟨τ, σ, ψ, h⟩ := h
  obtain ⟨g, hg, hgK⟩ := exists_diffeomorph_image_torusLink n
  have h₁ := h.comp_diffeomorph g hg
  rw [hgK] at h₁
  obtain ⟨Φ, R, δ, hΦ, hΦK, hR, hδ, heq⟩ :=
    h₁.tube.exists_diffeomorph_germ (isSeifertFramedTube_modelTubeMap n)
  have h₂ := h₁.comp_diffeomorph Φ hΦ
  rw [hΦK] at h₂
  have hRR : ∀ x, R (R x) = x ∧ ‖(R x).2‖ = ‖x.2‖ := by
    rcases hR with rfl | rfl
    exacts [fun _ => ⟨rfl, rfl⟩, fun x => by simp [tubeReversal_apply]]
  obtain ⟨σ', hσ'⟩ := h₂.of_germ (isSeifertFramedTube_modelTubeMap n) hR hδ fun x hx => by
    rw [Function.comp_apply, heq _ (by rwa [(hRR x).2]), (hRR x).1]
  exact ⟨σ', _, hσ'⟩

end Canon.TwoStrandTorusKnot

end
