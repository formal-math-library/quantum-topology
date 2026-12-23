/-
Standard Heegaard splittings of the three-sphere through planar wedges of circles.
-/
import Canon.Lemmas.Checks.Proofs.StandardSplitting

/-!
# Standard splittings through planar wedges of circles

A regular neighbourhood of a wedge of `g` round circles in a plane and the rest of the three-sphere
form the standard Heegaard splitting of genus `g`, which is also obtained from the hemispheres by
`g` stabilisations.

## Main results

* `Manifold3.isStandardHeegaardSplitting_iff_exists_isPlanarCircleWedge`: the standard splittings of
  genus `g` are those by planar wedges of `g` circles, up to diffeomorphism.
-/

open Metric Set
open scoped Manifold ContDiff

namespace Manifold3

variable {g : ℕ} {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **Standard splittings through planar wedges.** A pair of subsets of the three-sphere is a
standard Heegaard splitting of genus `g`, obtained from the hemispheres by `g` stabilisations, if
and only if a diffeomorphism of the sphere carries a regular neighbourhood of a wedge of `g` round
circles in a plane onto the first subset and the closure of its complement onto the second. -/
theorem isStandardHeegaardSplitting_iff_exists_isPlanarCircleWedge :
    IsStandardHeegaardSplitting g K₁ K₂ ↔ ∃ Γ N, IsPlanarCircleWedge g Γ ∧
      IsSmoothRegularNeighbourhood Γ N ∧ ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        e '' (Knot.stereoInv '' N) = K₁ ∧ e '' closure (Knot.stereoInv '' N)ᶜ = K₂ := by
  -- the neighbourhood of a wedge and the rest of the sphere are carried to any standard splitting
  have key : ∀ {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)},
      IsStandardHeegaardSplitting g K₁ K₂ → ∀ {Γ N}, IsPlanarCircleWedge g Γ →
      IsSmoothRegularNeighbourhood Γ N → ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        e '' (Knot.stereoInv '' N) = K₁ ∧ e '' closure (Knot.stereoInv '' N)ᶜ = K₂ := by
    intro K₁ K₂ hK Γ N hΓ hN
    obtain ⟨ψ, -, -, hψ⟩ := (heegaardSplitting_sphere_isotopic_standard_proved g).2.2.2 Γ N K₁ K₂ hΓ
      hN hK.isSmoothHeegaardSplitting
    have h := hK.isSmoothHeegaardSplitting.image (ψ 1)
    obtain ⟨φ, -, h₁, h₂⟩ := hK.exists_isotopy_of_isSmoothHeegaardSplitting
      (H₁ := Knot.stereoInv '' N) (H₂ := closure (Knot.stereoInv '' N)ᶜ) (by
        rcases hψ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at h
        exacts [h, h.symm])
    exact ⟨φ 1, h₁, h₂⟩
  constructor
  · intro hK
    obtain ⟨Γ, N, hΓ, hN⟩ := (heegaardSplitting_sphere_isotopic_standard_proved g).1
    exact ⟨Γ, N, hΓ, hN, key hK hΓ hN⟩
  · rintro ⟨Γ, N, hΓ, hN, e, rfl, rfl⟩
    obtain ⟨⟨H₁, H₂, hH⟩, -⟩ := exists_isStandardHeegaardSplitting_proved.2.2 g
    obtain ⟨φ, rfl, rfl⟩ := key hH hΓ hN
    have h := Checks.isStandardHeegaardSplitting_image
      (Checks.isStandardHeegaardSplitting_image hH φ.symm) e
    rwa [φ.symm_image_image, φ.symm_image_image] at h

end Manifold3
