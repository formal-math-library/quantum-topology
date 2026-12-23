/-
The choices in a standard Heegaard splitting of the three-sphere are harmless.
-/
import Canon.Manifold3.WaldhausenSphere.Proofs.Waldhausen

/-!
# Independence of the choices in a standard splitting

A standard splitting depends on the charts of the handles and on their roundings.  By Waldhausen's
theorem none of this matters up to isotopy: every smooth splitting of the three-sphere is carried
to every standard one of the same genus, piece by piece in order.  In particular this holds for a
standard splitting whose handles all lie on the first piece, over the hemispheres themselves: every
standard splitting is isotopic to one made by that literal construction.

## Main results

* `Manifold3.IsStandardHeegaardSplitting.isSmoothHeegaardSplitting`: a standard splitting of genus
  `g` is a smooth Heegaard splitting of genus `g`.
* `Manifold3.IsStandardHeegaardSplitting.exists_isotopy_of_isSmoothHeegaardSplitting`: every
  smooth splitting of genus `g` is isotopic to it, respecting the order of the pieces.
* `Manifold3.IsStandardHeegaardSplitting.exists_isotopy`: two standard splittings of one genus are
  isotopic, respecting the order of the pieces.
* `Manifold3.IsStandardHeegaardSplitting.exists_isotopy_stabilisedHemispheres`: every standard
  splitting is isotopic to stabilised hemispheres.
-/

open scoped Manifold ContDiff

namespace Manifold3

namespace IsStandardHeegaardSplitting

variable {g : ℕ} {H₁ H₂ K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A standard splitting of genus `g` is a smooth Heegaard splitting of genus `g`. -/
theorem isSmoothHeegaardSplitting (h : IsStandardHeegaardSplitting g K₁ K₂) :
    IsSmoothHeegaardSplitting g K₁ K₂ :=
  ((exists_isStandardHeegaardSplitting_proved.2.2 g).2 _ _ h).1

/-- An isotopy of the three-sphere carries any smooth Heegaard splitting of genus `g` to any
standard one, the first piece to the first and the second to the second.

Route: Waldhausen's classification of free splittings gives a motion of the sphere between any two
(`WaldhausenSphere.exists_motion_of_isSmoothHeegaardSplitting`), and both pairs are sides of free
splittings (`WaldhausenSphere.exists_isFreeSplitting_sphere`). -/
theorem exists_isotopy_of_isSmoothHeegaardSplitting (h : IsStandardHeegaardSplitting g K₁ K₂)
    (hH : IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ ψ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ψ 1 '' H₁ = K₁ ∧ ψ 1 '' H₂ = K₂ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace Canon.SphereThree := Canon.simplyConnectedSpace_sphere (by simp)
  have hred : ∀ f : Canon.SphereThree → ℝ, WaldhausenSphere.IsFreeSplitting f →
      WaldhausenSphere.IsWeaklyReducible f → WaldhausenSphere.IsReducible f := fun f hf hw =>
    WaldhausenSphere.isReducible_of_isWeaklyReducible
      (Manifold.Orientation.ofOther (Canon.ManifoldOrientation.sphere 3)) hf hw
  obtain ⟨k, hk, hkg, h₁, h₂⟩ :=
    WaldhausenSphere.exists_isFreeSplitting_sphere h.isSmoothHeegaardSplitting
  obtain ⟨T, hT₁, hT₂, -⟩ := WaldhausenSphere.exists_motion_of_isSmoothHeegaardSplitting
    (fun _ _ ha hag hb hbg => WaldhausenSphere.exists_homeomorph_sides hred ha hag hb hbg)
    hH hk hkg
  obtain ⟨ψ, hψ, hψT⟩ := exists_isotopy_of_motion T
  simp only [← funext (hψT 1)] at hT₁ hT₂
  exact ⟨ψ, hψ, hT₁.trans h₁, hT₂.trans h₂⟩

/-- Two standard splittings of the same genus are isotopic, the order of the pieces respected. -/
theorem exists_isotopy (h : IsStandardHeegaardSplitting g K₁ K₂)
    (h' : IsStandardHeegaardSplitting g H₁ H₂) :
    ∃ ψ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ψ 1 '' H₁ = K₁ ∧ ψ 1 '' H₂ = K₂ :=
  h.exists_isotopy_of_isSmoothHeegaardSplitting h'.isSmoothHeegaardSplitting

/-- Every standard splitting is isotopic to stabilised hemispheres of the same genus, the order
of the pieces respected, so the wider notion adds nothing up to isotopy. -/
theorem exists_isotopy_stabilisedHemispheres (h : IsStandardHeegaardSplitting g K₁ K₂) :
    ∃ H₁ H₂, FurtherTheory.IsStabilisedHemispheres g H₁ H₂ ∧
      ∃ ψ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ψ 1 '' H₁ = K₁ ∧ ψ 1 '' H₂ = K₂ := by
  obtain ⟨⟨H₁, H₂, hn⟩, hall⟩ := exists_isStandardHeegaardSplitting_proved.2.1.2 g
  exact ⟨H₁, H₂, hn, h.exists_isotopy_of_isSmoothHeegaardSplitting (hall _ _ hn).1⟩

end IsStandardHeegaardSplitting

end Manifold3
