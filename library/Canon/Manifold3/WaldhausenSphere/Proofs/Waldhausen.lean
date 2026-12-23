/-
Heegaard splittings of the three-sphere: proof of Waldhausen's theorem.
-/
import Canon.Bridge.Proofs.Waldhausen.Classification
import Canon.Bridge.Proofs.Waldhausen.Homeomorphism
import Canon.Bridge.Proofs.Waldhausen.WeakReducible

/-!
# Waldhausen's theorem: proof

* `Manifold3.heegaardSplitting_sphere_isotopic_standard_proved`: a Heegaard splitting of the
  three-sphere is isotopic to the one by the boundary of a regular neighbourhood of a planar
  wedge of circles.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Waldhausen's theorem.** Regular neighbourhoods of planar wedges of `g` circles exist, their
boundaries give one Heegaard surface of genus `g` up to ambient isotopy, and every Heegaard
splitting of genus `g` of the three-sphere is carried to it by an isotopy.

Route: not edge slides of a spine in thin position, as on the cited page, but the classical
chain through weak reducibility, for free splittings: functions whose two sides have free
fundamental groups (`WaldhausenSphere.IsFreeSplitting`). For genus at least two a sweep of heights
between two compressing discs shows that they are weakly reducible
(`WaldhausenSphere.Sweep.isWeaklyReducible_of_two_le_genus`), and after Casson and Gordon weakly
reducible ones are reducible, by a minimal pair of systems of discs
(`WaldhausenSphere.isReducible_of_isWeaklyReducible`). Genus one is settled by the lattice of the
torus (`WaldhausenSphere.nonempty_diagonalSystem_one`). A reducing sphere bounds balls by
Alexander's theorem (`Canon.Chartwise.spheresBoundBalls_sphereThree`) and divides a splitting into
two of smaller genus, so by induction every splitting has diagonal systems of discs
(`WaldhausenSphere.nonempty_diagonalSystem_of_isReducible`). Hence two of one genus correspond
side to side under a diffeomorphism (`WaldhausenSphere.exists_diffeomorph_of_diagonalSystem`), and
a homeomorphism of such pairs gives an isotopy by smoothing, the disc theorem and a squeezing
motion (`Manifold3.exists_motion_of_homeomorph_sides`). The theorem of Reidemeister and Singer is
not used. -/
theorem heegaardSplitting_sphere_isotopic_standard_proved (g : ℕ) :
    (∃ Γ N, IsPlanarCircleWedge g Γ ∧ IsSmoothRegularNeighbourhood Γ N) ∧
    (∀ Γ N, IsPlanarCircleWedge g Γ → IsSmoothRegularNeighbourhood Γ N →
      IsHeegaardSurface g (Knot.stereoInv '' frontier N)) ∧
    (∀ Γ N Γ' N', IsPlanarCircleWedge g Γ → IsSmoothRegularNeighbourhood Γ N →
      IsPlanarCircleWedge g Γ' → IsSmoothRegularNeighbourhood Γ' N' →
      Skein.AmbientIsotopic (𝓡 3) (Knot.stereoInv '' frontier N)
        (Knot.stereoInv '' frontier N')) ∧
    ∀ Γ N (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      IsPlanarCircleWedge g Γ → IsSmoothRegularNeighbourhood Γ N →
      IsSmoothHeegaardSplitting g H₁ H₂ →
      ∃ ψ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
          ψ 1 '' (H₁ ∩ H₂) = Knot.stereoInv '' frontier N ∧
          ((ψ 1 '' H₁ = Knot.stereoInv '' N ∧ ψ 1 '' H₂ = closure (Knot.stereoInv '' N)ᶜ) ∨
            (ψ 1 '' H₁ = closure (Knot.stereoInv '' N)ᶜ ∧ ψ 1 '' H₂ = Knot.stereoInv '' N)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace Canon.SphereThree := Canon.simplyConnectedSpace_sphere (by simp)
  have hred : ∀ f : Canon.SphereThree → ℝ, WaldhausenSphere.IsFreeSplitting f →
      WaldhausenSphere.IsWeaklyReducible f → WaldhausenSphere.IsReducible f := fun f hf hw =>
    WaldhausenSphere.isReducible_of_isWeaklyReducible
      (Manifold.Orientation.ofOther (Canon.ManifoldOrientation.sphere 3)) hf hw
  have hclass := fun h k hh hhg hk hkg =>
    WaldhausenSphere.exists_homeomorph_sides hred (g := g) (h := h) (k := k) hh hhg hk hkg
  refine ⟨WaldhausenSphere.exists_wedge_regularNeighbourhood g, fun Γ N hΓ hN => ?_,
    fun Γ N Γ' N' hΓ hN hΓ' hN' => ?_, fun Γ N H₁ H₂ hΓ hN hH => ?_⟩
  · exact (WaldhausenSphere.isotopic_regularNeighbourhood hclass hΓ hN).1
  · exact (WaldhausenSphere.isotopic_regularNeighbourhood hclass hΓ hN).2.1 hΓ' hN'
  · obtain ⟨ψ, hψ, h₀, h₁, h₂⟩ :=
      (WaldhausenSphere.isotopic_regularNeighbourhood hclass hΓ hN).2.2 hH
    exact ⟨ψ, hψ, h₀, Or.inr ⟨h₁, h₂⟩⟩
end Manifold3
