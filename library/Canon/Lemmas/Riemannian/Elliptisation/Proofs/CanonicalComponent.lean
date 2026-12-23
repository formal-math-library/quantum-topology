/-
Closed three-manifolds made up of canonical neighbourhoods.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.CanonicalCover
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.SpaceForm
import Canon.Riemannian.PositiveRicci.Proofs

/-!
# Manifolds made up of canonical neighbourhoods

* `Riemannian.Surgery.exists_isSphericalSpaceForm_of_canonical`: a closed connected three-manifold
  all of whose points have canonical neighbourhoods, and with finite fundamental group, is a
  spherical space form once `ε` is small.

Route: a component of positive Ricci curvature is one by Hamilton's theorem
(`exists_constantPositiveCurvature_of_positiveRicci_proved`); without one the manifold is covered
by necks and caps (`exists_isSphericalSpaceForm_of_neck_or_cap`).
-/

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- **A closed connected three-manifold with finite fundamental group, all of whose points have
canonical neighbourhoods, is a spherical space form** once `ε` is small. -/
theorem exists_isSphericalSpaceForm_of_canonical :
    ∃ ε₀ > 0, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      (ε C : ℝ), 0 < ε → ε ≤ ε₀ → (∀ x, IsCanonicalAt g ε C x) →
      ∀ m : M, Finite (FundamentalGroup M m) → IsSphericalSpaceForm 3 M := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_isSphericalSpaceForm_of_neck_or_cap.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro M _ _ _ _ _ _ g ε C hε hεε hcn m hm
  by_cases hpos : ∃ x, IsPositiveComponentPoint g C x
  · obtain ⟨x, hx⟩ := hpos
    have hg : HasPositiveRicciCurvature g := fun z v hv =>
      (hx z (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)).1 v hv
    obtain ⟨g', κ, hκ, hg'⟩ := exists_constantPositiveCurvature_of_positiveRicci_proved g hg
    exact SphereGeometry.isSphericalSpaceForm_of_hasConstantCurvature (by norm_num) hκ hg'
  · refine h g ε C hε hεε (fun x => ?_) m hm
    rcases (hcn x).1 with hx | hx | hx
    exacts [Or.inl hx, Or.inr hx, absurd ⟨x, hx⟩ hpos]

end Riemannian.Surgery

end
