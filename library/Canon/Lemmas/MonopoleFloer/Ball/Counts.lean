/-
Generic sections over a ball in the cylinder and over the slice at time zero have the same counts.
-/
import Canon.Lemmas.MonopoleFloer.PathSections.Generic

/-!
# The counts of generic sections over a ball

The map `U` of monopole Floer homology counts the trajectories at which a section of the line bundle
of a basepoint vanishes.  The section may be one over the blown-up configurations on a ball around a
point of the cylinder, to which the trajectories are restricted, or one over those on the slice at
time zero.  Both kinds of sections have the same counts.

The ball has to be one to which the trajectories restrict: their spinors must not vanish on all of
it.  This holds for all pieces which contain a slice (`MonopoleFloer.IsTrajectory.mem_pathsOver`),
and for all balls if the perturbation of the spinor is bounded at each point by the spinor there
(`MonopoleFloer.IsTrajectory.mem_pathsOver_of_interior`).

## Main result

* `MonopoleFloer.IsGenericOver.exists_isGenericSection`: for each generic section over the ball
  there is one over the slice which vanishes on the same trajectories.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open SeibergWitten (direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q)
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {f : Option (Fin 3) → (x : X) → TangentSpace I x} {j : X → ℝ × Y}
  (hj : IsPiece e f j)
  (hX : ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ → γ ∈ pathsOver j)
  {x : X} {s : (X → Option (Fin 3) → ℝ) ×' ℝ ×' (X → ℍ[ℝ]) → ℂ}

include hu hu0 hq ha hj hX

/-- **Generic sections over the ball and over the slice have the same counts.**  For each generic
section `s` over the ball there is a generic section `σ` over the slice which vanishes on the same
trajectories in the moduli spaces of dimension two. -/
theorem IsGenericOver.exists_isGenericSection (hs : IsGenericOver he u q f j x s) :
    ∃ σ, IsGenericSection he u q (j x).2 σ ∧
      (∀ a b, cutTrajectories he u q σ a b = {P | ∃ γ, IsTrajectory he u q a b γ ∧
        HasDimension he u q γ 2 ∧ s ((pathField he u q γ).restrict f j) = 0 ∧
          P = gaugeOrbit he u γ}) ∧
      ∀ a b, cutReducibleTrajectories he u q σ a b = {P | ∃ γ, IsTrajectory he u q a b γ ∧
        (∀ t, (γ t).radius = 0) ∧ HasReducibleDimension he u q γ 2 ∧
          s ((pathField he u q γ).restrict f j) = 0 ∧ P = gaugeOrbit he u γ} := by
  obtain ⟨σ, hσ, h⟩ := exists_isGenericSection_of_isPathSection hu hu0 hq ha
    (hj.isPathSection hu hu0 hq hs.1) hX hs.2
  exact ⟨σ, hσ, fun a b => Set.ext fun P => exists_congr fun γ => and_congr_right fun h1 =>
    and_congr_right fun h2 => and_congr_left' (h γ univ ⟨⟨a, b, h1⟩, .inl rfl, 2, le_rfl, h2⟩),
    fun a b => Set.ext fun P => exists_congr fun γ => and_congr_right fun h1 => and_congr_right
      fun hr => and_congr_right fun h2 => and_congr_left'
        (h γ boundaryVariations ⟨⟨a, b, h1⟩, .inr ⟨rfl, hr⟩, 2, le_rfl, h2⟩)⟩

end MonopoleFloer
