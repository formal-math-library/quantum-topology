/-
The top generator of a diagram of the three-sphere with three crossings.
-/
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap
import Canon.Models.FurtherNotions.ContactIndependence.ExchangedWaves

/-!
# A top generator of two terms

In the diagram of the three-sphere by the two exchanged waves neither outer crossing is a cycle.
With `[c, i] ↦ s [b, i]` and `[a, i] ↦ t [b, i - 1]` the top generator is, up to sign, the
combination `[a, 0] - s t [c, -1]`, whose terms have the signs of the system of orientations.

## Main result

* `Supplements.ThreeCrossings.exists_isIntegralTopGenerator_iff`: the top generators.
-/

noncomputable section

namespace Supplements.ThreeCrossings

open Set HeegaardFloer FloerAnalysis FurtherTheory.TrefoilDiagram FarFloer.ContactIndependence
open FurtherNotions.KnotFloer (wavePath)

variable (A : AnalyticData exchanged)
  (o : CoherentOrientation (nearlySymmetricFor A.nearDiagonal A.metric)
    (torus (range ∘ upperCurve)) (torus (range ∘ lowerCurve)))

/-- **The top generators** for the complex structure and any system of orientations are the two
signs of one combination of the outer crossings. -/
theorem exists_isIntegralTopGenerator_iff : ∃ s t : ℤˣ,
    ThreeStepChains.IsThreeStep (signedNonPositiveDifferential (range ∘ upperCurve)
      (range ∘ lowerCurve) wPoint o wavePath) (corner 0) (corner 1) (corner 2) s t ∧
    ∀ θ, IsIntegralTopGenerator (range ∘ upperCurve) (range ∘ lowerCurve) wPoint A.marked o
        wavePath θ ↔
      θ = ThreeStepChains.topCycle (corner 0) (corner 2) s t ∨
        θ = -ThreeStepChains.topCycle (corner 0) (corner 2) s t := by
  obtain ⟨s, t, h⟩ := exists_isThreeStep A o
  refine ⟨s, t, h, fun θ => ?_⟩
  have hhom : ∀ M e v, IsHomogeneousTorsionChain (range ∘ upperCurve) (range ∘ lowerCurve) wPoint
      M e v ↔ ∀ p ∈ v.support, M p.1 + 2 * (p.2 : ℤ) = e := fun M e v =>
    forall₂_congr fun p _ => and_iff_right (isTorsionGenerator p.1)
  constructor
  · rintro ⟨-, -, M, e, hM, hθ, hrest⟩
    obtain ⟨ha, hc⟩ := (isTorsionDegree_iff M).1 hM
    simp only [hhom] at hθ hrest
    exact ((ThreeStepChains.isTopCycle_iff h ha hc θ).1 ⟨hθ, hrest⟩).2
  · intro hθ
    let M : exchanged.Generator → ℤ := fun x =>
      (![-1, 0, 1] : Fin 3 → ℤ) ((Equiv.ofBijective corner corner_bijective).symm x)
    have hM : ∀ i, M (corner i) = (![-1, 0, 1] : Fin 3 → ℤ) i := fun i =>
      congrArg (![-1, 0, 1] : Fin 3 → ℤ)
        ((Equiv.ofBijective corner corner_bijective).symm_apply_apply i)
    have ha : M (corner 0) = M (corner 1) - 1 := by simp [hM]
    have hc : M (corner 2) = M (corner 1) + 1 := by simp [hM]
    refine ⟨isRegular_wavePath A, fun y y' _ _ => areInOneSpinClass y y', M, M (corner 1) - 1,
      (isTorsionDegree_iff M).2 ⟨ha, hc⟩, ?_⟩
    simp only [hhom]
    exact (ThreeStepChains.isTopCycle_iff h ha hc θ).2 ⟨rfl, hθ⟩

end Supplements.ThreeCrossings

end
