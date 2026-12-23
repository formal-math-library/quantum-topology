/-
Linearised equations of thin vortices and of the holomorphic curve that they follow.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneCutoff
import Canon.Lemmas.SeibergWitten.MovingPath.SolutionMean
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledModes
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveValues
import Canon.Lemmas.SeibergWitten.VortexSurface.StripLift
import Canon.Lemmas.SeibergWitten.VortexSurface.UnitModes

/-!
# The linearised equation of a curve and that of vortices

A function on a strip moves the points of a holomorphic curve over it, and thin vortices along the
curve move with it. The values of the linearised equation of the curve are variations of a second
type. We compare the linearised equation of the curve with that of the vortices. The values need
not be smooth.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_abs_integral_strip_sub_le`: **products with
  values of the linearised equations.**
-/

open Manifold MeasureTheory SeibergWitten.DiscSurface Set SeibergWitten.LargeField
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ K : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {f : ℂ → ℝ} {μ w : ℝ → Y → ℝ} {g : ℕ} {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ}
  {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- **The linearised equations** of the vortices and of the curve: the product of the formal adjoint
of the first ones with the variation for a function `a` on the strip is the product with the one of
the second type for the value of the linearised equation of the curve. -/
theorem IsCurveSetting.exists_abs_integral_strip_sub_le
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω)
    (hW : ∀ j t y, σ t y = 0 → π (t, y) ∈ W j → 5 ≤ w t y) :
    ∃ M : ℝ, 0 < M ∧ ∀ α > 0, M * α ≤ 1 → ∃ C₁ ρ₀ : ℝ, ∀ (ρ : ℝ) (A₀ φ : ℝ → Y → ℍ[ℝ])
      (V : ℝ → Y → SpinorPair) (a : ℂ → EuclideanSpace ℂ (Fin g)), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A₀ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω,
        ‖A₀ p.1 p.2 - (vortexForm he u v f ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ α ∧
          ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ α) → IsTestField univ V →
      (∀ j, IsPlaneTest (W j) fun z => a z j) →
        |(∫ p : ℝ × Y, ⟪pathHessian he u (-1) A₀ φ V p.1 p.2, unitMode he u v κ f σ d foot
              (fun t y => L (t, y) (a (π (t, y)))) ρ p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
            ∫ p : ℝ × Y, ⟪V p.1 p.2, unitComode he u κ f σ d foot
              (fun t y => L' (t, y) (planeOperator A A' C a (π (t, y)))) ρ p.1 p.2⟫
                ∂(volume.prod (frameVolume e))| ≤
          (M * α + C₁ / ρ) * (pathMean e V + pathMean e (pathHessian he u (-1) A₀ φ V)) *
            √(curveIntegral e σ foot fun t y => ‖L (t, y) (a (π (t, y)))‖ ^ 2 +
              ‖L' (t, y) (planeOperator A A' C a (π (t, y)))‖ ^ 2) := by
  obtain ⟨M, hM, h1⟩ := hS.exists_abs_integral_unitMode_sub_le hσ hf hκ hμ hm hμm hμσ hw hwΩ
  refine ⟨M, hM, fun α hα hMα => ?_⟩
  obtain ⟨C₁, ρ₀, h2⟩ := h1 α hα hMα
  refine ⟨C₁, ρ₀, fun ρ A₀ φ V a hρ hA hφ hAφ hV ha => ?_⟩
  obtain ⟨η, x, hη, hx, hηv, h3, -⟩ := h.exists_field a ha
  have h4 := h2 ρ A₀ φ η x V hρ hA hφ hAφ hV hη hηv (fun t y h0 hη0 => ?_) hx
    fun t y h0 => (h3 t y h0).2.2
  · have e1 : normalField he u v σ d foot (fun t y => L (t, y) (a (π (t, y)))) =
        normalField he u v σ d foot η := funext₂ fun t y => by
      rw [normalField, normalField,
        hS.isRetraction.spread_congr fun t y h0 => (h3 t y h0).1.symm]
    have e2 : unitMode he u v κ f σ d foot (fun t y => L (t, y) (a (π (t, y)))) ρ =
        unitMode he u v κ f σ d foot η ρ := funext₂ fun t y => by rw [unitMode, unitMode, e1]
    have e3 : unitComode he u κ f σ d foot
        (fun t y => L' (t, y) (planeOperator A A' C a (π (t, y)))) ρ =
          unitComode he u κ f σ d foot x ρ := funext₂ fun t y => by
      rw [unitComode, unitComode,
        hS.isRetraction.spread_congr fun t y h0 => (h3 t y h0).2.1.symm]
    rw [e2, e3, hS.curveIntegral_congr (g := fun t y => ‖η t y‖ ^ 2 + ‖x t y‖ ^ 2)
      fun t y h0 => by rw [(h3 t y h0).1, (h3 t y h0).2.1]]
    exact h4
  · obtain ⟨j, hj⟩ : ∃ j, a (π (t, y)) j ≠ 0 := by
      by_contra! h4
      have h5 : a (π (t, y)) = 0 := PiLp.ext h4
      exact hη0 (by rw [(h3 t y h0).1, h5, map_zero])
    exact hW j t y h0 ((ha j).tsupport_subset (subset_tsupport _ hj))

end SeibergWitten.VortexSurface
