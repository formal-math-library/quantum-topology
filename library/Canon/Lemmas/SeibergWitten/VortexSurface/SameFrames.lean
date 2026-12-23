/-
Derivatives and curves over an open set where two frames agree.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SameStructure
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable

/-!
# Curves in frames that agree over an open set

If two frames and the directions of two unit fields agree over an open set `U`, then the derivatives
and the linearised equation of a curve are the same over `U`. Integrals over a curve in `U` are the
same, too.

## Main results

* `SeibergWitten.LargeField.IsSameOn.curveOperator_eq`: the linearised equation.
* `SeibergWitten.LargeField.IsSameOn.curveIntegral_eq`: the integrals over a curve.
-/

open Filter Manifold MeasureTheory Set SeibergWitten.VortexSurface
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.LargeField.IsSameOn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {v v' : Y → Fin 3 → ℝ} {U : Set Y} {t : ℝ} {y : Y}
  (h : IsSameOn he he' u u' v v' U)
include h

/-- The derivatives in both frames agree. -/
theorem pathDeriv_eq (hy : y ∈ U) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ℝ → Y → W) : pathDeriv e f t y = pathDeriv e' f t y :=
  funext fun a => by simp only [pathDeriv, h.frameDeriv_eq hy _ fun _ _ => rfl]

/-- The normal vectors in both frames agree. -/
theorem normalVector_eq (hy : y ∈ U) (σ : ℝ → Y → ℍ[ℝ]) :
    normalVector e σ t y = normalVector e' σ t y :=
  funext fun a => by simp only [normalVector, h.pathDeriv_eq hy]

/-- The Dirac operators on the product agree. -/
theorem pathDirac_eq (hy : y ∈ U) (P φ : ℝ → Y → ℍ[ℝ]) :
    pathDirac he u P φ t y = pathDirac he' u' P φ t y := by
  simp only [pathDirac, h.dirac_eq hy, h.direction_eq y hy, h.frameDeriv_eq hy _ fun _ _ => rfl]

/-- **The linearised equation** of a curve is the same. -/
theorem curveOperator_eq (hy : y ∈ U) (P B σ η : ℝ → Y → ℍ[ℝ]) :
    curveOperator he u P B σ η t y = curveOperator he' u' P B σ η t y := by
  rw [curveOperator, curveOperator, h.pathDirac_eq hy, h.normalVector_eq hy]

/-- **Integrals over a curve** in `U` are the same. -/
theorem curveIntegral_eq [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {σ : ℝ → Y → ℍ[ℝ]}
    {d : ℝ} (hd : 0 < d) (hσ : ∀ t y, ‖σ t y‖ < d → y ∈ U) (foot : ℝ × Y → ℝ × Y) (f : ℝ → Y → ℝ) :
    curveIntegral e σ foot f = curveIntegral e' σ foot f := by
  have := isFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he'
  have h1 : ((volume : Measure ℝ).prod (frameVolume e)).restrict (univ ×ˢ U) =
      (volume.prod (frameVolume e')).restrict (univ ×ˢ U) := by
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, h.restrict_eq subset_rfl]
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr
  have h2 : {p : ℝ × Y | ‖σ p.1 p.2‖ < r} ⊆ univ ×ˢ U := fun p hp =>
    ⟨mem_univ _, hσ _ _ (lt_trans hp hr.2)⟩
  rw [← Measure.restrict_restrict_of_subset h2, h1, Measure.restrict_restrict_of_subset h2]

end SeibergWitten.LargeField.IsSameOn
