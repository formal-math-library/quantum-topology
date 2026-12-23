/-
The rate of the boundary data of a change of framing as an integral over the manifold.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingVariation.Rows
import Canon.Lemmas.Manifold3.KKT.Anomaly.OnePointIntegral
import Canon.Lemmas.Manifold3.KKT.Anomaly.StraightPhase

/-!
# The rate as an integral

The rate of the data of a change of framing at a point and three vectors is a function of the
parameter times the coefficient of the graph times a sixth of the three-form `tr (a ∧ a ∧ a)` of
the rotation factor.  So over the manifold it is a multiple of the coefficient of the graph whose
integral in the parameter is `-2/3` of the integral of that three-form.

## Main results

* `Manifold3.KKT.exists_rate_framingData`: the rate.
-/

open Set Filter Manifold MeasureTheory Jacobi Jacobi.Diagram
open scoped Manifold ContDiff Topology
open Jacobi.Convergence (tripleDet)

noncomputable section

namespace Manifold3.KKT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {rows : M → Fin 3 → R3}
  (hdet : ∀ x, 0 < tripleDet (rows x 0) (rows x 1) (rows x 2))
  (hr : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → R3) ∞ rows)

include hdet hr

/-- The rate at a point and three vectors. -/
theorem diagonalValue_framingData_eq_cubeTraceForm {k : ℕ} {D : Diagram (Fin k) Empty}
    (hD : D.HasNoLoop) (t : ℝ) (x : M) (v : Fin 3 → R3) :
    diagonalValue (framingData rows) D t x v =
      turningRate t * graphCoefficient D / 6 * cubeTraceForm (turningFactor rows) x v := by
  have h := cubeTraceForm_rows (g := turningFactor rows) (h := fun y => rowFrame (rows y))
    (fun y w i => rowEnd_apply _ w i) (fun y => isFrame_rowFrame (hdet y))
    (mdifferentiableAt_rowFrame hdet hr x) v
  refine (diagonalValue_framingData hdet hr hD t x v).trans ?_
  refine Eq.trans ?_ (congrArg (turningRate t * graphCoefficient D / 6 * ·) h).symm
  simp only [mapAxis, mapVelocity, ContinuousLinearMap.comp_apply]
  ring!

/-- **The rate** of the data of a change: a function of the parameter times the coefficients of
the anomaly, with time integral `-2/3` of the integral of the three-form of the rotation
factor. -/
theorem exists_rate_framingData [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (c : ℝ → ∀ n, Diagram (Fin (2 * n)) Empty → ℝ) (rate : ℝ → ℝ),
      (∀ t n, ∀ D ∈ connectedGraphs (2 * n),
        IsIntegralOverConfigurations o (diagonalForm (framingData rows) D t) (c t n D)) ∧
      (∀ t n, ∀ D ∈ connectedGraphs (2 * n), c t n D = rate t * graphCoefficient D) ∧
      ∫ t in (0 : ℝ)..1, rate t =
        -(2 / 3) * Manifold.integral (𝓡 3) o (cubeTraceForm (turningFactor rows)) := by
  set K := Manifold.integral (𝓡 3) o (cubeTraceForm (turningFactor rows)) with hK
  have hcont : ContinuousInCharts (𝓡 3) (cubeTraceForm (turningFactor rows)) :=
    continuousInCharts_cubeTraceForm (contMDiff_turningFactor hdet hr) fun x =>
      bijective_of_det_pos (by rw [det_turningFactor (hdet x)]; exact one_pos)
  refine ⟨fun t n D => turningRate t * graphCoefficient D / 6 * K,
    fun t => turningRate t * K / 6, fun t n D hD => ?_, fun t n D _ => by ring, ?_⟩
  · have hform : diagonalForm (framingData rows) D t =
        fun (x : Fin 1 → M) (u : Fin 1 × Fin 3 → R3) => turningRate t * graphCoefficient D / 6 *
          cubeTraceForm (turningFactor rows) (x 0) fun i => u (0, i) :=
      funext fun x => funext fun u =>
        diagonalValue_framingData_eq_cubeTraceForm hdet hr (mem_connectedGraphs.1 hD).1 t (x 0) _
    rw [hform]
    intro ρ hρ
    obtain ⟨hi, hs⟩ := isIntegralOverConfigurations_onePoint o hcont ρ hρ
    have hw : ∀ c : Fin 1 → M, weightedIntegrand o (fun (x : Fin 1 → M) u =>
        turningRate t * graphCoefficient D / 6 *
          cubeTraceForm (turningFactor rows) (x 0) fun i => u (0, i)) (fun a b => ρ a b) c =
        fun y => turningRate t * graphCoefficient D / 6 * weightedIntegrand o
          (fun (x : Fin 1 → M) u => cubeTraceForm (turningFactor rows) (x 0) fun i => u (0, i))
          (fun a b => ρ a b) c y := fun c => funext fun y => by
      simp only [weightedIntegrand]
      ring
    refine ⟨fun c => by rw [hw c]; exact (hi c).const_mul _, ?_⟩
    simp only [hw, integral_const_mul]
    rw [← mul_finsum, hs]
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_mul_const, integral_turningRate]
    ring

end Manifold3.KKT

end
