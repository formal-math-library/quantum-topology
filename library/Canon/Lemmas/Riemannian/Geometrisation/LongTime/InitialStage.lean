/-
The stage with which the solutions of the long-time argument start.
-/
import Canon.Lemmas.Riemannian.Geometrisation.NormalisedHistory
import Canon.Lemmas.Riemannian.HamiltonIvey.Normalisation

/-!
# The first stage of the long-time argument

A metric `g₀` with `R ≥ -6` on a closed orientable three-manifold, multiplied by a large number
`λ = 4 d`, has `|Rm| ≤ 1` and `R ≥ -3/(2 d)`, and its normalised volume is that of `g₀`.

* `Geometrisation.exists_initial_stage`: a flow starting there begins a history as the long-time
  argument wants it.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian Riemannian.Surgery

set_option maxSynthPendingDepth 3

noncomputable section

namespace Geometrisation

/-- **The first stage.**  For every lower bound `d₀` there are `d ≥ d₀` and a metric with
`|Rm| ≤ 1` on a copy of `M`, such that every stage starting at time `0` from this metric has
`R ≥ -3/(2 d)` there and normalised volume at most that of `g₀`. -/
theorem exists_initial_stage {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [MeasurableSpace M] [BorelSpace M] (hor : Manifold.IsOrientableB (𝓡 3) M)
    (g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (h6 : ∀ x, -6 ≤ Riemannian.Global.scal g₀ x) (d₀ : ℝ) :
    ∃ d > 0, d₀ ≤ d ∧ ∃ (A : ClosedThree.{0}) (g : A.Metric) (e : M → A.carrier),
      ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧ Function.Injective e ∧
      (∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) e x)) ∧
      (∀ x, curvatureNorm g x ≤ 1) ∧
      ∀ (f : ℝ) (G : ℝ → A.Metric) (hG : IsRicciFlowOn G (Icc 0 f)), G 0 = g →
        Stage.HasScalBound ⟨A, 0, f, G, hG⟩ d 0 ∧
        Stage.volume ⟨A, 0, f, G, hG⟩ 0 * (4 * d) ^ (-(3 : ℝ) / 2) ≤
          (Riemannian.volumeMeasure g₀).real univ := by
  obtain ⟨C, -, hC⟩ := HamiltonIvey.exists_curvatureNorm_scaleMetric_le_one g₀
  obtain ⟨d, hd, hdd, hdC⟩ : ∃ d : ℝ, 0 < d ∧ d₀ ≤ d ∧ C ≤ 4 * d :=
    ⟨max (max d₀ (C / 4)) 1, lt_max_of_lt_right one_pos,
      (le_max_left _ _).trans (le_max_left _ _), by
        linarith [(le_max_right d₀ (C / 4)).trans (le_max_left _ (1 : ℝ))]⟩
  have hc : 0 < 4 * d := by linarith
  have key : (Riemannian.volumeMeasure (scaleMetric g₀ (4 * d))).real univ *
      (4 * d) ^ (-(3 : ℝ) / 2) = (Riemannian.volumeMeasure g₀).real univ := by
    rw [Measure.real, volumeMeasure_scaleMetric hc, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real,
      mul_right_comm]
    have e : √(4 * d) ^ 3 * (4 * d) ^ (-(3 : ℝ) / 2) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le, ← Real.rpow_add hc]
      norm_num
    rw [e, one_mul]
  refine ⟨d, hd, hdd, @ClosedThree.mk M _ _ _ _ _ hor, ?_⟩
  refine ⟨scaleMetric g₀ (4 * d), ?_⟩
  refine ⟨fun x : M => x, contMDiff_id, Function.injective_id, fun x => ?_, hC _ hdC,
    fun f G hG h0 => ⟨fun x => ?_, ?_⟩⟩
  · show Function.Injective (mfderiv (𝓡 3) (𝓡 3) (id : M → M) x)
    rw [mfderiv_id]
    exact Function.injective_id
  · show -3 / (2 * (0 + d)) ≤ Riemannian.Global.scal (G 0) x
    rw [h0, Riemannian.Global.scal_scaleMetric (g := g₀) hc, zero_add]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (h6 x) (inv_nonneg.2 hc.le))
    field_simp
    norm_num
  · obtain rfl := ‹BorelSpace M›.measurable_eq
    simp only [Stage.volume, h0]
    exact key.le

end Geometrisation

end
