/-
The functions and the volume of a metric multiplied by a positive constant.
-/
import Canon.Lemmas.Riemannian.Entropy.SquareEntropy
import Canon.Lemmas.Riemannian.ScaleMetric

/-!
# Scaling of a metric

For `c > 0` the metric `c g` has `R/c` and `|df|²/c` in place of `R` and `|df|²` and volume
`c^(n/2) μ`; so Perelman's entropy is invariant under `(g, τ) ↦ (c g, c τ)`.

* `Riemannian.Global.gradInner_scaleMetric`, `integral_scaleMetric`, `scaleMetric_inv`.
* `Riemannian.Global.le_entropySq_scaleMetric`: bounds of the entropy pass to `c g` at `c τ`.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {c : ℝ}

/-- The inverse of a multiple of a metric. -/
theorem ginv_smul (hc : 0 < c) (hg : IsMetricOn g U) (hy : y ∈ U) (i j : Fin n) :
    ginv (fun w => c • g w) i j y = c⁻¹ * ginv g i j y := by
  rw [ginv, hg.inv_gram_const_smul hy hc]
  rfl

/-- The inner product of differentials for a multiple of a metric. -/
theorem gradInner_smul (hc : 0 < c) (hg : IsMetricOn g U) (hy : y ∈ U) (f h : Space n → ℝ) :
    gradInner (fun w => c • g w) f h y = c⁻¹ * gradInner g f h y := by
  simp only [gradInner, ginv_smul hc hg hy, Finset.mul_sum, mul_assoc]

end Coord

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {c : ℝ}

/-- The inner product of differentials for `c g`. -/
theorem gradInner_scaleMetric (hc : 0 < c) (f h : M → ℝ) (x : M) :
    gradInner (scaleMetric g c) f h x = c⁻¹ * gradInner g f h x := by
  rw [gradInner, chartG_scaleMetric hc x]
  exact Coord.gradInner_smul hc (isMetricOn_chartMetric g (chart_mem_atlas _ x))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) _ _

variable [MeasurableSpace M] [BorelSpace M]

/-- Integrals for `c g`. -/
theorem integral_scaleMetric (hc : 0 < c) (f : M → ℝ) :
    ∫ x, f x ∂(Riemannian.volumeMeasure (scaleMetric g c)) =
      c ^ ((n : ℝ) / 2) * ∫ x, f x ∂(Riemannian.volumeMeasure g) := by
  rw [volumeMeasure_scaleMetric hc, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  congr 2
  ring

omit [MeasurableSpace M] [BorelSpace M] in
/-- Scaling by `c` and by `1 / c` gives back the metric. -/
theorem scaleMetric_inv (hc : 0 < c) : scaleMetric (scaleMetric g c) c⁻¹ = g := by
  obtain ⟨G, _, _, _, _⟩ := g
  simp only [scaleMetric, hc, inv_pos.2 hc, dite_true]
  congr 1
  funext x
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- **The entropy is invariant under scaling.** A bound of the entropy of the square roots for
`(g, τ)` is one for `(c g, c τ)`. -/
theorem le_entropySq_scaleMetric (hc : 0 < c) {τ μ : ℝ} (hτ : 0 < τ) {P : (M → ℝ) → Prop}
    (hμ : ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v → P v →
      μ * (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ entropySq g τ v)
    (hP : ∀ (a : ℝ) (v : M → ℝ), P v → P fun x => a * v x)
    {w : M → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) (hPw : P w) :
    μ * (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure (scaleMetric g c))) +
        Real.negMulLog (∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure (scaleMetric g c))) ≤
      entropySq (scaleMetric g c) (c * τ) w := by
  set a := √(c ^ ((n : ℝ) / 2)) with ha
  set k := c ^ ((n : ℝ) / 2) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hc _
  have ha2 : a ^ 2 = k := Real.sq_sqrt hk0.le
  have hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => a * w x :=
    ((contDiff_const (c := a)).mul contDiff_id).contMDiff.comp hw
  have hm : ∫ x, (a * w x) ^ 2 ∂(Riemannian.volumeMeasure g) =
      ∫ x, w x ^ 2 ∂(Riemannian.volumeMeasure (scaleMetric g c)) := by
    rw [integral_scaleMetric g hc, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      show (a * w x) ^ 2 = k * w x ^ 2
      rw [mul_pow, ha2])
  have h := hμ _ hv (hP a w hPw)
  rw [hm] at h
  refine h.trans_eq ?_
  unfold entropySq
  rw [integral_scaleMetric g hc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hgr := gradInner_const_mul_self g hw a x
  have hlogk : Real.log k = (n : ℝ) / 2 * Real.log c := Real.log_rpow hc _
  have hlog : Real.log (4 * Real.pi * (c * τ)) = Real.log c + Real.log (4 * Real.pi * τ) := by
    rw [show 4 * Real.pi * (c * τ) = c * (4 * Real.pi * τ) by ring,
      Real.log_mul hc.ne' (by positivity)]
  have hnm : Real.negMulLog k = -k * ((n : ℝ) / 2 * Real.log c) := by
    rw [Real.negMulLog, hlogk]
  simp only [entropySqDensity, scal_scaleMetric hc, gradInner_scaleMetric g hc, hgr, mul_pow,
    Real.negMulLog_mul, ha2, hlog, hnm]
  field_simp
  ring

end Global

end Riemannian
