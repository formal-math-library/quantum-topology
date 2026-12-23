/-
Limits of kappa solutions with vanishing curvature at the base point are Euclidean.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedVolume
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.FlatNoncollapsed
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.OfFlow
import Canon.Lemmas.Riemannian.Surgery.StrongMaximum.Scalar
import Canon.Lemmas.Riemannian.Surgery.Width.PlaneAlgebra

/-!
# Flat limits

An ancient flow of nonnegative scalar curvature with `R = 0` at one point of its last slice has
`R = 0` on all of it, so in dimension three with nonnegative sectional curvature the last slice is
flat.  If it is also complete and noncollapsed on all scales it is Euclidean space, and balls
about the base points of metrics converging to it eventually have more than half the Euclidean
volume.

* `Riemannian.KappaSolutions.HasNonnegSectionalCurvature.hasConstantCurvature_zero`
* `Riemannian.IsRicciFlowOn.scal_eq_zero_of_ancient`
* `Riemannian.KappaSolutions.volumeMeasure_ball_of_scal_eq_zero`
* `Riemannian.KappaSolutions.eventually_half_volume_lt`
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

/-- A zero of `R` in the last slice of an ancient flow with `R ≥ 0` makes the slice scalar flat. -/
theorem IsRicciFlowOn.scal_eq_zero_of_ancient {n : ℕ} {M : Type*} [TopologicalSpace M]
    [PreconnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} (hg : IsRicciFlowOn g (Iic 0))
    (h0 : ∀ t ≤ 0, ∀ x, 0 ≤ Global.scal (g t) x) {p : M} (hp : Global.scal (g 0) p = 0) (x : M) :
    Global.scal (g 0) x = 0 :=
  tendsto_nhds_unique
    ((hg.hasDerivWithinAt_scal (mem_Iic.2 le_rfl) x).continuousWithinAt.tendsto.mono_left
      (nhdsWithin_mono 0 Iio_subset_Iic_self))
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hs =>
      (hg.scal_eq_zero_of_scal_eq_zero (fun t ht => h0 t ht) (mem_Iic.2 le_rfl) hp
        (mem_Iic.2 (mem_Iio.1 hs).le) hs x).symm))

namespace KappaSolutions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- In dimension three nonnegative curvature and vanishing scalar curvature give flatness. -/
theorem HasNonnegSectionalCurvature.hasConstantCurvature_zero
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} (h : HasNonnegSectionalCurvature g)
    (h0 : ∀ x, Global.scal g x = 0) : HasConstantCurvature g 0 := by
  intro e he y hy u v _
  have hm := isMetricOn_chartMetric g he
  have hR : Coord.scal (AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e) y = 0 := by
    have h1 := Global.scal_eq (g := g) he (e.map_target hy)
    rw [h0, e.right_inv hy] at h1
    exact h1.symm
  have hΛ : ∀ w, |ricci (AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e) y w w| ≤
      0 * AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e y w w := fun w => by
    obtain ⟨-, -, h3⟩ := ThreeDim.ricci_bounds_of_sectionalCurvature_nonneg hm hy
      fun u' v' => hm.apply_curvature_nonneg hy (h.sectionalCurvature_nonneg he hy) u' v'
    rw [hR, Coord.curvatureNormSq_eq_derivSq_zero hm hy, zero_pow two_ne_zero] at h3
    have h4 := Coord.abs_tensorMap_ric_le hm hy (C := 0)
      ((Coord.compSq_covIter_ricComp_le hm hy 0).trans
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h3)) w
    rw [Real.sqrt_zero, Coord.tensorMap_apply] at h4
    rw [Coord.ricci_eq_sum_ric hm hy]
    exact h4
  have hK := ThreeDim.abs_curvature_le hm hy hΛ u v
  rw [mul_zero, zero_mul, abs_nonpos_iff] at hK
  rw [sectionalCurvature, hm.apply_curvature_swap hy u v u v, hK]
  simp

variable [T2Space M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- **Euclidean balls.** The last slice of a nonnegatively curved ancient flow, complete and
noncollapsed, with `R = 0` at a point has balls of Euclidean volume. -/
theorem volumeMeasure_ball_of_scal_eq_zero (hg : IsRicciFlowOn g (Iic 0))
    (hc : IsComplete (g 0)) (hnn : ∀ t ≤ 0, HasNonnegSectionalCurvature (g t)) (hκ : 0 < κ)
    (hcol : ∀ (x : M) (r : ℝ), 0 < r →
      (∀ y ∈ ball (g 0) x r, curvatureNorm (g 0) y ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 3) ≤ Riemannian.volumeMeasure (g 0) (ball (g 0) x r))
    {p : M} (hp : Global.scal (g 0) p = 0) (x : M) (r : ℝ) :
    Riemannian.volumeMeasure (g 0) (ball (g 0) x r) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r) := by
  have h0 := hg.scal_eq_zero_of_ancient (fun t ht => (hnn t ht).scal_nonneg) hp
  refine Flat.volumeMeasure_ball_of_noncollapsed hc ((hnn 0 le_rfl).hasConstantCurvature_zero h0)
    hκ (x₀ := p) (fun s hs => hcol p s hs fun y _ => ?_) x r
  refine ((hnn 0 le_rfl).curvatureNorm_le y).trans ?_
  rw [h0, mul_zero]
  positivity

end KappaSolutions

namespace KappaSolutions

variable {ι : Type*} {l : Filter ι} {H : Type*} [MetricSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H] [IsManifold (𝓡 3) ∞ H] [ProperSpace H]
  [MeasurableSpace H] [BorelSpace H]
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M i)] [∀ i, IsManifold (𝓡 3) ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M i => TangentSpace (𝓡 3) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : H => TangentSpace (𝓡 3) x)}
  {p : H} {F : ∀ i, H → M i}

omit [∀ i, T2Space (M i)] in
/-- **Near a Euclidean limit balls have more than half the Euclidean volume.** -/
theorem eventually_half_volume_lt (hF : IsPointedLimit l g x h p F)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
      ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b))
    (hvol : ∀ r, Riemannian.volumeMeasure h (ball h p r) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ i in l, ENNReal.ofReal (R ^ 3 / 2) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) <
      Riemannian.volumeMeasure (g i) (ball (g i) (x i) R) := by
  filter_upwards [hF.eventually_mul_volumeMeasure_le hd (c := 19 / 20) (C := 20 / 19)
    (r := 19 / 20 * R) (r' := 19 / 20 * (19 / 20 * R)) (by norm_num) (by norm_num) (by norm_num)
    (by linarith)] with i hi
  rw [show (20 : ℝ) / 19 * (19 / 20 * R) = R by ring] at hi
  have hsub : Riemannian.ball h p (19 / 20 * (19 / 20 * R)) ⊆
      Metric.closedBall p (19 / 20 * (19 / 20 * R)) := fun y hy => by
    rw [Riemannian.ball, mem_ofPred_eq, hd, ENNReal.ofReal_lt_ofReal_iff'] at hy
    exact Metric.mem_closedBall'.2 hy.1.le
  refine lt_of_lt_of_le ?_
    ((mul_le_mul' le_rfl (measure_mono (μ := Riemannian.volumeMeasure h) hsub)).trans hi)
  rw [hvol, Measure.addHaar_ball_of_pos volume 0
    (show 0 < 19 / 20 * (19 / 20 * R) by positivity), finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_pow (by norm_num), ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.mul_lt_mul_left (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
  ring_nf
  nlinarith [pow_pos hR 3]

end KappaSolutions

end Riemannian
