/-
A metric close to the flat one with large curvature.
-/
import Canon.Lemmas.Published5.RadialMetric
import Canon.Lemmas.Published5.VectorSpaceMetric
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.GeodesicDistance
import Canon.Lemmas.Riemannian.Global.BallVolume

/-!
# Small wrinkles

* `Published5.ball_subset_ball_flatMetric`, `Published5.volume_le_volumeMeasure`: the balls of the
  flat metric, and the volume of metrics that are a multiple of it.
* `Published5.exists_metric_wrinkle`: three-space has a metric whose unit balls have at least half
  the Euclidean volume and whose scalar curvature is more than `6` at a point.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Bundle Filter MeasureTheory Riemannian Set

namespace Published5

/-- The balls of the norm lie in those of the flat metric. -/
theorem ball_subset_ball_flatMetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E)
    (r : ℝ) : Metric.ball x r ⊆ Riemannian.ball (flatMetric E) x r := fun z hz => by
  change Manifold.riemannianEDist 𝓘(ℝ, E) x z < _
  rw [show Manifold.riemannianEDist 𝓘(ℝ, E) x z = edist x z from riemannianEDist_flatMetric x z,
    edist_dist, dist_comm]
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hz)).2 hz

/-- A metric that is a multiple of the flat one by a factor of at least one has at least the
Euclidean volume. -/
theorem volume_le_volumeMeasure {n : ℕ}
    {G : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hG : ∀ y, G.inner y = f y • innerSL ℝ) (hf : ∀ y, 1 ≤ f y)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    volume S ≤ Riemannian.volumeMeasure G S := by
  rw [volumeMeasure_apply_of_subset_source (chartedSpaceSelf_atlas.2 rfl) hS (subset_univ _),
    ← setLIntegral_one, show OpenPartialHomeomorph.refl _ '' S = S from image_id S]
  refine lintegral_mono fun y => ?_
  have h : (Matrix.of fun i j => AdmitsCompleteMetricWithCurvatureIn.chartMetric G.inner
      (OpenPartialHomeomorph.refl _) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      f y • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    rw [Matrix.of_apply, chartMetric_of_symm_eq_id G.inner rfl, hG]
    change f y * ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫_ℝ = _
    simp [EuclideanSpace.inner_single_left, Matrix.one_apply]
  rw [chartVolumeDensity, h, Matrix.det_smul, Matrix.det_one, mul_one, ENNReal.one_le_ofReal,
    Real.one_le_sqrt]
  exact one_le_pow₀ (hf y)

/-- The conformal factor, as a function of the square of the norm. -/
noncomputable def wrinkle (q : ℝ) : ℝ := 1 + Real.exp (-20 * q) / 20

theorem one_le_wrinkle (q : ℝ) : 1 ≤ wrinkle q := by
  have := Real.exp_pos (-20 * q)
  rw [wrinkle]
  linarith

theorem hasDerivAt_wrinkle (q : ℝ) :
    HasDerivAt wrinkle (-Real.exp (-20 * q) / wrinkle q * wrinkle q) q := by
  have h : HasDerivAt wrinkle (Real.exp (-20 * q) * (-20 * 1) / 20) q :=
    ((((hasDerivAt_id q).const_mul (-20)).exp).div_const 20).const_add 1
  refine h.congr_deriv ?_
  rw [div_mul_cancel₀ _ (one_pos.trans_le (one_le_wrinkle q)).ne']
  ring

/-- There is a metric on three-space whose unit balls have at least half the Euclidean volume and
whose scalar curvature is large at the origin. -/
theorem exists_metric_wrinkle :
    ∃ G : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x),
      6 < Global.scal G 0 ∧ ∀ x, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) / 2 ≤
        Riemannian.volumeMeasure G (Riemannian.ball G x 1) := by
  have hsm : ContDiff ℝ ∞ wrinkle := by unfold wrinkle; fun_prop
  have hm : IsMetricOn (radialMetric wrinkle : EuclideanSpace ℝ (Fin 3) → _) univ :=
    isMetricOn_radialMetric isOpen_univ (fun y _ => hsm.contDiffAt) fun y _ =>
      one_pos.trans_le (one_le_wrinkle _)
  obtain ⟨G, hG⟩ := exists_metric_inner_eq (contDiffOn_univ.1 hm.contDiffOn) hm.symm
    fun y => hm.pos y (mem_univ y)
  refine ⟨G, ?_, fun x => ?_⟩
  · rw [scal_eq_coord_scal, funext hG, scal_radialMetric
      (φ := fun q => -Real.exp (-20 * q) / wrinkle q)
      (Eventually.of_forall fun q => ⟨one_pos.trans_le (one_le_wrinkle q), hasDerivAt_wrinkle q⟩)
      (DifferentiableAt.hasDerivAt ?_)]
    · simp [wrinkle]
      norm_num
    · exact ((by fun_prop : DifferentiableAt ℝ (fun q => -Real.exp (-20 * q)) _)).div
        (hsm.differentiable (by simp) _) (one_pos.trans_le (one_le_wrinkle _)).ne'
  · have hw (q : ℝ) (hq : 0 ≤ q) : wrinkle q ≤ (21 / 20) ^ 2 := by
      have : Real.exp (-20 * q) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [wrinkle]
      linarith
    have h1 : Metric.ball x (20 / 21) ⊆ Riemannian.ball G x 1 := by
      have := ball_subset_ball_of_inner_le (flatMetric (EuclideanSpace ℝ (Fin 3))) G
        (c := 21 / 20) (by norm_num) (fun y v => ?_) x (20 / 21)
      · norm_num at this
        exact (ball_subset_ball_flatMetric x _).trans this
      · rw [hG]
        exact mul_le_mul_of_nonneg_right (hw _ (sq_nonneg _)) (inner_self_nonneg (𝕜 := ℝ) (x := v))
    refine le_trans ?_ ((volume_le_volumeMeasure hG (fun y => one_le_wrinkle _)
      measurableSet_ball).trans (measure_mono h1))
    rw [Measure.addHaar_ball_of_pos volume x (by norm_num), finrank_euclideanSpace_fin,
      ENNReal.div_eq_inv_mul]
    gcongr
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Published5
