/-
Tori with two short sides.
-/
import Canon.Lemmas.Links3.Riemannian.FlatTorusCurvature
import Canon.Lemmas.Links3.Riemannian.PeriodicMetric
import Canon.Lemmas.Links3.Riemannian.SectionalCurvatureIn
import Canon.Lemmas.Links3.Riemannian.SegmentLength
import Canon.Lemmas.Links3.Riemannian.WarpedRicci
import Canon.Lemmas.Manifold.FlatTorusVolumeMeasure
import Canon.Lemmas.Riemannian.ScaleMetric
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tori with two short sides

The metrics `(dr² + f(r)² dμ²) / (k + 1)² + dλ²` on the torus `ℝ³ / ℤ³`, for the function
`f(r) = exp (a cos (2 π r))`. As `k` tends to infinity the volume tends to zero, but the diameter
does not.

* `Published3.Riemannian.CollapsingTorus.metric`: the metric.
-/

open Bundle MeasureTheory Set
open scoped Manifold ContDiff ENNReal
open Manifold Manifold.FlatTorus
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

namespace Published3.Riemannian

open _root_.Riemannian (chartVolumeDensity chartVolumeMeasure scaleMetric volumeMeasure
  warpedMetric warpedMetric_apply)

section General

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- A metric whose volume element is at most `C` times another one has at most `C` times its volume
measure. -/
theorem volumeMeasure_le_smul [MeasurableSpace M] [BorelSpace M] {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y,
      chartVolumeDensity g e y ≤ C * chartVolumeDensity g' e y) :
    volumeMeasure g ≤ C • volumeMeasure g' := by
  refine iSup₂_le fun e he => Measure.le_iff.2 fun B hB => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_right (Measure.le_iff'.1 (le_iSup₂ (f := fun e _ =>
    chartVolumeMeasure g' e) e he) B) C)
  rw [_root_.Riemannian.chartVolumeMeasure_apply hB, _root_.Riemannian.chartVolumeMeasure_apply hB,
    ← lintegral_const_mul' _ _ hC]
  exact lintegral_mono fun y => h e he y

/-- A `C¹` function that does not increase distances gives a lower bound for the diameter. -/
theorem ofReal_abs_sub_le_diameter {β : M → ℝ} (hβ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 β)
    (hb : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
      @abs ℝ _ _ (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) β x v) ≤ √(g.inner x v v)) (x y : M) :
    ENNReal.ofReal |β x - β y| ≤ diameter g univ := by
  refine le_trans ?_ (le_iSup₂_of_le x (mem_univ x) (le_iSup₂_of_le y (mem_univ y) le_rfl))
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  refine le_iInf₂ fun γ hγ => le_iInf₂ fun _ hc => ?_
  rw [← hγ.1, ← hγ.2]
  refine _root_.Riemannian.ofReal_abs_sub_le_pathELength hβ (fun x v => ?_) hc
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  exact ENNReal.ofReal_le_ofReal (hb x v)

end General

namespace CollapsingTorus

open _root_.Riemannian (coord)

variable (a : ℝ) (k : ℕ)

/-- The warping function `exp (a cos (2 π r))`. -/
def profile (r : ℝ) : ℝ := Real.exp (a * Real.cos (2 * Real.pi * r))

/-- The warping function is positive. -/
theorem profile_pos (r : ℝ) : 0 < profile a r := Real.exp_pos _

/-- The warping function is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ (profile a) :=
  Real.contDiff_exp.comp
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

/-- The metric `dr² + f(r)² dμ² + (k + 1)² dλ²` on the torus. -/
def long : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun q : FlatTorus 3 => TangentSpace (𝓡 3) q) :=
  periodicMetric (G := warpedMetric (profile a) fun _ => k + 1)
    ((contDiff_const.add (_root_.Riemannian.contDiff_smul_const
      (((contDiff_profile a).comp (coord 0).contDiff).pow 2) _)).add contDiff_const)
    (fun y u v => by
      rw [warpedMetric_apply, warpedMetric_apply]
      ring)
    (fun y u hu => by
      rw [warpedMetric_apply]
      by_contra! h
      have hf := mul_nonneg (sq_nonneg (profile a (y 0))) (mul_self_nonneg (u 1))
      have hk := mul_nonneg (sq_nonneg (k + 1 : ℝ)) (mul_self_nonneg (u 2))
      have h0 := mul_self_nonneg (u 0)
      have h1 : profile a (y 0) ^ 2 * (u 1 * u 1) = 0 := by linarith
      have h2 : (k + 1 : ℝ) ^ 2 * (u 2 * u 2) = 0 := by linarith
      refine hu (PiLp.ext fun i => ?_)
      fin_cases i
      · exact mul_self_eq_zero.1 (show u 0 * u 0 = 0 by linarith)
      · exact mul_self_eq_zero.1 ((mul_eq_zero_iff_left (pow_pos (profile_pos a _) 2).ne').1 h1)
      · exact mul_self_eq_zero.1 ((mul_eq_zero_iff_left (by positivity)).1 h2))
    (fun x y h => by
      obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h 0
      have : profile a (y 0) = profile a (x 0) := by
        rw [profile, profile, ← sub_add_cancel (y 0) (x 0), hn, mul_add, add_comm (_ * _),
          mul_comm _ (n : ℝ), Real.cos_add_int_mul_two_pi]
      refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
      rw [warpedMetric_apply, warpedMetric_apply, this])

/-- The metric `(dr² + f(r)² dμ²) / (k + 1)² + dλ²` on the torus. -/
def metric : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun q : FlatTorus 3 => TangentSpace (𝓡 3) q) :=
  scaleMetric (long a k) ((k + 1 : ℝ) ^ 2)⁻¹

/-- The long metric in the charts of the torus. -/
theorem chartMetric_long {e : OpenPartialHomeomorph (FlatTorus 3) (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3)) :
    chartMetric (long a k).inner e = warpedMetric (profile a) fun _ => k + 1 :=
  chartMetric_periodicMetric _ _ _ _ he

/-- The volume element of the long metric. -/
theorem chartVolumeDensity_long {e : OpenPartialHomeomorph (FlatTorus 3) (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    chartVolumeDensity (long a k) e y = ENNReal.ofReal ((k + 1) * profile a (y 0)) := by
  rw [chartVolumeDensity, chartMetric_long a k he, Matrix.det_fin_three]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos (by positivity) (profile_pos a _))]
  simp [warpedMetric_apply]
  ring

/-- The volume element of the flat metric. -/
theorem chartVolumeDensity_flat {e : OpenPartialHomeomorph (FlatTorus 3) (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    chartVolumeDensity (FlatTorus.metric 3) e y = 1 := by
  obtain ⟨q, rfl⟩ : ∃ q : FlatTorus 3, chartAt (EuclideanSpace ℝ (Fin 3)) q = e := he
  exact chartVolumeDensity_metric q y

/-- The warping function lies between `exp (-|a|)` and `exp |a|`. -/
theorem profile_mem (r : ℝ) : profile a r ∈ Icc (Real.exp (-|a|)) (Real.exp |a|) := by
  have h : |a * Real.cos (2 * Real.pi * r)| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one _)
  exact ⟨Real.exp_le_exp.2 (abs_le.1 h).1, Real.exp_le_exp.2 (abs_le.1 h).2⟩

/-- The volume of the long torus is at most `(k + 1) exp |a|`. -/
theorem volumeMeasure_long_le :
    volumeMeasure (long a k) ≤ ENNReal.ofReal ((k + 1) * Real.exp |a|) • haar 3 := by
  rw [← volumeMeasure_metric]
  refine volumeMeasure_le_smul ENNReal.ofReal_ne_top fun e he y => ?_
  rw [chartVolumeDensity_long a k he, chartVolumeDensity_flat he, mul_one]
  exact ENNReal.ofReal_le_ofReal (by gcongr; exact (profile_mem a _).2)

/-- The Haar measure is at most `exp |a| / (k + 1)` times the measure of the long torus. -/
theorem haar_le : haar 3 ≤ ENNReal.ofReal (Real.exp |a| / (k + 1)) • volumeMeasure (long a k) := by
  rw [← volumeMeasure_metric]
  refine volumeMeasure_le_smul ENNReal.ofReal_ne_top fun e he y => ?_
  rw [chartVolumeDensity_long a k he, chartVolumeDensity_flat he,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := (profile_mem a (y 0)).1
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at h
  field_simp
  linarith

/-- The factor between the metrics is positive. -/
private theorem factor_pos : 0 < ((k + 1 : ℝ) ^ 2)⁻¹ := by positivity

/-- The root of the factor between the metrics. -/
private theorem sqrt_factor : √(((k + 1 : ℝ) ^ 2)⁻¹) = (k + 1 : ℝ)⁻¹ := by
  rw [← inv_pow, Real.sqrt_sq (by positivity)]

/-- The volume of the torus is at most `exp |a| / (k + 1)²`. -/
theorem volumeMeasure_metric_le [m : MeasurableSpace (FlatTorus 3)] [BorelSpace (FlatTorus 3)]
    (B : Set (FlatTorus 3)) :
    volumeMeasure (metric a k) B ≤ ENNReal.ofReal (Real.exp |a| / (k + 1) ^ 2) := by
  obtain rfl : m = FlatTorus.instMeasurableSpace := BorelSpace.measurable_eq.trans
    (@BorelSpace.measurable_eq _ _ FlatTorus.instMeasurableSpace _).symm
  rw [metric, _root_.Riemannian.volumeMeasure_scaleMetric (factor_pos k), sqrt_factor,
    Measure.smul_apply, smul_eq_mul]
  refine (mul_le_mul_right ((Measure.le_iff'.1 (volumeMeasure_long_le a k) B).trans
    (mul_le_of_le_one_right' prob_le_one)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The function `cos (2 π λ) / (2 π)` on the torus. -/
private def height (q : FlatTorus 3) : ℝ := Real.cos (2 * Real.pi * lift q 2) / (2 * Real.pi)

/-- The function `cos (2 π λ) / (2 π)` in coordinates. -/
private theorem height_proj (z : EuclideanSpace ℝ (Fin 3)) :
    height (proj z) = Real.cos (2 * Real.pi * z 2) / (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 (proj_lift (proj z)) 2
  rw [height, ← sub_add_cancel (z 2) (lift (proj z) 2), hn, mul_add, add_comm (_ * _),
    mul_comm _ (n : ℝ), Real.cos_add_int_mul_two_pi]

/-- The derivative of that function. -/
private theorem hasFDerivAt_height (z : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (height ∘ proj) (-Real.sin (2 * Real.pi * z 2) • coord 2) z := by
  have hc : height ∘ proj = fun z : EuclideanSpace ℝ (Fin 3) =>
      (2 * Real.pi)⁻¹ * Real.cos (2 * Real.pi * coord 2 z) := funext fun z => by
    rw [Function.comp_apply, height_proj, div_eq_inv_mul]
    rfl
  rw [hc]
  refine ((((coord 2).hasFDerivAt (x := z)).const_mul (2 * Real.pi)).cos.const_mul
    (2 * Real.pi)⁻¹).congr_fderiv ?_
  rw [smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul]
  rfl

/-- The metric `(dr² + f(r)² dμ²) / (k + 1)² + dλ²`. -/
theorem inner_metric (q : FlatTorus 3) (v : EuclideanSpace ℝ (Fin 3)) :
    (metric a k).inner q v v =
      (v 0 ^ 2 + profile a (lift q 0) ^ 2 * v 1 ^ 2) / (k + 1) ^ 2 + v 2 ^ 2 := by
  have h1 : (long a k).inner q v v = v 0 * v 0 + profile a (lift q 0) ^ 2 * (v 1 * v 1) +
      (k + 1 : ℝ) ^ 2 * (v 2 * v 2) := warpedMetric_apply _ _ _ _ _
  refine (_root_.Riemannian.scaleMetric_inner (factor_pos k) q v v).trans ?_
  rw [h1]
  field_simp

/-- The diameter of the torus is at least `1 / π`. -/
theorem le_diameter : ENNReal.ofReal (1 / Real.pi) ≤ diameter (metric a k) univ := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) 1 height := by
    rw [contMDiff_iff_contDiff_comp_proj, show height ∘ proj = fun z : EuclideanSpace ℝ (Fin 3) =>
      Real.cos (2 * Real.pi * z 2) / (2 * Real.pi) from funext height_proj]
    exact (Real.contDiff_cos.comp (contDiff_const.mul (coord 2).contDiff)).div_const _
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (ofReal_abs_sub_le_diameter hs
    (fun x v => ?_) (proj 0) (proj (EuclideanSpace.single 2 (1 / 2))))
  · rw [height_proj, height_proj]
    have h : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    have hpi := Real.pi_pos
    simp only [PiLp.zero_apply, mul_zero, Real.cos_zero, PiLp.single_apply, if_true, h]
    rw [← sub_div, abs_of_pos (by positivity)]
    field_simp
    norm_num
  · obtain ⟨z, rfl⟩ := proj_surjective x
    rw [mfderiv_proj_eq_fderiv, (hasFDerivAt_height z).fderiv]
    refine Real.abs_le_sqrt (le_trans ?_ (inner_metric a k (proj z) v).ge)
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    change (-Real.sin (2 * Real.pi * z 2) * coord 2 v) ^ 2 ≤ coord 2 v ^ 2
    rw [mul_pow, neg_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.sin_sq_le_one _)

/-- The volume measure of the torus is at least `exp (-|a|) / (k + 1)²` times the Haar measure. -/
theorem mul_haar_le_volumeMeasure_metric (B : Set (FlatTorus 3)) :
    ENNReal.ofReal (Real.exp (-|a|) / (k + 1) ^ 2) * haar 3 B ≤ volumeMeasure (metric a k) B := by
  rw [metric, _root_.Riemannian.volumeMeasure_scaleMetric (factor_pos k), sqrt_factor,
    Measure.smul_apply, smul_eq_mul]
  refine (mul_le_mul_right (Measure.le_iff'.1 (haar_le a k) B) _).trans_eq ?_
  rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.exp_neg]
  field_simp

/-- Balls of a radius `r ≤ 1 / (2 (k + 1))` have volume at least `exp (-2 |a|) r³`. -/
theorem le_volumeMeasure_ball {r : ℝ} (h0 : 0 < r) (hr : r * (k + 1) ≤ 1 / 2)
    (z : EuclideanSpace ℝ (Fin 3)) :
    ENNReal.ofReal (Real.exp (-2 * |a|) * r ^ 3) ≤
      volumeMeasure (metric a k) (_root_.Riemannian.ball (metric a k) (proj z) r) := by
  let d : Fin 3 → ℝ := ![k + 1, (k + 1) * Real.exp (-|a|), 1]
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Matrix.toLpLin 2 2 (Matrix.diagonal d)
  have hD (i : Fin 3) (w : EuclideanSpace ℝ (Fin 3)) : D w i = d i * w i := by
    simp [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hdet : LinearMap.det D = (k + 1) ^ 2 * Real.exp (-|a|) := by
    rw [show D = Matrix.toLin (PiLp.basisFun 2 ℝ (Fin 3)) (PiLp.basisFun 2 ℝ (Fin 3))
      (Matrix.diagonal d) by rw [← Matrix.toLpLin_eq_toLin], LinearMap.det_toLin,
      Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [d, Matrix.cons_val]
    ring
  let V := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r
  have hsub : proj '' ((fun w => z + D w) '' V) ⊆
      _root_.Riemannian.ball (metric a k) (proj z) r := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    let _ : RiemannianBundle (fun q : FlatTorus 3 => TangentSpace (𝓡 3) q) :=
      ⟨(metric a k).toRiemannianMetric⟩
    have hf : ContMDiff (𝓡 3) (𝓡 3) 1 fun w => proj (z + D w) :=
      (contMDiff_proj 1).comp
        (contDiff_const.add (LinearMap.toContinuousLinearMap D).contDiff).contMDiff
    have h1 := distanceIn_le_of_segment (g := metric a k) (U := univ) isOpen_univ hf.contMDiffOn
      (mapsTo_univ _ _) zero_le_one (fun w' _ v => ?_) (subset_univ (segment ℝ 0 w))
    · refine lt_of_le_of_lt (le_iInf₂ fun γ hγ => le_iInf₂ fun _ hc => ?_) (h1.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff h0).2 ?_))
      · refine Manifold.riemannianEDist_le_pathELength hc (hγ.1.trans ?_) hγ.2 zero_le_one
        rw [map_zero, add_zero]
      · simpa [V] using hw
    · have hd : mfderiv (𝓡 3) (𝓡 3) (fun w => proj (z + D w)) w' v = D v := by
        have h2 := mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) w'
          (((contMDiff_proj 1).mdifferentiable one_ne_zero) (z + D w'))
          ((contDiff_const.add
            D.toContinuousLinearMap.contDiff).contMDiff.mdifferentiable one_ne_zero w') v
        rw [mfderiv_proj, mfderiv_eq_fderiv, fderiv_const_add, ContinuousLinearMap.fderiv] at h2
        exact h2
      rw [hd, one_mul]
      refine (inner_metric a k _ (D v)).trans_le ?_
      set c := profile a (lift (proj (z + D w')) 0)
      have h0 : 0 < c := profile_pos a _
      have h2 : c * Real.exp (-|a|) ≤ 1 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
        exact (profile_mem a _).2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hD, hD, hD]
      simp only [d, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have h3 : (c * Real.exp (-|a|)) ^ 2 * v 1 ^ 2 ≤ v 1 ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) h2)
      refine le_trans (le_of_eq ?_) (add_le_add_left (add_le_add_right h3 (v 0 ^ 2)) (v 2 ^ 2))
      field_simp
  have hhaar : haar 3 (proj '' ((fun w => z + D w) '' V)) =
      ENNReal.ofReal ((k + 1) ^ 2 * Real.exp (-|a|)) * volume V := by
    have hdet0 : LinearMap.det D ≠ 0 := by
      rw [hdet]
      positivity
    have hVD : (fun w => z + D w) '' V = (fun w => z + w) '' (D '' V) := (image_image _ _ _).symm
    have hT : IsOpen ((fun w => z + D w) '' V) := by
      rw [hVD]
      exact (Homeomorph.addLeft z).isOpenMap _ (D.isOpenMap_of_finiteDimensional
        (D.equivOfDetNeZero hdet0).surjective _ Metric.isOpen_ball)
    have hinj : InjOn (proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3)
        ((fun w => z + D w) '' V) := by
      rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
      refine PiLp.ext fun i => ?_
      obtain ⟨m, hm⟩ := proj_eq_proj_iff.1 h i
      have hd : |d i| ≤ k + 1 := by
        have h2 : Real.exp (-|a|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg a))
        have h3 : (0 : ℝ) < k + 1 := by positivity
        fin_cases i
        · exact (abs_of_pos h3).le
        · exact (abs_of_pos (mul_pos h3 (Real.exp_pos _))).trans_le
            (mul_le_of_le_one_right h3.le h2)
        · exact abs_one.trans_le (by simp)
      have hw1 : |w' i - w i| < 2 * r := by
        have h2 := (PiLp.norm_apply_le (w' - w) i).trans_lt ((norm_sub_le w' w).trans_lt
          (add_lt_add (mem_ball_zero_iff.1 hw') (mem_ball_zero_iff.1 hw)))
        rwa [← two_mul] at h2
      have hm1 : |(m : ℝ)| < 1 := by
        rw [← hm, PiLp.add_apply, PiLp.add_apply, add_sub_add_left_eq_sub, hD, hD, ← mul_sub,
          abs_mul]
        calc |d i| * |w' i - w i| ≤ (k + 1) * |w' i - w i| := by gcongr
          _ < (k + 1) * (2 * r) := by gcongr
          _ ≤ 1 := by linarith
      have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm1)
      rw [hm0, Int.cast_zero, sub_eq_zero] at hm
      exact hm.symm
    have h1 := congrArg (fun μ : Measure (FlatTorus 3) => μ univ)
      (map_proj_restrict_of_injOn hT hinj)
    simp only [map_proj_restrict_unitBox, Measure.restrict_apply_univ] at h1
    rw [← h1, Measure.map_apply continuous_proj.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, hVD, image_add_left, measure_preimage_add,
      Measure.addHaar_image_linearMap, hdet, abs_of_pos (by positivity)]
  refine le_trans ?_ ((mul_haar_le_volumeMeasure_metric a k _).trans (measure_mono hsub))
  rw [hhaar, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow h0.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpi := Real.two_le_pi
  have h1 : Real.exp (-|a|) / (k + 1) ^ 2 * ((k + 1) ^ 2 * Real.exp (-|a|)) =
      Real.exp (-2 * |a|) := by
    rw [show -2 * |a| = -|a| + -|a| by ring, Real.exp_add]
    field_simp
  rw [h1]
  refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) ?_) (Real.exp_pos _).le
  linarith

/-- The derivative of the warping function. -/
theorem deriv_profile :
    deriv (profile a) = fun r => -(2 * Real.pi * a * Real.sin (2 * Real.pi * r)) * profile a r := by
  funext r
  have h := ((((hasDerivAt_id r).const_mul (2 * Real.pi)).cos).const_mul a).exp
  refine h.deriv.trans ?_
  rw [profile, id, mul_one]
  ring

/-- The second derivative of the warping function. -/
theorem deriv_deriv_profile (r : ℝ) :
    deriv (deriv (profile a)) r = (2 * Real.pi) ^ 2 *
      (a ^ 2 * Real.sin (2 * Real.pi * r) ^ 2 - a * Real.cos (2 * Real.pi * r)) * profile a r := by
  have h := ((((hasDerivAt_id r).const_mul (2 * Real.pi)).sin.const_mul (2 * Real.pi * a)).neg).mul
    ((contDiff_profile a).differentiable (by simp) r).hasDerivAt
  rw [deriv_profile]
  refine h.deriv.trans ?_
  simp only [id, deriv_profile, Pi.neg_apply]
  ring

/-- The sectional curvatures of the long metric. -/
theorem sectionalCurvature_long
    {e : OpenPartialHomeomorph (FlatTorus 3) (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (FlatTorus 3)) (y u v : EuclideanSpace ℝ (Fin 3)) :
    _root_.Riemannian.sectionalCurvature (chartMetric (long a k).inner e) y u v =
      -(deriv (deriv (profile a)) (y 0) * profile a (y 0) * (u 0 * v 1 - u 1 * v 0) ^ 2) /
        (profile a (y 0) ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2 +
          (k + 1) ^ 2 * (u 0 * v 2 - u 2 * v 0) ^ 2 +
          profile a (y 0) ^ 2 * (k + 1) ^ 2 * (u 1 * v 2 - u 2 * v 1) ^ 2) := by
  rw [chartMetric_long a k he, _root_.Riemannian.sectionalCurvature,
    _root_.Riemannian.warpedMetric_gram, Warped.curvature_apply
      ((contDiff_profile a).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt contDiffAt_const
      (profile_pos a _).ne' (by positivity)]
  simp only [deriv_const', mul_zero, zero_mul, add_zero]
  congr 1
  ring

/-- The torus with `a = 0` is flat. -/
theorem sectionalCurvatureIn_zero {K : Set ℝ} (hK : 0 ∈ K) (s : Set (FlatTorus 3)) :
    SectionalCurvatureIn (metric 0 k) s K := by
  rw [metric, sectionalCurvatureIn_scaleMetric (factor_pos k)]
  intro x _ u v _
  rw [sectionalCurvature_long 0 k (chart_mem_atlas _ x), deriv_profile]
  simpa using hK

/-- The sectional curvatures are at least `-4 π² (a² + |a|) (k + 1)²`. -/
theorem sectionalCurvatureIn_Ici (s : Set (FlatTorus 3)) : SectionalCurvatureIn (metric a k) s
    (Ici (-((2 * Real.pi) ^ 2 * (a ^ 2 + |a|) * (k + 1) ^ 2))) := by
  rw [metric, sectionalCurvatureIn_scaleMetric (factor_pos k)]
  intro x _ u v _
  rw [sectionalCurvature_long a k (chart_mem_atlas _ x), deriv_deriv_profile, inv_inv,
    mem_ofPred_eq, mem_Ici]
  set r := 2 * Real.pi * chartAt (EuclideanSpace ℝ (Fin 3)) x x 0
  set f := profile a (chartAt (EuclideanSpace ℝ (Fin 3)) x x 0)
  set A := f ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2
  have hA : 0 ≤ A := by positivity
  set D := A + (k + 1) ^ 2 * (u 0 * v 2 - u 2 * v 0) ^ 2 +
    f ^ 2 * (k + 1) ^ 2 * (u 1 * v 2 - u 2 * v 1) ^ 2
  have hAD : A ≤ D := by
    rw [show D = A + _ from add_assoc _ _ _]
    exact le_add_of_nonneg_right (by positivity)
  have h1 : a ^ 2 * Real.sin r ^ 2 - a * Real.cos r ≤ a ^ 2 + |a| := by
    have h2 : a ^ 2 * Real.sin r ^ 2 ≤ a ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg a) (Real.sin_sq_le_one r)
    have h3 : -(a * Real.cos r) ≤ |a| := (neg_le_abs _).trans
      ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one r)))
    linarith
  have h2 : (a ^ 2 * Real.sin r ^ 2 - a * Real.cos r) * (A / D) ≤ a ^ 2 + |a| :=
    (mul_le_mul_of_nonneg_right h1 (div_nonneg hA (hA.trans hAD))).trans
      (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hAD (hA.trans hAD)))
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 * Real.pi) ^ 2 * (k + 1) ^ 2)
  calc _ = -((2 * Real.pi) ^ 2 * (k + 1) ^ 2 * (a ^ 2 + |a|)) := by ring
    _ ≤ -((2 * Real.pi) ^ 2 * (k + 1) ^ 2 *
        ((a ^ 2 * Real.sin r ^ 2 - a * Real.cos r) * (A / D))) := neg_le_neg h3
    _ = _ := by
      simp only [A]
      ring

/-- At the points with `r = 1/2` the plane of the directions `r` and `μ` has the sectional curvature
`-4 π² a (k + 1)²`. -/
theorem mem_of_sectionalCurvatureIn {K : Set ℝ}
    (h : SectionalCurvatureIn (metric a k) {proj !₂[1 / 2, 0, 0]} K) :
    -((2 * Real.pi) ^ 2 * a * (k + 1) ^ 2) ∈ K := by
  rw [metric, sectionalCurvatureIn_scaleMetric (factor_pos k)] at h
  have h1 := h _ rfl !₂[1, 0, 0] !₂[0, 1, 0] (LinearIndependent.pair_iff.2 fun a b hab =>
    ⟨by simpa using congrFun (congrArg WithLp.ofLp hab) 0,
      by simpa using congrFun (congrArg WithLp.ofLp hab) 1⟩)
  rw [sectionalCurvature_long a k (chart_mem_atlas _ _)] at h1
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1
    (proj_extChartAt (proj !₂[1 / 2, 0, 0]) (mem_extChartAt_source _)).symm 0
  have hc : Real.cos (2 * Real.pi * chartAt (EuclideanSpace ℝ (Fin 3))
      (proj !₂[1 / 2, 0, 0]) (proj !₂[1 / 2, 0, 0]) 0) = -1 := by
    have h2 : chartAt (EuclideanSpace ℝ (Fin 3)) (proj !₂[1 / 2, 0, 0]) (proj !₂[1 / 2, 0, 0]) 0 =
        1 / 2 + n := by
      simpa [sub_eq_iff_eq_add'] using hn
    rw [h2, show 2 * Real.pi * (1 / 2 + n) = Real.pi + n * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi]
  rw [deriv_deriv_profile, Real.sin_eq_zero_iff_cos_eq.2 (Or.inr hc), hc, mem_ofPred_eq,
    inv_inv] at h1
  set c := profile a _
  have hf : c ≠ 0 := (profile_pos a _).ne'
  convert h1 using 1
  simp
  field_simp

end CollapsingTorus

end Published3.Riemannian
