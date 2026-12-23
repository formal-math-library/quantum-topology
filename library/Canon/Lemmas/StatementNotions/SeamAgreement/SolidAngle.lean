/-
The solid angle in a direction, as the leading coefficient of an angular form.
-/
import Canon.Lemmas.Manifold.LocalCohomology.ProductConditions
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.RadiusValue
import Canon.Lemmas.StatementNotions.SeamAgreement.FullRay
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The leading coefficient of an angular form

The angular form made with a bump, evaluated at two points that approach `σ`, grows like a power of
their distance.  Its coefficient is the solid angle in the direction `d` from one point to the
other, for the metric at `σ`: the integral over the normal vectors in the angular form of an
embedded manifold leaves the solid angle form of the tangent plane.

## Main definitions

* `StatementNotions.solidAngle B d`: the solid angle in the direction `d`.

## Main results

* `StatementNotions.integral_normal_pow`: the integral over the normal vectors.
* `StatementNotions.polar_zero_eq`: the solid angle is the leading coefficient.
* `StatementNotions.solidAngle_comp`: its change with the metric.
-/

open Set Filter MeasureTheory Module Real
open scoped Manifold ContDiff Topology
open AngularForm BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

/-- The Gaussian of total integral one. -/
def gaussian (M : ℕ) (x : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (π ^ (M / 2 : ℝ))⁻¹ * rexp (-1 * ‖x‖ ^ 2)

theorem integral_gaussian (M : ℕ) : ∫ x, gaussian M x = 1 := by
  simp only [gaussian, integral_const_mul]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm one_pos, div_one, finrank_euclideanSpace_fin,
    inv_mul_cancel₀ (by positivity)]

/-- **The solid angle form integrated over normal vectors** is that of the smaller space. -/
theorem integral_normal_pow {N k : ℕ} (hk : 0 < k) {K : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hK : finrank ℝ K + k = N) {u : EuclideanSpace ℝ (Fin N)} (hu : u ≠ 0) (huK : u ∈ Kᗮ) :
    ∫ c : K, (N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ *
        (‖u + c‖ ^ N)⁻¹ =
      (k * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1))⁻¹ * (‖u‖ ^ k)⁻¹ := by
  have hsq : ∀ c : K, ‖u + c‖ ^ 2 = ‖u‖ ^ 2 + ‖c‖ ^ 2 := fun c => by
    rw [norm_add_sq_real, Submodule.inner_left_of_mem_orthogonal c.2 huK, mul_zero, add_zero]
    rfl
  have hu0 := norm_pos_iff.2 hu
  have hne : ∀ c : K, u + (c : EuclideanSpace ℝ (Fin N)) ≠ 0 := fun c h => by
    have h1 := hsq c
    rw [h, norm_zero] at h1
    nlinarith [sq_nonneg ‖c‖]
  have hray : ∀ c : K, ∫ ρ in Ioi (0 : ℝ), ρ ^ (N - 1) * gaussian N (ρ • (u + c)) =
      (N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ * (‖u + c‖ ^ N)⁻¹ :=
    fun c => integral_ray_of_radial (fun x y h => by simp only [gaussian, h]) (integral_gaussian N)
      (hne c)
  -- a vector of the smaller space with the same length
  obtain ⟨u', hu'⟩ : ∃ u' : EuclideanSpace ℝ (Fin k), ‖u'‖ = ‖u‖ :=
    ⟨EuclideanSpace.single ⟨0, hk⟩ ‖u‖, by simp⟩
  have hray' : ∫ ρ in Ioi (0 : ℝ), ρ ^ (k - 1) * gaussian k (ρ • u') =
      (k * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1))⁻¹ * (‖u‖ ^ k)⁻¹ := by
    rw [← hu']
    exact integral_ray_of_radial (fun x y h => by simp only [gaussian, h]) (integral_gaussian k)
      (norm_pos_iff.1 (hu' ▸ hu0))
  have hexp : ∀ ρ : ℝ, ∀ c : K, ρ ^ (N - 1) * gaussian N (ρ • (u + c)) =
      ρ ^ (N - 1) * ((π ^ (N / 2 : ℝ))⁻¹ * rexp (-1 * (ρ ^ 2 * ‖u‖ ^ 2))) *
        rexp (-(ρ ^ 2) * ‖c‖ ^ 2) := fun ρ c => by
    rw [gaussian, norm_smul, mul_pow, hsq, Real.norm_eq_abs, sq_abs, mul_assoc, mul_assoc,
      ← Real.exp_add]
    ring_nf
  have hslice : ∀ ρ ∈ Ioi (0 : ℝ), ∫ c : K, ρ ^ (N - 1) * gaussian N (ρ • (u + c)) =
      ρ ^ (k - 1) * gaussian k (ρ • u') := fun ρ hρ => by
    have hρ : 0 < ρ := hρ
    simp only [hexp, integral_const_mul]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), gaussian, norm_smul, hu',
      mul_pow, Real.norm_eq_abs, sq_abs]
    have h1 : (π / ρ ^ 2) ^ (finrank ℝ K / 2 : ℝ) =
        π ^ (finrank ℝ K / 2 : ℝ) * (ρ ^ finrank ℝ K)⁻¹ := by
      rw [Real.div_rpow pi_pos.le (by positivity), ← Real.rpow_natCast_mul hρ.le,
        show ((2 : ℕ) : ℝ) * (finrank ℝ K / 2 : ℝ) = finrank ℝ K by push_cast; ring,
        Real.rpow_natCast, div_eq_mul_inv]
    have h2 : π ^ (N / 2 : ℝ) = π ^ (finrank ℝ K / 2 : ℝ) * π ^ (k / 2 : ℝ) := by
      have h : (N : ℝ) = finrank ℝ K + k := by exact_mod_cast hK.symm
      rw [← Real.rpow_add pi_pos, h, add_div]
    have h3 : ρ ^ (N - 1) = ρ ^ finrank ℝ K * ρ ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1, h2, h3]
    have h4 : π ^ (finrank ℝ K / 2 : ℝ) ≠ 0 := by positivity
    have h5 : π ^ (k / 2 : ℝ) ≠ 0 := by positivity
    field_simp
  have hpos : ∀ M (x : EuclideanSpace ℝ (Fin M)), 0 ≤ gaussian M x := fun M x => by
    rw [gaussian]
    positivity
  have hint : Integrable (fun p : K × ℝ => p.2 ^ (N - 1) * gaussian N (p.2 • (u + p.1)))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' (Continuous.aestronglyMeasurable (by unfold gaussian; fun_prop))]
    constructor
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with ρ hρ
      have hρ : 0 < ρ := hρ
      simp only [hexp]
      refine Integrable.const_mul (by_contra fun h => ?_) _
      have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := K) (pow_pos hρ 2)
      rw [integral_undef h] at h1
      exact (Real.rpow_pos_of_pos (by positivity) _).ne h1
    · have h : IntegrableOn (fun ρ : ℝ => ρ ^ (k - 1) * gaussian k (ρ • u')) (Ioi 0) := by
        have h1 : IntegrableOn (fun ρ : ℝ => (π ^ (k / 2 : ℝ))⁻¹ *
            (ρ ^ ((k - 1 : ℕ) : ℝ) * rexp (-‖u‖ ^ 2 * ρ ^ 2))) (Ioi 0) :=
          Integrable.const_mul (integrableOn_rpow_mul_exp_neg_mul_sq (by positivity)
            (by linarith [(k - 1).cast_nonneg (α := ℝ)])) _
        refine h1.congr_fun (fun ρ _ => ?_) measurableSet_Ioi
        simp only [gaussian, norm_smul, hu', mul_pow, Real.norm_eq_abs, sq_abs, Real.rpow_natCast]
        ring_nf
      refine h.congr_fun (fun ρ hρ => (hslice ρ hρ).symm.trans ?_) measurableSet_Ioi
      refine integral_congr_ae (Eventually.of_forall fun c => ?_)
      exact (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hρ) _) (hpos _ _))).symm
  rw [← hray', ← setIntegral_congr_fun measurableSet_Ioi hslice, ← integral_integral_swap hint]
  exact integral_congr_ae (Eventually.of_forall fun c => (hray c).symm)

variable {n N : ℕ}

/-- The solid angle in the direction `d`, per volume of the model space, of a vector space mapped
by `B` into a Euclidean space. -/
def solidAngle (B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (d : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  B.toLinearMap.normDet *
    (((n + 1 : ℕ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹ *
      (‖B d‖ ^ (n + 1))⁻¹)

/-- It is positive. -/
theorem solidAngle_pos {B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hB : Function.Injective B) {d : EuclideanSpace ℝ (Fin (n + 1))} (hd : d ≠ 0) :
    0 < solidAngle B d := by
  have hBd : 0 < ‖B d‖ := norm_pos_iff.2 ((map_ne_zero_iff B hB).2 hd)
  have h1 : 0 < B.toLinearMap.normDet := B.toLinearMap.normDet_nonneg.lt_of_ne' fun h0 =>
    LinearMap.normDet_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 hB)
  have h2 : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  rw [solidAngle]
  positivity

/-- **Its change with the metric**, in a direction that is kept. -/
theorem solidAngle_comp (B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N))
    {M : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {d : EuclideanSpace ℝ (Fin (n + 1))} (hd : M d = d) :
    solidAngle (B ∘L M) d = |LinearMap.det M.toLinearMap| * solidAngle B d := by
  have hdet : (B ∘L M).toLinearMap.normDet =
      |LinearMap.det M.toLinearMap| * B.toLinearMap.normDet := by
    rw [← LinearMap.normDet_eq_abs_det, mul_comm]
    exact LinearMap.normDet_comp_of_finrank_eq M.toLinearMap B.toLinearMap rfl
  rw [solidAngle, solidAngle, hdet, mul_assoc, ContinuousLinearMap.comp_apply, hd]

variable {P : PolarisedManifold n} (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N)

/-- The angular form at radius zero. -/
theorem polar_zero_eq {σ : P.M} (hs : ∀ x, A.s x = 0) (hg : ∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b)
    {d : EuclideanSpace ℝ (Fin (n + 1))} (hd : d ≠ 0)
    (ξ : Fin n → EuclideanSpace ℝ (Fin (n + 1))) :
    A.polar σ ((0 : ℝ), extChartAt (𝓡∂ (n + 1)) σ σ, derivAt (𝓡∂ (n + 1)) A.e σ d)
        (fun i => ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin (n + 1))),
          derivAt (𝓡∂ (n + 1)) A.e σ (ξ i))) =
      A.chartSign σ * (solidAngle (derivAt (𝓡∂ (n + 1)) A.e σ) d *
        detForm (AngularForm.stdBasis (n + 1)) (Fin.cons d ξ)) := by
  set B := derivAt (𝓡∂ (n + 1)) A.e σ
  have hB : B ∈ immersive := A.derivAt_mem_immersive σ
  have hBi := injective_of_mem_immersive hB
  set δ := A.jet σ
  have hδ : δ.2.2 = 0 := by
    have h0 : A.s = fun _ => 0 := funext hs
    refine Prod.ext (hs σ) ?_
    show mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) A.s σ = 0
    rw [h0, mfderiv_const]
  rw [Data.polar, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, A.signIn_self, smul_eq_mul, polarLocal,
    show jetField (extChartAt (𝓡∂ (n + 1)) σ).target (A.derivIn σ) (A.transIn σ)
      (extChartAt (𝓡∂ (n + 1)) σ σ) = δ from A.jetIn_self σ]
  refine congrArg (A.chartSign σ * ·) ?_
  have hBd : B d ≠ 0 := (map_ne_zero_iff B hBi).2 hd
  have hu : rangeProj δ.1 (B d) ≠ 0 := by
    rwa [show rangeProj δ.1 (B d) = B d from rangeProj_apply_self hB d]
  refine ((radialValue_zero_apply A.contDiff_g A.support_g hg A.integral_g (δ := δ) hB hδ hu
    fun i => (0, B (ξ i))).2).trans ?_
  have hv : ∀ c : EuclideanSpace ℝ (Fin N), rayVolume δ (B d) (fun i => (0, B (ξ i))) 1 c =
      detForm (AngularForm.stdBasis (n + 1)) (Fin.cons d ξ) := fun c => by
    refine congrArg (detForm (AngularForm.stdBasis (n + 1))) (congrArg₂ _ ?_ (funext fun i => ?_))
    · exact leftInv_apply_self hB d
    · rw [map_zero, zero_apply, sub_zero, one_smul]
      exact leftInv_apply_self hB (ξ i)
  have hdet : √(LinearMap.det (B.adjoint ∘L B).toLinearMap) = B.toLinearMap.normDet :=
    (congrArg Real.sqrt B.normDet_sq.symm).trans (Real.sqrt_sq B.toLinearMap.normDet_nonneg)
  have hK : finrank ℝ (LinearMap.range B.toLinearMap)ᗮ + (n + 1) = N := by
    have h := (LinearMap.range B.toLinearMap).finrank_add_finrank_orthogonal
    rw [LinearMap.finrank_range_of_inj hBi, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h
    rw [add_comm]
    exact h
  have hnormal := integral_normal_pow n.succ_pos hK hBd
    (Submodule.le_orthogonal_orthogonal _ ⟨d, rfl⟩)
  simp only [hv, integral_mul_const]
  rw [← mul_assoc]
  exact congrArg (· * _) (congrArg₂ (· * ·) hdet hnormal)

end StatementNotions
