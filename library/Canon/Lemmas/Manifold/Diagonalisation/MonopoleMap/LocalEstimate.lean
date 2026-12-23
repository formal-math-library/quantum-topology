/-
The twisted inequality of Gårding for the Dirac operator in a cut-off frame.
-/
import Canon.Lemmas.Analysis.DiracSystem.TwistedGarding
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.CutReading

/-!
# The estimate in one frame

In a chart and a frame, the twisted derivatives of a cut-off spinor and the pairing of `d a` with
the quadratic map are bounded by the square of `D ψ + i a ψ` and by the square of `ψ`, with
constants independent of the one-form `a`.

## Main result

* `Manifold.SpincStructureFour.SpinorAtlas.exists_local_le`.
-/

open Bundle Matrix Module Set Function Filter MeasureTheory SeibergWitten
open DiracSystem (twistDeriv)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open scoped Manifold ContDiff Matrix Topology RealInnerProductSpace

noncomputable section

namespace Manifold.SpincStructureFour.SpinorAtlas

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (𝔄 : S.SpinorAtlas)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A component of Clifford multiplication of a spinor by `i a`, and of `D ψ`, vanishes with the
cut-off. -/
theorem minusField_add_cliffordField_eq_zero (a : smoothForms (𝓡 4) M 1) (t : S.minusSections)
    (ψ : S.plusSections) {x : M} {k : Fin 𝔄.count} (hx : 𝔄.cut k x = 0) :
    (𝔄.minusField t x + 𝔄.cliffordField x (𝔄.formField a x) (𝔄.plusField ψ x)) k = 0 := by
  simp [minusField_apply, cliffordField_apply, plusField_apply, hx]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Outside the support of `ext` the cut-off vanishes. -/
theorem cut_eq_zero_of_notMem {x : M} {k : Fin 𝔄.count} (hx : x ∉ tsupport (𝔄.ext k)) :
    𝔄.cut k x = 0 := by
  by_contra h
  exact hx (subset_closure (by simp [𝔄.ext_eq_one k x (subset_closure h)]))

omit [MeasurableSpace M] [BorelSpace M] in
/-- The cut-off read in the chart is smooth. -/
theorem contDiff_cutChart (k : Fin 𝔄.count) :
    ContDiff ℝ ∞ (SobolevEmbedding.chartExtend (𝓡 4) (𝔄.center k) (𝔄.cut k)) :=
  contDiff_chartExtend _ (isClosed_tsupport (𝔄.cut k)).isCompact
    ((𝔄.tsupport_cut k).trans inter_subset_left)
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx) (𝔄.contMDiff_cut k)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A cut-off reading where chart and frame are defined. -/
theorem cutReading_eq_smul (k : Fin 𝔄.count) (ψ : S.plusSections) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ (𝔄.chart k).target) :
    𝔄.cutReading k ψ y = SobolevEmbedding.chartExtend (𝓡 4) (𝔄.center k) (𝔄.cut k) y •
      𝔄.plusReading k ψ.1 ((𝔄.chart k).symm y) := by
  rw [𝔄.cutReading_apply k ψ hy, plusField_apply, chartExtend_chartAt _ _ hy]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The derivative of a cut-off reading where chart and frame are defined. -/
theorem fderiv_cutReading (k : Fin 𝔄.count) (ψ : S.plusSections) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ 𝔄.image k) (v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (𝔄.cutReading k ψ) y v =
      SobolevEmbedding.chartExtend (𝓡 4) (𝔄.center k) (𝔄.cut k) y •
          fderiv ℝ (fun z => 𝔄.plusReading k ψ.1 ((𝔄.chart k).symm z)) y v +
        fderiv ℝ (SobolevEmbedding.chartExtend (𝓡 4) (𝔄.center k) (𝔄.cut k)) y v •
          𝔄.plusReading k ψ.1 ((𝔄.chart k).symm y) := by
  have h : ContDiffOn ℝ ∞ (fun z => 𝔄.plusReading k ψ.1 ((𝔄.chart k).symm z)) (𝔄.image k) :=
    contMDiffOn_iff_contDiffOn.1 ((𝔄.contMDiffOn_plusReading k ψ).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).mono
        inter_subset_left) fun z hz => 𝔄.symm_mem_domain hz)
  rw [(eventuallyEq_of_mem ((𝔄.chart k).open_target.mem_nhds hy.1)
      fun z hz => 𝔄.cutReading_eq_smul k ψ hz).fderiv_eq,
    fderiv_fun_smul ((𝔄.contDiff_cutChart k).differentiable (by simp) y)
      ((h.contDiffAt ((𝔄.isOpen_image k).mem_nhds hy)).differentiableAt (by simp))]
  rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The twisted system on a cut-off reading** is `D ψ + i a ψ` and a term without derivatives. -/
theorem sum_twistDeriv_cutReading (k : Fin 𝔄.count)
    {D : S.plusSections →ₗ[ℂ] S.minusSections} {b : EuclideanSpace ℝ (Fin 4) → Spinor →L[ℝ] Spinor}
    (hdirac : ∀ (ψ : S.plusSections), ∀ y ∈ 𝔄.image k,
      𝔄.minusReading k (D ψ).1 ((𝔄.chart k).symm y) =
        (∑ m, chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) m y
          (fderiv ℝ (fun z => 𝔄.plusReading k ψ.1 ((𝔄.chart k).symm z)) y
            (EuclideanSpace.single m 1))) +
          b y (𝔄.plusReading k ψ.1 ((𝔄.chart k).symm y)))
    (a : smoothForms (𝓡 4) M 1) (ψ : S.plusSections) (r : ℝ) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ 𝔄.cutSupport k) :
    (∑ i, (r • chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) i y)
      (twistDeriv (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)) spinorI
        (fun j => formComponent (𝔄.center k) a.1 j) (𝔄.cutReading k ψ) i y)) +
        (r • b y) (𝔄.cutReading k ψ y) =
      r • ((𝔄.minusField (D ψ) ((𝔄.chart k).symm y) +
          𝔄.cliffordField ((𝔄.chart k).symm y) (𝔄.formField a ((𝔄.chart k).symm y))
            (𝔄.plusField ψ ((𝔄.chart k).symm y))) k +
        (∑ j, fderiv ℝ (SobolevEmbedding.chartExtend (𝓡 4) (𝔄.center k) (𝔄.cut k)) y
            (EuclideanSpace.single j (1 : ℝ)) •
              chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) j y)
          (𝔄.plusReading k ψ.1 ((𝔄.chart k).symm y))) := by
  have hyU := 𝔄.cutSupport_subset k hy
  have he : 𝔄.ext k ((𝔄.chart k).symm y) = 1 := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [(𝔄.chart k).left_inv (𝔄.tsupport_cut k hx).1]
    exact 𝔄.ext_eq_one k x hx
  have hinv : 𝔄.chart k ((𝔄.chart k).symm y) = y := (𝔄.chart k).right_inv hyU.1
  have hcy := chartExtend_chartAt (𝔄.center k) (𝔄.cut k) hyU.1
  set x := (𝔄.chart k).symm y with hx
  have hclif : ∀ v : 𝔄.Fields, (𝔄.cliffordField x (𝔄.formField a x) v) k =
      ∑ j, formComponent (𝔄.center k) a.1 j y •
        spinorI (chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) j y (v k)) := fun v => by
    simp only [cliffordField_apply, formField_apply, cliffordOp, he, hinv, one_mul, one_smul,
      ContinuousLinearMap.comp_apply]
  rw [PiLp.add_apply, hclif, minusField_apply, hdirac ψ y hyU, plusField_apply, ← hcy]
  simp only [twistDeriv, 𝔄.cutReading_eq_smul k ψ hyU.1, 𝔄.fderiv_cutReading k ψ hyU,
    FunLike.coe_smul, Pi.smul_apply, _root_.sum_apply, map_add, map_smul, smul_add,
    Finset.smul_sum, Finset.sum_add_distrib, ← hx, chartClifford, matrixRealCLM_spinorI, smul_smul,
    mul_comm]
  abel

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **The curvature term on a cut-off reading.** -/
theorem sum_inner_cutReading (k : Fin 𝔄.count) (a : smoothForms (𝓡 4) M 1) (ψ : S.plusSections)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ 𝔄.image k) :
    ∑ i, ∑ j, fderiv ℝ (formComponent (𝔄.center k) a.1 j) y (EuclideanSpace.single i 1) *
      ⟪chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) i y (𝔄.cutReading k ψ y),
        chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) j y
          (spinorI (𝔄.cutReading k ψ y))⟫ =
      -(4 * ⟪𝔄.curvatureField a ((𝔄.chart k).symm y) k,
        𝔄.quadField ((𝔄.chart k).symm y) (𝔄.plusField ψ ((𝔄.chart k).symm y))
          (𝔄.plusField ψ ((𝔄.chart k).symm y)) k⟫) := by
  rw [S.sum_inner_symbol_spinorI (chart_mem_atlas _ _) hy.1 hy.2
    (extDeriv (𝓡 4) a.1 ((𝔄.chart k).symm y))
    (D := fun i j => fderiv ℝ (formComponent (𝔄.center k) a.1 j) y (EuclideanSpace.single i 1))
    (fun i j => extDeriv_chartPush_pair (𝔄.center k) a.2 hy.1 i j),
    𝔄.cutReading_apply k ψ hy.1]
  simp only [plusField_apply, curvatureField_apply, quadField_plusField, curvatureEndo, map_smul,
    FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The curvature term is minus the density times the pairing with the quadratic map. -/
theorem sum_inner_sqrt_density (k : Fin 𝔄.count) (a : smoothForms (𝓡 4) M 1) (ψ : S.plusSections)
    {ρ : EuclideanSpace ℝ (Fin 4) → ℝ} (hρ : ∀ y ∈ (𝔄.chart k).target, 0 ≤ ρ y)
    (hzero : ∀ y ∉ 𝔄.cutSupport k, 𝔄.cutReading k ψ y = 0) (y : EuclideanSpace ℝ (Fin 4)) :
    ∑ i, ∑ j, fderiv ℝ (formComponent (𝔄.center k) a.1 j) y (EuclideanSpace.single i 1) *
      ⟪(Real.sqrt (ρ y) • chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) i y)
          (𝔄.cutReading k ψ y),
        (Real.sqrt (ρ y) • chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) j y)
          (spinorI (𝔄.cutReading k ψ y))⟫ =
      -(ρ y * SobolevEmbedding.chartExtend (𝓡 4) (𝔄.center k) (fun x => 4 * ⟪𝔄.curvatureField a x k,
        𝔄.quadField x (𝔄.plusField ψ x) (𝔄.plusField ψ x) k⟫) y) := by
  by_cases hy : y ∈ 𝔄.cutSupport k
  swap
  · rw [hzero y hy, SobolevEmbedding.chartExtend_eq_zero (S := tsupport (𝔄.cut k)) _
      (fun x hx => by
        simp only [curvatureField_apply, image_eq_zero_of_notMem_tsupport hx, zero_smul,
          inner_zero_left, mul_zero]) hy]
    simp only [map_zero, inner_zero_left, mul_zero, Finset.sum_const_zero, neg_zero]
  have hyU := 𝔄.cutSupport_subset k hy
  rw [chartExtend_chartAt _ _ hyU.1, ← mul_neg, ← 𝔄.sum_inner_cutReading k a ψ hyU]
  simp only [FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination fderiv ℝ (formComponent (𝔄.center k) a.1 j) y (EuclideanSpace.single i 1) *
    ⟪chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) i y (𝔄.cutReading k ψ y),
      chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) j y
        (spinorI (𝔄.cutReading k ψ y))⟫ * Real.mul_self_sqrt (hρ y hyU.1)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The square of the twisted system is bounded by the density times a function on the manifold. -/
theorem norm_sq_twisted_le (k : Fin 𝔄.count) {D : S.plusSections →ₗ[ℂ] S.minusSections}
    {b : EuclideanSpace ℝ (Fin 4) → Spinor →L[ℝ] Spinor}
    (hdirac : ∀ (ψ : S.plusSections), ∀ y ∈ 𝔄.image k,
      𝔄.minusReading k (D ψ).1 ((𝔄.chart k).symm y) =
        (∑ m, chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) m y
          (fderiv ℝ (fun z => 𝔄.plusReading k ψ.1 ((𝔄.chart k).symm z)) y
            (EuclideanSpace.single m 1))) +
          b y (𝔄.plusReading k ψ.1 ((𝔄.chart k).symm y)))
    {B : ℝ} (hB : ∀ y ∈ 𝔄.cutSupport k,
      ‖∑ j, fderiv ℝ (SobolevEmbedding.chartExtend (𝓡 4) (𝔄.center k) (𝔄.cut k)) y
        (EuclideanSpace.single j (1 : ℝ)) •
          chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) j y‖ ≤ B)
    (a : smoothForms (𝓡 4) M 1) (ψ : S.plusSections) {ρ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hρ : ∀ y ∈ (𝔄.chart k).target, 0 ≤ ρ y) {F : M → ℝ}
    (hF : ∀ x, F x = 2 * ‖(𝔄.minusField (D ψ) x +
      𝔄.cliffordField x (𝔄.formField a x) (𝔄.plusField ψ x)) k‖ ^ 2 +
        2 * B ^ 2 * (𝔄.ext k x ^ 2 * ‖𝔄.plusField ψ x‖ ^ 2))
    (hF0 : ∀ x ∉ tsupport (𝔄.ext k), F x = 0) (y : EuclideanSpace ℝ (Fin 4)) :
    ‖(∑ i, (Real.sqrt (ρ y) • chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) i y)
        (twistDeriv (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)) spinorI
          (fun j => formComponent (𝔄.center k) a.1 j) (𝔄.cutReading k ψ) i y)) +
        (Real.sqrt (ρ y) • b y) (𝔄.cutReading k ψ y)‖ ^ 2 ≤
      ρ y * SobolevEmbedding.chartExtend (𝓡 4) (𝔄.center k) F y := by
  by_cases hy : y ∈ 𝔄.cutSupport k
  swap
  · have hy' : y ∉ tsupport (𝔄.cutReading k ψ) := fun h => hy (𝔄.tsupport_cutReading k ψ h)
    simp only [image_eq_zero_of_notMem_tsupport hy', DiracSystem.twistDeriv_eq_zero hy', map_zero,
      Finset.sum_const_zero, add_zero, norm_zero, zero_pow two_ne_zero]
    by_cases ht : y ∈ (𝔄.chart k).target
    · refine mul_nonneg (hρ y ht) ?_
      rw [chartExtend_chartAt _ _ ht, hF]
      positivity
    · rw [SobolevEmbedding.chartExtend_eq_zero _ hF0 fun h =>
        ht (chart_image_subset _ ((𝔄.tsupport_ext k).trans inter_subset_left) h), mul_zero]
  have hyU := 𝔄.cutSupport_subset k hy
  have he : 𝔄.ext k ((𝔄.chart k).symm y) = 1 := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [(𝔄.chart k).left_inv (𝔄.tsupport_cut k hx).1]
    exact 𝔄.ext_eq_one k x hx
  rw [𝔄.sum_twistDeriv_cutReading k hdirac a ψ _ hy, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hρ y hyU.1), chartExtend_chartAt _ _ hyU.1, hF, he, one_pow, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hρ y hyU.1)
  set x := (𝔄.chart k).symm y
  set L := ∑ j, fderiv ℝ (SobolevEmbedding.chartExtend (𝓡 4) (𝔄.center k) (𝔄.cut k)) y
    (EuclideanSpace.single j (1 : ℝ)) • chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) j y
  set v := L (𝔄.plusReading k ψ.1 x)
  set r := (𝔄.minusField (D ψ) x + 𝔄.cliffordField x (𝔄.formField a x) (𝔄.plusField ψ x)) k
  have hv : ‖v‖ ≤ B * ‖𝔄.plusField ψ x‖ := by
    refine (L.le_opNorm _).trans (mul_le_mul (hB y hy) (le_of_eq ?_) (norm_nonneg _)
      ((norm_nonneg _).trans (hB y hy)))
    rw [𝔄.norm_plusField]
    exact 𝔄.norm_plusReading (𝔄.symm_mem_domain hyU) ψ.1
  calc ‖r + v‖ ^ 2 ≤ (‖r‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ 2 * ‖r‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
        linarith [sq_nonneg (‖r‖ - ‖v‖), add_sq ‖r‖ ‖v‖, sub_sq ‖r‖ ‖v‖]
    _ ≤ _ := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hv 2]

/-- The square mean of a cut-off reading is bounded by that of the spinor. -/
theorem integral_sq_cutReading_le [T2Space M] (k : Fin 𝔄.count) :
    ∃ C, 0 ≤ C ∧ ∀ ψ : S.plusSections, ∫ y, ‖𝔄.cutReading k ψ y‖ ^ 2 ≤
      C * ∫ x, ‖𝔄.plusField ψ x‖ ^ 2 ∂(Riemannian.volumeMeasure g) := by
  have hmetric := Riemannian.isMetricOn_chartMetric g
    (chart_mem_atlas (EuclideanSpace ℝ (Fin 4)) (𝔄.center k))
  obtain ⟨m, hm, hmρ⟩ := (𝔄.isCompact_cutSupport k).exists_forall_le' (a := (0 : ℝ))
    ((Riemannian.Coord.contDiffOn_volDensity hmetric).continuousOn.mono
      ((𝔄.cutSupport_subset k).trans inter_subset_left))
    fun y hy => Riemannian.Coord.volDensity_pos hmetric (𝔄.cutSupport_subset k hy).1
  refine ⟨m⁻¹, by positivity, fun ψ => ?_⟩
  have h0 : ∀ x ∉ tsupport (𝔄.cut k), ‖𝔄.plusField ψ x k‖ ^ 2 = 0 := fun x hx => by
    simp [𝔄.plusField_eq_zero ψ hx]
  have hc2 : Continuous fun x => ‖𝔄.plusField ψ x k‖ ^ 2 :=
    ((PiLp.continuous_apply 2 _ k).comp (𝔄.plusField ψ).continuous).norm.pow 2
  have hsub := (𝔄.tsupport_cut k).trans inter_subset_left
  obtain ⟨hd, hds⟩ := continuous_density_mul_chartExtend g (𝔄.center k)
    (isClosed_tsupport _).isCompact hsub h0 hc2
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
    ((hd.integrable_of_hasCompactSupport hds).const_mul m⁻¹)
    (Eventually.of_forall fun y => ?_)).trans ?_
  · change _ ≤ m⁻¹ * (_ * _)
    by_cases hy : y ∈ 𝔄.cutSupport k
    · have hy' := (𝔄.cutSupport_subset k hy).1
      rw [chartExtend_chartAt _ _ hy', 𝔄.cutReading_apply k ψ hy', ← mul_assoc]
      refine le_mul_of_one_le_left (sq_nonneg _) ?_
      rw [inv_mul_eq_div, one_le_div hm]
      exact hmρ y hy
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (𝔄.tsupport_cutReading k ψ h),
        SobolevEmbedding.chartExtend_eq_zero _ h0 hy]
      simp
  · rw [integral_const_mul, integral_density_mul_chartExtend g (𝔄.center k) hsub h0 hc2]
    refine mul_le_mul_of_nonneg_left (integral_mono
      (Riemannian.Global.integrable_of_continuous g hc2)
      (Riemannian.Global.integrable_of_continuous g ((𝔄.plusField ψ).continuous.norm.pow 2))
      fun x => ?_) (by positivity)
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 𝔄.count => Spinor) (𝔄.plusField ψ x)]
    exact Finset.single_le_sum (f := fun l => ‖𝔄.plusField ψ x l‖ ^ 2) (fun l _ => sq_nonneg _)
      (Finset.mem_univ k)

/-- **The inequality in one frame.** -/
theorem exists_local_le [T2Space M] {A : DeterminantConnection S}
    {D : S.plusSections →ₗ[ℂ] S.minusSections} (hD : A.IsDiracOperator D) (k : Fin 𝔄.count) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (a : smoothForms (𝓡 4) M 1) (ψ : S.plusSections),
      c * (∑ i, ∫ y, ‖twistDeriv (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)) spinorI
          (fun j => formComponent (𝔄.center k) a.1 j) (𝔄.cutReading k ψ) i y‖ ^ 2) +
        (∫ x, 4 * ⟪𝔄.curvatureField a x k,
          𝔄.quadField x (𝔄.plusField ψ x) (𝔄.plusField ψ x) k⟫ ∂(Riemannian.volumeMeasure g)) ≤
      4 * (∫ x, ‖(𝔄.minusField (D ψ) x +
          𝔄.cliffordField x (𝔄.formField a x) (𝔄.plusField ψ x)) k‖ ^ 2
            ∂(Riemannian.volumeMeasure g)) +
        C * ∫ x, ‖𝔄.plusField ψ x‖ ^ 2 ∂(Riemannian.volumeMeasure g) := by
  set φ := 𝔄.chart k
  have hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin 4)) M := chart_mem_atlas _ _
  set U := 𝔄.image k
  set K := 𝔄.cutSupport k
  have hK : IsCompact K := 𝔄.isCompact_cutSupport k
  have hKU : K ⊆ U := 𝔄.cutSupport_subset k
  set ρ := Riemannian.Coord.volDensity (chartMetric g.inner φ)
  have hmetric := Riemannian.isMetricOn_chartMetric g hφ
  have hρd : ContDiffOn ℝ ∞ ρ U :=
    (Riemannian.Coord.contDiffOn_volDensity hmetric).mono inter_subset_left
  have hρpos : ∀ y ∈ φ.target, 0 < ρ y := fun y hy => Riemannian.Coord.volDensity_pos hmetric hy
  have hsq : ContDiffOn ℝ ∞ (fun y => Real.sqrt (ρ y)) U :=
    hρd.sqrt fun y hy => (hρpos y hy.1).ne'
  set Γ := chartClifford g φ (S.clifford (𝔄.index k))
  obtain ⟨b, hb, hdirac⟩ := 𝔄.exists_dirac_chart hD k
  obtain ⟨c, C, hc, hC, hmain⟩ :=
    DiracSystem.exists_twisted_le_on (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))))
      (J := spinorI) (g := fun i j y => ρ y * chartCoframe g φ j y i)
      (𝔄.isOpen_image k) hK hKU (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ))
      (a := fun j y => Real.sqrt (ρ y) • Γ j y) (b := fun y => Real.sqrt (ρ y) • b y)
      (fun j => hsq.smul (𝔄.contDiffOn_chartClifford k j)) (hsq.smul hb) inner_spinorI
      (fun j y _ p => by
        simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, Γ, chartClifford,
          matrixRealCLM_spinorI])
      (fun i j => hρd.mul ((((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff).comp_contDiffOn
        (contDiffOn_chartCoframe (g := g) hφ j)).mono inter_subset_left))
      (fun i j y hy p q => by
        have h := congrArg (fun N => (star p.ofLp ⬝ᵥ (N *ᵥ q.ofLp)).re)
          (S.conjTranspose_symbolMatrix_mul_add hφ hy.1 hy.2 i j)
        simp only [add_mulVec, dotProduct_add, Complex.add_re, smul_mulVec, one_mulVec,
          dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, ← inner_eq_re] at h
        simp only [FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
          Γ, chartClifford_eq_symbolMatrix, inner_matrixRealCLM]
        have hs := Real.mul_self_sqrt (hρpos y hy.1).le
        linear_combination (Real.sqrt (ρ y) * Real.sqrt (ρ y)) * h +
          2 * chartCoframe g φ j y i * ⟪p, q⟫ * hs)
      (fun y hy p hp => by
        simp only [mul_assoc, ← Finset.mul_sum]
        exact mul_pos (hρpos y hy.1) (sum_coframe_mul_pos hφ hy.1 hp))
  -- the derivative of the cut-off
  set L := fun y => ∑ j, fderiv ℝ (SobolevEmbedding.chartExtend (𝓡 4) (𝔄.center k) (𝔄.cut k)) y
    (EuclideanSpace.single j (1 : ℝ)) • Γ j y
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := L) (continuousOn_finsetSum _ fun j _ =>
    ((((𝔄.contDiff_cutChart k).continuous_fderiv (by simp)).clm_apply
      continuous_const).continuousOn.mono (subset_univ K)).smul
        ((𝔄.contDiffOn_chartClifford k j).continuousOn.mono hKU))
  obtain ⟨T, hT⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((𝔄.contMDiff_ext k).continuous.continuousOn (s := univ))
  obtain ⟨C', hC', hsqle⟩ := 𝔄.integral_sq_cutReading_le k
  refine ⟨c, 4 * B ^ 2 * T ^ 2 + C * C', hc, by positivity, fun a ψ => ?_⟩
  set α := fun j => formComponent (𝔄.center k) a.1 j
  set u := 𝔄.cutReading k ψ
  set R := fun x => (𝔄.minusField (D ψ) x +
    𝔄.cliffordField x (𝔄.formField a x) (𝔄.plusField ψ x)) k with hR
  set f := fun x => 4 * ⟪𝔄.curvatureField a x k,
    𝔄.quadField x (𝔄.plusField ψ x) (𝔄.plusField ψ x) k⟫ with hf
  set F := fun x => 2 * ‖R x‖ ^ 2 + 2 * B ^ 2 * (𝔄.ext k x ^ 2 * ‖𝔄.plusField ψ x‖ ^ 2) with hF
  -- continuity and supports of the functions on the manifold
  have hproj : Continuous fun v : 𝔄.Fields => v k := PiLp.continuous_apply 2 _ k
  have hRc : Continuous R := hproj.comp ((𝔄.minusField (D ψ)).continuous.add
    ((𝔄.cliffordField.continuous.clm_apply (𝔄.formField a).continuous).clm_apply
      (𝔄.plusField ψ).continuous))
  have hFc : Continuous F := ((hRc.norm.pow 2).const_mul 2).add
    (((((𝔄.contMDiff_ext k).continuous.pow 2)).mul
      ((𝔄.plusField ψ).continuous.norm.pow 2)).const_mul (2 * B ^ 2))
  have hfc : Continuous f := (((PiLp.continuous_apply 2 _ k).comp
    (𝔄.curvatureField a).continuous).inner ((PiLp.continuous_apply 2 _ k).comp
      ((𝔄.quadField.continuous.clm_apply (𝔄.plusField ψ).continuous).clm_apply
        (𝔄.plusField ψ).continuous))).const_mul 4
  have hsupp : tsupport (𝔄.ext k) ⊆ (chartAt _ (𝔄.center k)).source :=
    (𝔄.tsupport_ext k).trans inter_subset_left
  have hF0 : ∀ x ∉ tsupport (𝔄.ext k), F x = 0 := fun x hx => by
    simp only [hF, hR, 𝔄.minusField_add_cliffordField_eq_zero a (D ψ) ψ
      (𝔄.cut_eq_zero_of_notMem hx), image_eq_zero_of_notMem_tsupport hx]
    simp
  have hf0 : ∀ x ∉ tsupport (𝔄.ext k), f x = 0 := fun x hx => by
    simp [hf, curvatureField_apply, 𝔄.cut_eq_zero_of_notMem hx]
  have hcompact : IsCompact (tsupport (𝔄.ext k)) := (isClosed_tsupport _).isCompact
  have hpt := 𝔄.norm_sq_twisted_le k hdirac hB a ψ (fun y hy => (hρpos y hy).le) (F := F)
    (fun _ => rfl) hF0
  have hcurv := 𝔄.sum_inner_sqrt_density k a ψ (fun y hy => (hρpos y hy).le)
    fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (𝔄.tsupport_cutReading k ψ h)
  -- assembly
  have hineq := hmain α (fun j => ((contDiffOn_formComponent (𝔄.center k) a.2 j).of_le
    (by simp)).mono inter_subset_left) u ((𝔄.contDiff_cutReading k ψ).of_le ENat.LEInfty.out)
    (𝔄.tsupport_cutReading k ψ)
  have h3 : ∫ y, ∑ i, ∑ j, fderiv ℝ (α j) y (EuclideanSpace.single i 1) *
      ⟪(Real.sqrt (ρ y) • Γ i y) (u y), (Real.sqrt (ρ y) • Γ j y) (spinorI (u y))⟫ =
        -∫ x, f x ∂(Riemannian.volumeMeasure g) := by
    rw [integral_congr_ae (Eventually.of_forall hcurv), integral_neg]
    exact congrArg Neg.neg (integral_density_mul_chartExtend g (𝔄.center k) hsupp hf0 hfc)
  obtain ⟨hFd, hFs⟩ := continuous_density_mul_chartExtend g (𝔄.center k) hcompact hsupp hF0 hFc
  have h1 : ∫ y, ‖(∑ i, (Real.sqrt (ρ y) • Γ i y) (twistDeriv
      (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)) spinorI α u i y)) +
        (Real.sqrt (ρ y) • b y) (u y)‖ ^ 2 ≤
      2 * (∫ x, ‖R x‖ ^ 2 ∂(Riemannian.volumeMeasure g)) +
        2 * B ^ 2 * T ^ 2 * ∫ x, ‖𝔄.plusField ψ x‖ ^ 2 ∂(Riemannian.volumeMeasure g) := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
      (hFd.integrable_of_hasCompactSupport hFs) (Eventually.of_forall hpt)).trans ?_
    rw [integral_density_mul_chartExtend g (𝔄.center k) hsupp hF0 hFc]
    have i1 : Integrable (fun x => 2 * ‖R x‖ ^ 2) (Riemannian.volumeMeasure g) :=
      Riemannian.Global.integrable_of_continuous g ((hRc.norm.pow 2).const_mul 2)
    have i2 : Integrable (fun x => 2 * B ^ 2 * T ^ 2 * ‖𝔄.plusField ψ x‖ ^ 2)
        (Riemannian.volumeMeasure g) := Riemannian.Global.integrable_of_continuous g
      (((𝔄.plusField ψ).continuous.norm.pow 2).const_mul (2 * B ^ 2 * T ^ 2))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono (Riemannian.Global.integrable_of_continuous g hFc) (i1.add i2) fun x => ?_
    have hθ : 𝔄.ext k x ^ 2 ≤ T ^ 2 := by
      have := hT x (mem_univ x)
      rw [← sq_abs (𝔄.ext k x)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    simp only [hF]
    nlinarith [mul_le_mul_of_nonneg_right hθ
      (mul_nonneg (sq_nonneg B) (sq_nonneg ‖𝔄.plusField ψ x‖))]
  have h2 : ∫ y, ‖u y‖ ^ 2 ≤ C' * ∫ x, ‖𝔄.plusField ψ x‖ ^ 2 ∂(Riemannian.volumeMeasure g) :=
    hsqle ψ
  simp only [hR] at h1
  simp only [FunLike.coe_smul, Pi.smul_apply] at h1 h3 hineq ⊢
  linarith [mul_le_mul_of_nonneg_left h2 hC]

end Manifold.SpincStructureFour.SpinorAtlas
