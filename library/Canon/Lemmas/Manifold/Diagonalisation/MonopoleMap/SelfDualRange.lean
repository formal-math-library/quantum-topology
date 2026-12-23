/-
The range of `d⁺` and its estimate in the fields of the monopole map.
-/
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.GraphCompact
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.SelfDualEndo
import Canon.Lemmas.Manifold.Diagonalisation.SelfDual.FourBound

/-!
# The range and the bound of `d⁺` on coexact one-forms

On a closed four-manifold without closed self-dual forms other than zero, the truncated quadratic
map of every spinor is the curvature field of a coexact one-form, and on coexact one-forms the
norm of `L²` of the curvature field bounds the norm of `L⁴` of the one-form read in the charts.

## Main results

* `Manifold.SpincStructureFour.SpinorAtlas.coexactForms`: the coexact smooth one-forms.
* `Manifold.SpincStructureFour.SpinorAtlas.truncation_mem_closure`: the range.
* `Manifold.SpincStructureFour.SpinorAtlas.exists_norm_formField_le`: the estimate.
-/

open Bundle MeasureTheory Module Set Function SeibergWitten
open Manifold.SobolevEmbedding (chartExtend_eq_zero)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

noncomputable section

namespace SeibergWitten

attribute [local instance] fact_one_le_four

/-- The fourth power of the norm in `L⁴` is the integral of the fourth powers. -/
theorem toReal_eLpNorm_four_pow {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {ν : Measure X} {f : X → V} (hf : MemLp f 4 ν) :
    (eLpNorm f 4 ν).toReal ^ 4 = ∫ x, ‖f x‖ ^ 4 ∂ν := by
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 4 ∂ν := integral_nonneg fun x => by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast _ 4, ← Real.rpow_mul h0]
  norm_num

/-- The fourth power of the norm in `L⁴` of the class of a continuous function. -/
theorem norm_toLp_four_pow {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (μ : Measure X) [IsFiniteMeasure μ] (v : C(X, V)) :
    ‖ContinuousMap.toLp 4 μ ℝ v‖ ^ 4 = ∫ x, ‖v x‖ ^ 4 ∂μ := by
  have h := ContinuousMap.coeFn_toLp (p := 4) μ (𝕜 := ℝ) v
  rw [Lp.norm_def, eLpNorm_congr_ae h]
  exact toReal_eLpNorm_four_pow ((Lp.memLp _).ae_eq h)

end SeibergWitten

namespace Manifold.SpincStructureFour.SpinorAtlas

attribute [local instance] fact_one_le_four

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (𝔄 : S.SpinorAtlas)

variable (g o) in
/-- The coexact one-forms as smooth one-forms. -/
abbrev coexactForms : Submodule ℝ (smoothForms (𝓡 4) M 1) :=
  (coexactOneForms g o).comap (smoothForms (𝓡 4) M 1).subtype

variable [CompactSpace M] [SecondCountableTopology M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] [IsFiniteMeasure (Riemannian.volumeMeasure g)]

/-- **The truncated quadratic map is in the closure of the range of `d⁺`.** -/
theorem truncation_mem_closure
    (h0 : ∀ η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 4) η → extDeriv (𝓡 4) η = 0 → IsSelfDual g o η → η = 0)
    (ψ : S.plusSections) :
    ContinuousMap.toLp 2 (Riemannian.volumeMeasure g) ℝ
        (truncationMap 𝔄.quadField (𝔄.plusField ψ)) ∈
      ((coexactForms g o).map
        (classes 2 (Riemannian.volumeMeasure g) (R := smoothForms (𝓡 4) M 1)
          𝔄.curvatureField)).topologicalClosure := by
  obtain ⟨β, hβ, hsd, hcurv⟩ := 𝔄.exists_curvatureField_eq_truncationMap ψ
  obtain ⟨a, ha, hd⟩ := exists_mem_coexactOneForms_selfDualPart_eq h0 hβ hsd
  exact Submodule.le_topologicalClosure _
    ⟨⟨a, isSmoothForm_of_mem_coexactOneForms ha⟩, ha,
      congrArg (ContinuousMap.toLp 2 (Riemannian.volumeMeasure g) ℝ)
        (hcurv ⟨a, isSmoothForm_of_mem_coexactOneForms ha⟩ hd)⟩

omit [CompactSpace M] [SecondCountableTopology M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The components of a one-form are bounded by its norm in the chart. -/
theorem norm_formComponent_le (x₀ : M) (a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin 4)) :
    ‖(WithLp.toLp 2 fun j => formComponent x₀ a j y : EuclideanSpace ℝ (Fin 4))‖ ≤
      2 * ‖formInChartB (𝓡 4) x₀ a y‖ := by
  have hj : ∀ j, formComponent x₀ a j y ^ 2 ≤ ‖formInChartB (𝓡 4) x₀ a y‖ ^ 2 := fun j => by
    rw [← sq_abs, ← Real.norm_eq_abs]
    refine pow_le_pow_left₀ (norm_nonneg _) (((formInChartB (𝓡 4) x₀ a y).le_opNorm _).trans_eq
      ?_) 2
    simp
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [hj 0, hj 1, hj 2, hj 3]

/-- **On coexact one-forms `d⁺` bounds the one-form in `L⁴`.** -/
theorem exists_norm_formField_le :
    ∃ C : ℝ, ∀ a ∈ coexactForms g o,
      ‖classes 4 (Riemannian.volumeMeasure g) 𝔄.formField a‖ ≤
        C * ‖classes 2 (Riemannian.volumeMeasure g) 𝔄.curvatureField a‖ := by
  set μ := Riemannian.volumeMeasure g
  choose b _ hb _ using fun x : M =>
    isPosOrthoFrame_positiveFrameMap (g := g) (o := o) (mem_extChartAt_source x)
  set K := fun k => 𝔄.chart k '' tsupport (𝔄.ext k)
  have hsub : ∀ k, tsupport (𝔄.ext k) ⊆ (𝔄.chart k).source := fun k =>
    (𝔄.tsupport_ext k).trans inter_subset_left
  have hK : ∀ k, IsCompact (K k) := fun k =>
    isCompact_chart_image (𝔄.center k) (isClosed_tsupport _).isCompact (hsub k)
  have hKt : ∀ k, K k ⊆ (𝔄.chart k).target := fun k => chart_image_subset (𝔄.center k) (hsub k)
  choose C hC0 hC using fun k => exists_eLpNorm_formInChartB_le (g := g) (o := o) (𝔄.center k)
    (hK k) (by simpa using hKt k)
  set ρ := fun k => Riemannian.Coord.volDensity (chartMetric g.inner (𝔄.chart k))
  have hmet := fun k => Riemannian.isMetricOn_chartMetric g
    (chart_mem_atlas (EuclideanSpace ℝ (Fin 4)) (𝔄.center k))
  choose R hR using fun k => (hK k).exists_bound_of_continuousOn
    ((Riemannian.Coord.contDiffOn_volDensity (hmet k)).continuousOn.mono (hKt k))
  choose T hT using fun k => isCompact_univ.exists_bound_of_continuousOn
    ((𝔄.contMDiff_ext k).continuous.continuousOn (s := univ))
  set A := (𝔄.count : ℝ) * ∑ k, |R k| * ((2 * T k) ^ 4 * C k ^ 4) + 1
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity)
  refine ⟨A, fun a ha => ?_⟩
  set f := 𝔄.formField a
  set D := ∫ x, ‖𝔄.curvatureField a x‖ ^ 2 ∂μ
  have hD0 : 0 ≤ D := integral_nonneg fun x => sq_nonneg _
  have hD : D = ∫ x, ∑ i, ∑ l,
      selfDualPart g o (extDeriv (𝓡 4) a.1) x ![b x i, b x l] ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => 𝔄.norm_sq_curvatureField a x (hb x))
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h μ := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfc : ∀ k, Continuous fun x => f x k := fun k =>
    (PiLp.continuous_apply 2 _ k).comp f.continuous
  have hk : ∀ k, ∫ x, ‖f x k‖ ^ 4 ∂μ ≤ |R k| * ((2 * T k) ^ 4 * C k ^ 4) * D ^ 2 := fun k => by
    have hq0 : ∀ x ∉ tsupport (𝔄.ext k), ‖f x k‖ ^ 4 = 0 := fun x hx => by
      simp [f, formField, image_eq_zero_of_notMem_tsupport hx]
    set η := formInChartB (𝓡 4) (𝔄.center k) a.1
    have hη : ContinuousOn η (K k) :=
      (a.2 (𝔄.center k)).continuousOn.mono (by simpa using hKt k)
    have : IsFiniteMeasure (volume.restrict (K k) : Measure (EuclideanSpace ℝ (Fin 4))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hK k).measure_lt_top⟩
    obtain ⟨B, hB⟩ := (hK k).exists_bound_of_continuousOn hη
    have hmem : MemLp η 4 (volume.restrict (K k)) :=
      MemLp.of_bound (hη.aestronglyMeasurable (hK k).measurableSet) B
        ((ae_restrict_iff' (hK k).measurableSet).2 (ae_of_all _ hB))
    have h4 : ∫ y in K k, ‖η y‖ ^ 4 ≤ C k ^ 4 * D ^ 2 := by
      rw [← toReal_eLpNorm_four_pow hmem, ← Real.sq_sqrt hD0, ← pow_mul, ← mul_pow, hD]
      refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 4
      have := hC k a.1 ha b hb
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((eLpNorm_indicator_eq_eLpNorm_restrict (f := η) (hK k).measurableSet).symm.trans_le
          this)).trans_eq
        (ENNReal.toReal_ofReal ?_)
      exact mul_nonneg (hC0 k) (Real.sqrt_nonneg _)
    rw [← integral_density_mul_chartExtend g (𝔄.center k) (hsub k) hq0 ((hfc k).norm.pow 4),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K k) fun y hy => by
        rw [chartExtend_eq_zero (𝔄.center k) hq0 hy, mul_zero]]
    calc ∫ y in K k, ρ k y * SobolevEmbedding.chartExtend (𝓡 4) (𝔄.center k)
          (fun x => ‖f x k‖ ^ 4) y
        ≤ ∫ y in K k, |R k| * (2 * T k) ^ 4 * ‖η y‖ ^ 4 := by
          obtain ⟨hc, hs⟩ := continuous_density_mul_chartExtend g (𝔄.center k)
            (isClosed_tsupport _).isCompact (hsub k) hq0 ((hfc k).norm.pow 4)
          refine setIntegral_mono_on (hc.integrable_of_hasCompactSupport hs).integrableOn
            (((hη.norm.pow 4).integrableOn_compact (hK k)).const_mul _) (hK k).measurableSet
            fun y hy => ?_
          have hy' := hKt k hy
          rw [chartExtend_chartAt (𝔄.center k) _ hy', mul_assoc]
          refine mul_le_mul ((le_abs_self _).trans ((hR k y hy).trans (le_abs_self _))) ?_
            (by positivity) (abs_nonneg _)
          rw [← mul_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
          show ‖𝔄.ext k _ • WithLp.toLp 2 fun j =>
            formComponent (𝔄.center k) a.1 j (𝔄.chart k ((𝔄.chart k).symm y))‖ ≤ _
          rw [norm_smul, (𝔄.chart k).right_inv hy', mul_assoc 2 (T k), mul_left_comm 2 (T k)]
          exact mul_le_mul (hT k _ (mem_univ _)) (norm_formComponent_le _ _ _) (norm_nonneg _)
            ((norm_nonneg _).trans (hT k ((𝔄.chart k).symm y) (mem_univ _)))
      _ ≤ |R k| * (2 * T k) ^ 4 * (C k ^ 4 * D ^ 2) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [mul_pow, show ‖classes 2 μ 𝔄.curvatureField a‖ ^ 4 =
    (‖classes 2 μ 𝔄.curvatureField a‖ ^ 2) ^ 2 from pow_mul _ 2 2]
  show ‖ContinuousMap.toLp 4 μ ℝ f‖ ^ 4 ≤ A ^ 4 * (‖ContinuousMap.toLp 2 μ ℝ _‖ ^ 2) ^ 2
  rw [norm_toLp_four_pow, norm_toLp_sq]
  calc ∫ x, ‖f x‖ ^ 4 ∂μ ≤ ∫ x, (𝔄.count : ℝ) * ∑ k, ‖f x k‖ ^ 4 ∂μ := by
        refine integral_mono (hint (f.continuous.norm.pow 4))
          (hint (continuous_const.mul (continuous_finsetSum _ fun k _ => (hfc k).norm.pow 4)))
          fun x => ?_
        show ‖f x‖ ^ 4 ≤ _
        rw [show ‖f x‖ ^ 4 = (‖f x‖ ^ 2) ^ 2 by ring, PiLp.norm_sq_eq_of_L2]
        refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
        simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul]
    _ = (𝔄.count : ℝ) * ∑ k, ∫ x, ‖f x k‖ ^ 4 ∂μ := by
        rw [integral_const_mul, integral_finsetSum]
        exact fun k _ => hint ((hfc k).norm.pow 4)
    _ ≤ (𝔄.count : ℝ) * ∑ k, |R k| * ((2 * T k) ^ 4 * C k ^ 4) * D ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (Nat.cast_nonneg _)
    _ ≤ A ^ 4 * D ^ 2 := by
        rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ hA (by norm_num)))
          (sq_nonneg D)

end Manifold.SpincStructureFour.SpinorAtlas
