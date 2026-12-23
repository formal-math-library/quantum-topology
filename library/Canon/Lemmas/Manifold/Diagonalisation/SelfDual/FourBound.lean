/-
The self-dual part of the derivative bounds coexact one-forms in `L⁴` on compact pieces of charts.
-/
import Canon.Lemmas.Analysis.DiracSystem.GraphFour
import Canon.Lemmas.Manifold.Diagonalisation.SelfDual.Coexact
import Canon.Lemmas.Manifold.Diagonalisation.SelfDual.PointwiseNorm
import Canon.Lemmas.Manifold.Diagonalisation.SelfDual.Volume
import Canon.Lemmas.Riemannian.Entropy.Sobolev

/-!
# The `L⁴` bound by `d⁺`

The fourth power of the pointwise norm of a family of forms on a closed four-manifold has integral
at most a multiple of the fourth power of the graph norm of `d + δ`, and it controls the readings
on every compact subset of the image of a chart.  So on coexact one-forms the norm of `L⁴` of the
coordinates on such a set is bounded by the norm of `L²` of `d⁺`.

## Main results

* `Manifold.exists_integral_norm_coord_pow_four_le`: the bound by the graph norm.
* `Manifold.exists_eLpNorm_formInChartB_le`: the bound by `d⁺` in a chart.
-/

open Module Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

section Charts

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M}

/-- The norm of a reading is the pointwise norm. -/
theorem norm_reading_eq_norm_coord (c : M) (s : (formCharts g o).sections)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) c).target) :
    ‖(formCharts g o).reading c s.1 y‖ =
      ‖(formCharts g o).coord ((extChartAt (𝓡 n) c).symm y) ((extChartAt (𝓡 n) c).symm y)
        (s.1 ((extChartAt (𝓡 n) c).symm y))‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  exact congrArg Real.sqrt ((formCharts g o).inner_coord c _ _
    ((extChartAt (𝓡 n) c).map_target hy) (mem_extChartAt_source _) _ (s.2.1 _) _ (s.2.1 _))

/-- The fourth power of the pointwise norm is continuous. -/
theorem continuous_norm_coord_pow_four (s : (formCharts g o).sections) :
    Continuous fun x => ‖(formCharts g o).coord x x (s.1 x)‖ ^ 4 :=
  ((continuous_inner_coord s s).pow 2).congr fun x => by
    simp [← pow_mul]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The integral of the fourth powers of a reading on a compact set is bounded by the integral of
the fourth power of the pointwise norm. -/
theorem exists_setIntegral_reading_pow_four_le (c : M) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 n) c).target) :
    ∃ C, 0 ≤ C ∧ ∀ s : (formCharts g o).sections,
      ∫ y in K, ‖(formCharts g o).reading c s.1 y‖ ^ 4 ≤
        C * ∫ x, ‖(formCharts g o).coord x x (s.1 x)‖ ^ 4 ∂Riemannian.volumeMeasure g := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) c with hφ
  have hKφ : K ⊆ φ.target := by simpa [hφ] using hKt
  set d := Riemannian.Coord.volDensity (chartMetric g.inner φ) with hd
  have hm := Riemannian.isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) c)
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun s => by simp⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne
    ((Riemannian.Coord.contDiffOn_volDensity hm).continuousOn.mono hKφ)
  have hpos : 0 < d y₀ := Riemannian.Coord.volDensity_pos hm (hKφ hy₀)
  refine ⟨(d y₀)⁻¹, (inv_pos.2 hpos).le, fun s => ?_⟩
  set F := fun x => ‖(formCharts g o).coord x x (s.1 x)‖ ^ 4 with hF
  have hB : IsCompact (φ.symm '' K) := hK.image_of_continuousOn (φ.continuousOn_symm.mono hKφ)
  have hBs : φ.symm '' K ⊆ φ.source := image_subset_iff.2 fun y hy => φ.map_target (hKφ hy)
  have himg : φ '' (φ.symm '' K) = K := φ.toPartialEquiv.image_symm_image_of_subset_target hKφ
  obtain ⟨hint, hle⟩ := Riemannian.Global.integrableOn_and_setIntegral_le g
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) c) hB hBs (continuous_norm_coord_pow_four s)
    fun x => by positivity
  rw [himg] at hint hle
  rw [← div_eq_inv_mul, le_div_iff₀ hpos, mul_comm, ← integral_const_mul]
  refine le_trans (setIntegral_mono_on ?_ hint hK.measurableSet fun y hy => ?_) hle
  · exact ((((s.2.2 c).continuousOn.mono hKt).norm.pow 4).integrableOn_compact hK).const_mul _
  · rw [norm_reading_eq_norm_coord c s (hKt hy)]
    exact mul_le_mul (hmin hy) le_rfl (by positivity)
      (Riemannian.Coord.volDensity_pos hm (hKφ hy)).le

end Charts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Manifold.Orientation (𝓡 4) M}

/-- **In dimension four the graph norm of `d + δ` bounds the norm of `L⁴`.** -/
theorem exists_integral_norm_coord_pow_four_le :
    ∃ C, 0 ≤ C ∧ ∀ s : (formCharts g o).sections,
      ∫ x, ‖(formCharts g o).coord x x (s.1 x)‖ ^ 4 ∂Riemannian.volumeMeasure g ≤
        C * ((formCharts g o).sectionInner volume s.1 s.1 +
          (formCharts g o).sectionInner volume (totalOperator g o s).1
            (totalOperator g o s).1) ^ 2 := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  set I := DiracSystem.SectionCharts.chartIndex (𝓡 4) M
  set ρ := (chartPartition (𝓡 4) M).1 with hρ
  have hK : ∀ c : M, IsCompact (extChartAt (𝓡 4) c '' tsupport (ρ c)) := fun c =>
    (isClosed_tsupport _).isCompact.image_of_continuousOn ((continuousOn_extChartAt (I := 𝓡 4) c).mono
      (DiracSystem.SectionCharts.tsupport_chartPartition c))
  have hKt : ∀ c : M, extChartAt (𝓡 4) c '' tsupport (ρ c) ⊆ (extChartAt (𝓡 4) c).target :=
    fun c => image_subset_iff.2 fun x hx =>
      (extChartAt (𝓡 4) c).map_source (DiracSystem.SectionCharts.tsupport_chartPartition c hx)
  choose C₁ hC₁ hgraph using fun c : I =>
    DiracSystem.Readings.exists_setIntegral_pow_four_le (isDirac_totalOperator g o)
      finrank_euclideanSpace_fin c (hK c) (hKt c)
  choose C₂ hC₂ using fun c : M => (hK c).exists_bound_of_continuousOn
    (((Riemannian.Coord.contDiffOn_volDensity (Riemannian.isMetricOn_chartMetric g
      (chart_mem_atlas (EuclideanSpace ℝ (Fin 4)) c))).continuousOn).mono
        (fun y hy => by simpa using hKt c hy))
  refine ⟨∑ c : I, |C₂ c| * C₁ c,
    Finset.sum_nonneg fun c _ => mul_nonneg (abs_nonneg _) (hC₁ c), fun s => ?_⟩
  set F := fun x => ‖(formCharts g o).coord x x (s.1 x)‖ ^ 4 with hF
  have hFc : Continuous F := continuous_norm_coord_pow_four s
  have hsum : ∫ x, F x ∂Riemannian.volumeMeasure g =
      ∑ c : I, ∫ x, ρ c x * F x ∂Riemannian.volumeMeasure g := by
    rw [← integral_finsetSum _ fun (c : I) _ => Riemannian.Global.integrable_of_continuous g
      (f := fun x => ρ c x * F x) ((ρ c).contMDiff.continuous.mul hFc)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h1 : ∑ c : I, ρ c x = 1 := (Finset.sum_coe_sort I fun c => ρ c x).trans
      (DiracSystem.SectionCharts.sum_chartPartition x)
    show F x = ∑ c : I, ρ c x * F x
    rw [← Finset.sum_mul, h1, one_mul]
  rw [hsum, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  have hcs : tsupport (ρ c) ⊆ (chartAt (EuclideanSpace ℝ (Fin 4)) (c : M)).source :=
    (chartPartition (𝓡 4) M).2 c
  calc ∫ x, ρ c x * F x ∂Riemannian.volumeMeasure g
      = ∫ x in tsupport (ρ c), ρ c x * F x ∂Riemannian.volumeMeasure g :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]).symm
    _ ≤ ∫ x in tsupport (ρ c), F x ∂Riemannian.volumeMeasure g :=
        setIntegral_mono_on ((Riemannian.Global.integrable_of_continuous g
          ((ρ c).contMDiff.continuous.mul hFc)).integrableOn)
          (Riemannian.Global.integrable_of_continuous g hFc).integrableOn
          (isClosed_tsupport _).measurableSet
          fun x _ => mul_le_of_le_one_left (by positivity) (ρ.le_one c x)
    _ = ∫ y in extChartAt (𝓡 4) (c : M) '' tsupport (ρ c),
          Riemannian.Coord.volDensity
            (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 4)) (c : M))) y *
            ‖(formCharts g o).reading c s.1 y‖ ^ 4 := by
        rw [Riemannian.Global.setIntegral_eq_of_isCompact g (chart_mem_atlas _ _)
          (isClosed_tsupport _).isCompact hcs hFc]
        refine setIntegral_congr_fun (hK c).measurableSet fun y hy => ?_
        rw [norm_reading_eq_norm_coord (c : M) s (hKt c hy)]
        rfl
    _ ≤ |C₂ c| * ∫ y in extChartAt (𝓡 4) (c : M) '' tsupport (ρ c),
          ‖(formCharts g o).reading c s.1 y‖ ^ 4 := by
        rw [← integral_const_mul]
        have hi : ContinuousOn (fun y => ‖(formCharts g o).reading c s.1 y‖ ^ 4)
            (extChartAt (𝓡 4) (c : M) '' tsupport (ρ c)) :=
          (((s.2.2 c).continuousOn.mono (hKt c))).norm.pow 4
        refine setIntegral_mono_on ?_ ((hi.integrableOn_compact (hK c)).const_mul _)
          (hK c).measurableSet fun y hy => ?_
        · exact ((((Riemannian.Coord.contDiffOn_volDensity (Riemannian.isMetricOn_chartMetric g
            (chart_mem_atlas _ (c : M)))).continuousOn).mono
              (fun y hy => by simpa using hKt c hy)).mul hi).integrableOn_compact (hK c)
        · exact mul_le_mul_of_nonneg_right
            (((le_abs_self _).trans (hC₂ c y hy)).trans (le_abs_self _)) (by positivity)
    _ ≤ |C₂ c| * (C₁ c * (‖s‖ ^ 2 + ‖totalOperator g o s‖ ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (hgraph c s) (abs_nonneg _)
    _ = |C₂ c| * C₁ c * _ := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, mul_assoc]
        rfl

variable (g o) in
/-- **On coexact one-forms the norm of `L²` of `d⁺` bounds the norm of `L⁴` of the coordinates
on every compact subset of the image of a chart.** -/
theorem exists_eLpNorm_formInChartB_le (x₀ : M) {K : Set (EuclideanSpace ℝ (Fin 4))}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 4) x₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ coexactOneForms g o, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (b : ∀ x, Basis ι ℝ (TangentSpace (𝓡 4) x)),
      (∀ x k l, g.inner x (b x k) (b x l) = if k = l then 1 else 0) →
        eLpNorm (K.indicator (formInChartB (𝓡 4) x₀ a)) 4 volume ≤
          ENNReal.ofReal (C * √(∫ x, ∑ k, ∑ l,
            selfDualPart g o (extDeriv (𝓡 4) a) x ![b x k, b x l] ^ 2
              ∂Riemannian.volumeMeasure g)) := by
  obtain ⟨C₁, hC₁, hfour⟩ := exists_integral_norm_coord_pow_four_le (g := g) (o := o)
  obtain ⟨C₂, hC₂, hgraph⟩ := exists_formInner_le_selfDualPart (g := g) (o := o)
  obtain ⟨C₃, hC₃, hread⟩ := exists_setIntegral_reading_pow_four_le (g := g) (o := o) x₀ hK hKt
  -- the component of degree one of the coordinates from the reading
  let R : FormCoeff.Coeff 4 →L[ℝ] EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u => FormCoeff.forms (FormCoeff.ofCoeff u) 1
        map_add' := fun u v => by simp [map_add]
        map_smul' := fun r v => by simp [map_smul] }
  set Q := fun z => R.comp (FormCoeff.pull (positiveFrameInChart g o x₀ z).inverse) with hQ
  have hQc : ContinuousOn Q K := by
    refine ((contDiffOn_const (c := R)).clm_comp (FormCoeff.contDiff_pull.comp_contDiffOn
      (f := fun z => (positiveFrameInChart g o x₀ z).inverse) fun z hz => ?_)).continuousOn.mono hKt
    exact (isInvertible_positiveFrameInChart hz).contDiffAt_map_inverse.comp_contDiffWithinAt z
      (contDiffOn_positiveFrameInChart x₀ z hz)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hQc
  set A := |B| ^ 4 * (C₃ * (C₁ * (C₂ / 2) ^ 2)) with hA
  refine ⟨A ^ (1 / 4 : ℝ), by positivity, fun a ha ι _ _ b hb => ?_⟩
  have has := isSmoothForm_of_mem_coexactOneForms ha
  have hps : IsSmoothForm (𝓡 4) (selfDualPart g o (extDeriv (𝓡 4) a)) := has.extDeriv.selfDualPart
  -- the integral of the squares is twice the inner product of forms
  set D := ∫ x, ∑ k, ∑ l, selfDualPart g o (extDeriv (𝓡 4) a) x ![b x k, b x l] ^ 2
    ∂Riemannian.volumeMeasure g with hD
  have hD2 : D = 2 * formInner g o (selfDualPart g o (extDeriv (𝓡 4) a))
      (selfDualPart g o (extDeriv (𝓡 4) a)) := by
    refine Eq.trans ?_ (congrArg (2 * ·) (sectionInner_formCharts_eq_integral
      (formSection g o _ hps) (formSection g o _ hps)).symm)
    rw [hD, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => sum_sq_pair_eq
      (isPosOrthoFrame_positiveFrameMap (mem_extChartAt_source x)) _ (b x) (hb x))
  have hD0 : 0 ≤ D := integral_nonneg fun x =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  -- the fourth powers on the compact set
  have hcoord : ∀ z ∈ K, formInChartB (𝓡 4) x₀ a z =
      Q z ((formCharts g o).reading x₀ (formSection g o a has).1 z) := fun z hz => by
    simp only [hQ, ContinuousLinearMap.comp_apply, ← chartCoeff_eq x₀ _ (hKt hz)]
    refine Eq.trans ?_ (congrFun (FormCoeff.forms_ofCoeff fun q =>
      formInChartB (𝓡 4) x₀ (fun x => (formSection g o a has).1 x q) z) 1).symm
    exact congrArg (fun η => formInChartB (𝓡 4) x₀ η z) (formSingle_same 1 a).symm
  have hcont : ContinuousOn (formInChartB (𝓡 4) x₀ a) K := (has x₀).continuousOn.mono hKt
  have hint : ∫ z in K, ‖formInChartB (𝓡 4) x₀ a z‖ ^ 4 ≤ A * D ^ 2 := by
    have hT := totalOperator_formSection_of_codiff_eq_zero has
      (codiff_eq_zero_of_mem_coexactOneForms ha)
    have h4 := hfour (formSection g o a has)
    rw [hT] at h4
    have hG : formInner g o a a + formInner g o (extDeriv (𝓡 4) a) (extDeriv (𝓡 4) a) ≤
        C₂ / 2 * D := (hgraph a ha).trans_eq (by rw [hD2]; ring)
    have hG0 : 0 ≤ formInner g o a a + formInner g o (extDeriv (𝓡 4) a) (extDeriv (𝓡 4) a) := by
      let _ := (formCharts g o).normedAddCommGroup volume
      let _ := (formCharts g o).innerProductSpace volume
      exact add_nonneg (real_inner_self_nonneg (x := formSection g o a has))
        (real_inner_self_nonneg (x := formSection g o _ has.extDeriv))
    calc ∫ z in K, ‖formInChartB (𝓡 4) x₀ a z‖ ^ 4
        ≤ ∫ z in K, |B| ^ 4 * ‖(formCharts g o).reading x₀ (formSection g o a has).1 z‖ ^ 4 := by
          refine setIntegral_mono_on ((hcont.norm.pow 4).integrableOn_compact hK)
            ((((((formSection g o a has).2.2 x₀).continuousOn.mono hKt).norm.pow 4
              ).integrableOn_compact hK).const_mul _) hK.measurableSet fun z hz => ?_
          rw [hcoord z hz, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (((Q z).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right ((hB z hz).trans (le_abs_self B)) (norm_nonneg _))) 4
      _ = |B| ^ 4 * ∫ z in K, ‖(formCharts g o).reading x₀ (formSection g o a has).1 z‖ ^ 4 :=
          integral_const_mul _ _
      _ ≤ |B| ^ 4 * (C₃ * (C₁ * (C₂ / 2 * D) ^ 2)) :=
          mul_le_mul_of_nonneg_left ((hread _).trans (mul_le_mul_of_nonneg_left (h4.trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 hG 2) hC₁)) hC₃)) (by positivity)
      _ = A * D ^ 2 := by rw [hA]; ring
  -- pass to the norm of `L⁴`
  have : IsFiniteMeasure (volume.restrict K : Measure (EuclideanSpace ℝ (Fin 4))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn hcont
  have hmem : MemLp (formInChartB (𝓡 4) x₀ a) 4 (volume.restrict K) :=
    MemLp.of_bound (hcont.aestronglyMeasurable hK.measurableSet) B'
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hB'))
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet,
    hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  norm_num
  rw [Real.sqrt_eq_rpow]
  have hA0 : 0 ≤ A := by positivity
  calc (∫ z in K, ‖formInChartB (𝓡 4) x₀ a z‖ ^ 4) ^ (1 / 4 : ℝ)
      ≤ (A * D ^ 2) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun z => by positivity) hint (by norm_num)
    _ = A ^ (1 / 4 : ℝ) * D ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow hA0 (sq_nonneg D), ← Real.rpow_natCast D 2, ← Real.rpow_mul hD0]
        norm_num

end Manifold

end
