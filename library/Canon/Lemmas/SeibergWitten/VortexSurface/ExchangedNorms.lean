/-
The size of variations that are exchanged between two three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Transfer
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms

/-!
# The size of exchanged variations

Variations over one three-manifold are variations in the cores of another one, where they are mixed
by an orthogonal matrix. They do not become larger.

## Main results

* `SeibergWitten.VortexSurface.HasCommonCores.isTestField_smul_mixedField`: they are smooth.
* `SeibergWitten.VortexSurface.HasCommonCores.pathMean_le_mul`: their size.
-/

open Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface.HasCommonCores

variable {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y}
  [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y']
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {u' : (y : Y') → TangentSpace (𝓡 3) y}
  {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι] {v : ℝ → Y → Fin 3 → ℝ}
  {v' : ℝ → Y' → Fin 3 → ℝ} {B : Matrix ι ι ℝ} {H : ι → OpenPartialHomeomorph X Y}
  {H' : ι → OpenPartialHomeomorph X Y'} {c d : Y → ℝ} {c' d' : Y' → ℝ}
  (h : HasCommonCores he he' u u' v v' B H H' c d c' d')

include h

/-- Products with functions that vanish outside the cores. -/
theorem isTestField_smul_mixedField [T2Space Y] [CompactSpace Y] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {V' : ℝ → Y' → W} (hV' : IsTestField univ V') {χ : Y → ℝ}
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) (hs : tsupport χ ⊆ ⋃ i, (H i).target) :
    IsTestField univ fun t y => χ y • mixedField B H H' V' t y := by
  refine ⟨fun p => ?_, .intro ((hV'.2.1.isCompact.image continuous_fst).prod isCompact_univ)
    fun p hp => ?_, subset_univ _⟩
  · by_cases hp : p.2 ∈ tsupport χ
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hp)
      exact (hχ.comp contMDiff_snd).contMDiffAt.smul (h.contMDiffAt_mixedField hV'.1 p.1 hi)
    · refine (contMDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.1 hp)] with q hq
      rw [hq, Pi.zero_apply, zero_smul]
  · have h1 (y : Y') : V' p.1 y = 0 := by
      by_contra h2
      exact hp ⟨⟨(p.1, y), subset_tsupport _ h2, rfl⟩, mem_univ _⟩
    simp [mixedField, h1]

variable [CompactSpace Y] [CompactSpace Y'] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace Y'] [BorelSpace Y']

/-- Exchanged functions are not larger in the mean square. -/
private theorem integral_le {F : Y' → SpinorPair} (hF : Continuous F) :
    ∫ y, ‖mixedField B H H' (fun _ => F) 0 y‖ ^ 2 ∂(frameVolume e) ≤
      ∫ z, ‖F z‖ ^ 2 ∂(frameVolume e') := by
  have := isFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he'
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Y')).exists_bound_of_continuousOn hF.continuousOn
  have hC' (z z' : Y') : ‖⟪F z, F z'⟫‖ ≤ C * C :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (hC _ (mem_univ _)) (hC _ (mem_univ _))
      (norm_nonneg _) ((norm_nonneg _).trans (hC z (mem_univ _))))
  let I (k l : ι) := ∫ z, (H' k).target.indicator (fun z => ⟪F z, F (H' l ((H' k).symm z))⟫) z
    ∂(frameVolume e')
  let T (i k l : ι) : Y → ℝ := (H i).target.indicator fun y =>
    B i k * B i l * ⟪F (H' k ((H i).symm y)), F (H' l ((H i).symm y))⟫
  have hT (i k l : ι) : Integrable (T i k l) (frameVolume e) ∧
      ∫ y, T i k l y ∂(frameVolume e) = B i k * B i l * I k l := by
    by_cases hkl : B i k * B i l = 0
    · have h1 : T i k l = 0 := funext fun y => by
        simp only [T, hkl, zero_mul, indicator_zero, Pi.zero_apply]
      rw [h1, hkl, zero_mul]
      exact ⟨integrable_zero _ _ _, by simp⟩
    obtain ⟨hk, hl⟩ := mul_ne_zero_iff.1 hkl
    have s1 := h.source_trans hk
    have s2 : ((H i).symm.trans (H' k)).target = (H' k).target := by
      rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, ← h.source_eq hk]
      exact inter_eq_left.2 fun y hy => (H' k).map_target hy
    have hs : (H' l).source = (H' k).source := (h.source_eq hl).trans (h.source_eq hk).symm
    have hc {k : ι} (hk : B i k ≠ 0) :
        ContinuousOn (fun y => F (H' k ((H i).symm y))) (H i).target :=
      hF.comp_continuousOn ((H' k).continuousOn.comp (H i).symm.continuousOn fun y hy => by
        rw [h.source_eq hk]
        exact (H i).map_target hy)
    have h1 : AEStronglyMeasurable ((H' k).target.indicator
        fun z => ⟪F z, F (H' l ((H' k).symm z))⟫) (frameVolume e') := by
      refine (aestronglyMeasurable_indicator_iff (H' k).open_target.measurableSet).2
        ((hF.continuousOn.inner (hF.comp_continuousOn ((H' l).continuousOn.comp
          (H' k).symm.continuousOn fun z hz => ?_))).aestronglyMeasurable
            (H' k).open_target.measurableSet)
      rw [hs]
      exact (H' k).map_target hz
    have h2 : AEStronglyMeasurable (T i k l) (frameVolume e) :=
      (aestronglyMeasurable_indicator_iff (H i).open_target.measurableSet).2
        ((continuousOn_const.mul ((hc hk).inner (hc hl))).aestronglyMeasurable
          (H i).open_target.measurableSet)
    refine ⟨.of_bound h2 (|B i k * B i l| * (C * C)) (.of_forall fun y => ?_), ?_⟩
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [norm_mul, Real.norm_eq_abs]
      gcongr
      exact hC' _ _
    · have h3 := integral_eq_of_isFrameIdentification (h.isFrameIdentification hk)
        (F' := (H i).target.indicator fun y => ⟪F (H' k ((H i).symm y)), F (H' l ((H i).symm y))⟫)
        h1 (fun z hz => indicator_of_notMem (s2 ▸ hz) _)
        (fun y hy => indicator_of_notMem (s1 ▸ hy) _) fun y hy => by
          rw [s1] at hy
          have h4 : (H i).symm y ∈ (H' k).source := h.source_eq hk ▸ (H i).map_target hy
          rw [indicator_of_mem hy]
          change _ = (H' k).target.indicator _ (H' k ((H i).symm y))
          rw [indicator_of_mem ((H' k).map_source h4), (H' k).left_inv h4]
      change _ = I k l at h3
      rw [← h3, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => indicator_const_mul _ _ _ _)
  have h1 (y : Y) : ‖mixedField B H H' (fun _ => F) 0 y‖ ^ 2 = ∑ i, ∑ k, ∑ l, T i k l y := by
    by_cases hy : ∃ i, y ∈ (H i).target
    · obtain ⟨i, hy⟩ := hy
      have h2 : ∑ i, ∑ k, ∑ l, T i k l y = ∑ k, ∑ l, T i k l y :=
        Finset.sum_eq_single i (fun j _ hj => by
          simp only [T, indicator_of_notMem (disjoint_left.1 (h.disjoint hj.symm) hy),
            Finset.sum_const_zero]) (by simp)
      rw [h2, mixedField_of_mem h.disjoint _ _ hy, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
      change _ = (H i).target.indicator _ y
      rw [indicator_of_mem hy]
    · have h2 := not_exists.1 hy
      rw [mixedField_of_notMem _ _ h2]
      simp [T, h2]
  have h2 (k l : ι) : ∑ i, B i k * B i l = (1 : Matrix ι ι ℝ) k l := by
    rw [← mul_eq_one_comm.1 h.mul_transpose, Matrix.mul_apply]
    rfl
  have h3 (k : ι) : I k k = ∫ z in (H' k).target, ‖F z‖ ^ 2 ∂(frameVolume e') := by
    rw [← integral_indicator (H' k).open_target.measurableSet]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ (H' k).target
    · simp only [indicator_of_mem hz, (H' k).right_inv hz, real_inner_self_eq_norm_sq]
    · simp only [indicator_of_notMem hz]
  have h4 : Integrable (fun z => ‖F z‖ ^ 2) (frameVolume e') :=
    (hF.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => (hT i k l).1]
  simp only [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hT _ k l).1,
    integral_finsetSum _ fun l _ => (hT _ _ l).1, (hT _ _ _).2]
  calc ∑ i, ∑ k, ∑ l, B i k * B i l * I k l = ∑ k, ∑ l, (∑ i, B i k * B i l) * I k l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = ∑ k, ∫ z in (H' k).target, ‖F z‖ ^ 2 ∂(frameVolume e') := by
        simp only [h2, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, h3]
    _ = ∫ z in ⋃ k, (H' k).target, ‖F z‖ ^ 2 ∂(frameVolume e') :=
        (integral_iUnion_fintype (fun k => (H' k).open_target.measurableSet) h.disjoint'
          fun k => h4.integrableOn).symm
    _ ≤ _ := setIntegral_le_integral h4 (.of_forall fun z => sq_nonneg _)

/-- **Exchanged variations are not larger** than those of the second copy. -/
theorem pathMean_le_mul {V' : ℝ → Y' → SpinorPair} (hV' : IsCompactPath V') {E : Type*}
    [NormedAddCommGroup E] {F : ℝ → Y → E} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ t y, ‖F t y‖ ≤ C * ‖mixedField B H H' V' t y‖) :
    pathMean e F ≤ C * pathMean e' V' := by
  have := isFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he'
  let W (p : ℝ × Y) := mixedField B H H' V' p.1 p.2
  have h1 : Integrable (fun p => ‖W p‖ ^ 2) (volume.prod (frameVolume e)) := by
    obtain ⟨D, hD⟩ := hV'.1.bounded_above_of_compact_support hV'.2
    let K := Prod.fst '' tsupport fun p : ℝ × Y' => V' p.1 p.2
    have hK : IsCompact K := hV'.2.isCompact.image continuous_fst
    have h1 : AEStronglyMeasurable W (volume.prod (frameVolume e)) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      have h2 : ContinuousOn (fun p : ℝ × Y => ∑ k, B i k • V' p.1 (H' k ((H i).symm p.2)))
          (univ ×ˢ (H i).target) := by
        refine continuousOn_finsetSum _ fun k _ => ?_
        by_cases hB : B i k = 0
        · simp only [hB, zero_smul]
          exact continuousOn_const
        · have h3 : ContinuousOn (fun p : ℝ × Y => H' k ((H i).symm p.2))
              (univ ×ˢ (H i).target) :=
            ((H' k).continuousOn.comp (H i).symm.continuousOn fun y hy => by
              rw [h.source_eq hB]
              exact (H i).map_target hy).comp continuousOn_snd fun p hp => hp.2
          exact (hV'.1.comp_continuousOn (continuousOn_fst.prodMk h3)).const_smul (B i k)
      refine ((aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod
        (H i).open_target.measurableSet)).2 (h2.aestronglyMeasurable
          (MeasurableSet.univ.prod (H i).open_target.measurableSet))).congr
            (.of_forall fun p => ?_)
      change _ = (H i).target.indicator _ p.2
      by_cases hp : p.2 ∈ (H i).target
      · rw [indicator_of_mem hp, indicator_of_mem (by exact ⟨mem_univ _, hp⟩)]
      · rw [indicator_of_notMem hp, indicator_of_notMem fun h => hp h.2]
    refine Integrable.mono' (g := (K ×ˢ univ).indicator fun _ => (∑ i, ∑ k, |B i k| * D) ^ 2)
      ((integrable_indicator_iff (hK.measurableSet.prod .univ)).2 (integrableOn_const ?_))
        (h1.norm.pow 2) (.of_forall fun p => ?_)
    · rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top hK.measure_lt_top (measure_lt_top _ _)).ne
    · rw [norm_pow, norm_norm]
      by_cases hp : p.1 ∈ K
      · rw [indicator_of_mem (by exact ⟨hp, mem_univ _⟩)]
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_indicator_le_norm_self _ _).trans ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ => ?_)))
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact hD (p.1, _)
      · have h2 (y : Y') : V' p.1 y = 0 := by
          by_contra h2
          exact hp ⟨(p.1, y), subset_tsupport _ h2, rfl⟩
        have h3 : W p = 0 := by simp [W, mixedField, h2]
        rw [h3, norm_zero, zero_pow two_ne_zero]
        exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  have h2 : Integrable (fun p : ℝ × Y' => ‖V' p.1 p.2‖ ^ 2) (volume.prod (frameVolume e')) :=
    (hV'.memLp he' 2).integrable_norm_pow two_ne_zero
  have h3 : ∫ p, ‖W p‖ ^ 2 ∂(volume.prod (frameVolume e)) ≤
      ∫ p : ℝ × Y', ‖V' p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e')) := by
    rw [integral_prod _ h1, integral_prod _ h2]
    exact integral_mono h1.integral_prod_left h2.integral_prod_left fun t =>
      h.integral_le (F := V' t) (hV'.1.comp (.prodMk_right t))
  rw [pathMean, pathMean, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
  refine Real.sqrt_le_sqrt ((integral_mono_of_nonneg (.of_forall fun p => by positivity)
    (h1.const_mul (C ^ 2)) (.of_forall fun p => ?_)).trans ?_)
  · exact (pow_le_pow_left₀ (norm_nonneg _) (hF p.1 p.2) 2).trans_eq (mul_pow _ _ _)
  · rw [integral_const_mul]
    gcongr

end SeibergWitten.VortexSurface.HasCommonCores
