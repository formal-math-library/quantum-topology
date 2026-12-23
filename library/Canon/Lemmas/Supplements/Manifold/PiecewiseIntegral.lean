/-
The integral of a form of top degree through parametrizations of disjoint pieces.
-/
import Canon.Lemmas.Manifold.Integral.Parametrization
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Manifold.Integral

/-!
# Integrals over disjoint pieces

A compact manifold is cut into finitely many disjoint pieces, up to a null set, and each piece has a
parametrization.  The integral of a form of top degree is the sum of the integrals of its
pull-backs.  The form need not be continuous: it is enough that the pull-backs are integrable.

## Main results

* `Supplements.integral_eq_sum_of_disjoint`: this formula.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function Manifold

noncomputable section

namespace Supplements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {κ : Type*} [Fintype κ] {g : κ → E → M} {U : κ → Set E}

/-- The sum of the chart integrals of a density is the sum of its integrals over disjoint pieces. -/
theorem finsum_chartIntegral_eq_sum_of_disjoint [CompactSpace M] (μ : Measure E)
    [μ.IsAddHaarMeasure] {D : M → F} {ι : Type*} (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source)
    (hU : ∀ j, MeasurableSet (U j))
    (hg : ∀ j, ∀ z ∈ U j, MDifferentiableAt 𝓘(ℝ, E) I (g j) z) (hinj : ∀ j, InjOn (g j) (U j))
    (hdisj : Pairwise fun i j => Disjoint (g i '' U i) (g j '' U j))
    (hnull : ∀ x : M, μ {y | y ∈ (extChartAt I x).target ∧
      ∀ j, (extChartAt I x).symm y ∉ g j '' U j} = 0)
    (hint : ∀ j, IntegrableOn
      (fun z => |(mfderiv 𝓘(ℝ, E) I (g j) z : E →L[ℝ] E).det| • D (g j z)) (U j) μ) :
    ∑ᶠ i, chartIntegral I μ D (c i) (ρ i) =
      ∑ j, ∫ z in U j, |(mfderiv 𝓘(ℝ, E) I (g j) z : E →L[ℝ] E).det| • D (g j z) ∂μ := by
  classical
  have hfin : {i | (support (ρ i)).Nonempty}.Finite := ρ.locallyFinite.finite_nonempty_of_compact
  have hout : ∀ i ∉ hfin.toFinset, ∀ x, ρ i x = 0 := fun i hi x => by
    by_contra h
    exact hi (hfin.mem_toFinset.2 ⟨x, h⟩)
  have hcont : ∀ j, ContinuousOn (g j) (U j) := fun j z hz =>
    (hg j z hz).continuousAt.continuousWithinAt
  have hmeas := fun i j => measurableSet_inter_preimage_source I (hU j) (hcont j) (c i)
  -- the part of a weight on a piece
  let G : ι → κ → E → F := fun i j z =>
    ρ i (g j z) • |(mfderiv 𝓘(ℝ, E) I (g j) z : E →L[ℝ] E).det| • D (g j z)
  have hG : ∀ i j, IntegrableOn (G i j) (U j) μ := fun i j => by
    refine (hint j).bdd_smul 1
      (((ρ i).continuous.comp_continuousOn (hcont j)).aestronglyMeasurable (hU j))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg i _)]
    exact ρ.le_one i _
  have hG0 : ∀ i j, ∀ z ∈ U j \ (U j ∩ g j ⁻¹' (extChartAt I (c i)).source), G i j z = 0 := by
    intro i j z hz
    have : ρ i (g j z) = 0 := by
      by_contra h
      exact hz.2 ⟨hz.1, hρ i (subset_tsupport _ h)⟩
    simp only [G, this, zero_smul]
  have hpull : ∀ i j, ∀ z ∈ U j ∩ g j ⁻¹' (extChartAt I (c i)).source, _ = G i j z :=
    fun i j z hz => (abs_det_smul_chart_integrand I D (c i) (ρ i) hz.2).trans (mul_smul _ _ _)
  have hpiece : ∀ i, chartIntegral I μ D (c i) (ρ i) = ∑ j, ∫ z in U j, G i j z ∂μ := by
    intro i
    let T : κ → Set E := fun j =>
      (extChartAt I (c i)).target ∩ (extChartAt I (c i)).symm ⁻¹' (g j '' U j)
    have hae : (extChartAt I (c i)).target =ᵐ[μ] (⋃ j, T j : Set E) := by
      refine ae_eq_set.2 ⟨measure_mono_null (fun y hy => ?_) (hnull (c i)), ?_⟩
      · exact ⟨hy.1, fun j hj => hy.2 (mem_iUnion.2 ⟨j, hy.1, hj⟩)⟩
      · rw [sdiff_eq_empty.2 (iUnion_subset fun j => inter_subset_left)]
        exact measure_empty
    have hT : ∀ j, MeasurableSet (T j) := fun j => by
      rw [show T j = _ from (image_extChartAt_comp I (c i)).symm]
      exact measurable_image_of_fderivWithin (hmeas i j)
        (fun z hz => (hasFDerivAt_extChartAt_comp I (hg j z hz.1) hz.2).hasFDerivWithinAt)
        fun z hz z' hz' h => hinj j hz.1 hz'.1 ((extChartAt I (c i)).injOn hz.2 hz'.2 h)
    have hTint : ∀ j, IntegrableOn (fun y => (ρ i ((extChartAt I (c i)).symm y) *
        chartJac I (c i) ((extChartAt I (c i)).symm y)) • D ((extChartAt I (c i)).symm y))
        (T j) μ := fun j =>
      (integrableOn_chart_iff_parametrization I μ (c i) (hU j) (hg j) (hinj j) _).2
        (((hG i j).mono_set inter_subset_left).congr_fun (fun z hz => (hpull i j z hz).symm)
          (hmeas i j))
    rw [chartIntegral, setIntegral_congr_set hae, integral_iUnion_fintype hT ?_ hTint]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [setIntegral_chart_eq_parametrization I μ (c i) (hU j) (hg j) (hinj j),
        setIntegral_congr_fun (hmeas i j) (hpull i j)]
      exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hU j) inter_subset_left
        (hG0 i j)).symm
    · exact fun j j' h => (hdisj h).preimage _ |>.mono inter_subset_right inter_subset_right
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun i hi => by
    by_contra h
    exact hi (chartIntegral_eq_zero I μ D (c i) (ρ i) fun x => Or.inl (hout i h x)),
    Finset.sum_congr rfl fun i _ => hpiece i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_finsetSum _ fun i _ => hG i j]
  refine setIntegral_congr_fun (hU j) fun z _ => ?_
  show ∑ i ∈ hfin.toFinset, ρ i (g j z) • _ = _
  rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset _ fun i hi => by
    by_contra h
    exact hi (hout i h _), ρ.sum_eq_one (mem_univ _), one_smul]

/-- **The integral of a form of top degree over disjoint pieces** is the sum of the integrals of its
pull-backs. -/
theorem integral_eq_sum_of_disjoint [T2Space M] [CompactSpace M] (o : Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) (hU : ∀ j, MeasurableSet (U j))
    (hg : ∀ j, ∀ z ∈ U j, MDifferentiableAt 𝓘(ℝ, E) I (g j) z) (hinj : ∀ j, InjOn (g j) (U j))
    (hdisj : Pairwise fun i j => Disjoint (g i '' U i) (g j '' U j))
    (hnull : ∀ x : M, b.addHaar {y | y ∈ (extChartAt I x).target ∧
      ∀ j, (extChartAt I x).symm y ∉ g j '' U j} = 0)
    (hint : ∀ j, IntegrableOn (fun z =>
      frameSign (o.toFun (g j z)) (fun i => mfderiv 𝓘(ℝ, E) I (g j) z (b i)) •
        α (g j z) (fun i => mfderiv 𝓘(ℝ, E) I (g j) z (b (Fin.cast h i)))) (U j) b.addHaar) :
    Manifold.integral I o α = ∑ j, ∫ z in U j,
      frameSign (o.toFun (g j z)) (fun i => mfderiv 𝓘(ℝ, E) I (g j) z (b i)) •
        α (g j z) (fun i => mfderiv 𝓘(ℝ, E) I (g j) z (b (Fin.cast h i))) ∂b.addHaar := by
  have hD : ∀ j z, frameSign (o.toFun (g j z)) (fun i => mfderiv 𝓘(ℝ, E) I (g j) z (b i)) •
      α (g j z) (fun i => mfderiv 𝓘(ℝ, E) I (g j) z (b (Fin.cast h i))) =
        |(mfderiv 𝓘(ℝ, E) I (g j) z : E →L[ℝ] E).det| • formDensity I o α h b (g j z) := fun j z =>
    frameSign_smul_apply_comp I o α h b (g j z)
      ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I (g j) z) : E →ₗ[ℝ] E)
  simp only [hD] at hint ⊢
  rw [← finsum_chartIntegral_eq_sum_of_disjoint I b.addHaar _ id (chartPartition_isSubordinate I) hU
    hg hinj hdisj hnull hint, ← chartSum_eq_finsum_chartIntegral,
    ← chartSum_basis I o α h b (finBasis ℝ E), Manifold.integral, dif_pos h]
  rfl

end Supplements
