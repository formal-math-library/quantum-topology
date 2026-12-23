/-
Series of chart integrals of differential forms of top degree.
-/
import Canon.Manifold.Integral
import Canon.Lemmas.Manifold.Integral.Series
import Canon.Lemmas.Manifold.Integral.ModelSpace

/-!
# Series of chart integrals of a differential form

The integral of a form of top degree is written as the series over the points `c` of the integrals
in the chart at `c`, weighted by a partition of unity, instead of the finite sum of
`Manifold.integral`.

* `Manifold.tsum_chart_eq_integral`: for a compact support it is `Manifold.integral`.
* `Manifold.tsum_chart_eq_tsum_chartIntegral`: it is the series of the density of the form.
* `Manifold.tsum_chart_modelSpace`: on a vector space, for an integrable form, with compact
  support or not, it is the Lebesgue integral.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section General

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- For a form which vanishes outside a compact set the series of chart integrals has finitely
many nonzero terms: it is the integral. -/
theorem tsum_chart_eq_integral (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (hc : IsCompact (closure {x | α x ≠ 0}))
    (h : k = finrank ℝ E) :
    ∑' c : M, ∫ y in (extChartAt I c).target,
      ((chartPartition I M).1 c ((extChartAt I c).symm y) *
          frameSign (o.toFun ((extChartAt I c).symm y))
            (chartFrame I c ((extChartAt I c).symm y))) •
        α ((extChartAt I c).symm y)
          (fun i => chartFrame I c ((extChartAt I c).symm y) (Fin.cast h i))
      ∂(finBasis ℝ E).addHaar = integral I o α := by
  unfold integral
  rw [dif_pos h]
  refine tsum_eq_finsum (Set.Finite.subset
    ((chartPartition I M).1.locallyFinite.finite_nonempty_inter_compact hc) fun c hc' => ?_)
  by_contra hne
  refine hc' (setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_)
  by_cases hα : α ((extChartAt I c).symm y) = 0
  · rw [hα]
    exact smul_zero _
  · have : (chartPartition I M).1 c ((extChartAt I c).symm y) = 0 := by
      by_contra hρ
      exact hne ⟨_, hρ, subset_closure hα⟩
    rw [this, zero_mul, zero_smul]

/-- The series of chart integrals of a form is that of the density of the form on any basis, with
the Lebesgue measure of this basis. -/
theorem tsum_chart_eq_tsum_chartIntegral (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) :
    ∑' c : M, ∫ y in (extChartAt I c).target,
      ((chartPartition I M).1 c ((extChartAt I c).symm y) *
          frameSign (o.toFun ((extChartAt I c).symm y))
            (chartFrame I c ((extChartAt I c).symm y))) •
        α ((extChartAt I c).symm y)
          (fun i => chartFrame I c ((extChartAt I c).symm y) (Fin.cast h i))
      ∂(finBasis ℝ E).addHaar =
      ∑' c : M, chartIntegral I b.addHaar (formDensity I o α h b) c
        ⇑((chartPartition I M).1 c) := by
  refine tsum_congr fun c => ?_
  rw [← chartIntegral_formDensity_basis I o α h b (finBasis ℝ E)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show (_ * _) • _ = (_ * _) • _
  rw [mul_smul, mul_smul, frameSign_smul_apply_chartFrame]

end General

/-- **Integration on a vector space.**  For a form of top degree on `E` with integrable
coefficient on a basis `b`, with compact support or not, the series of chart integrals is the
integral of this coefficient with the sign of `b`, for the Lebesgue measure of `b`. -/
theorem tsum_chart_modelSpace (o : Orientation 𝓘(ℝ, E) E) {k : ℕ} {α : E → E [⋀^Fin k]→L[ℝ] F}
    (h : k = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (hint : Integrable (fun z => frameSign (o.toFun z) b • α z (fun i => b (Fin.cast h i)))
      b.addHaar) :
    ∑' c : E, ∫ y in (extChartAt 𝓘(ℝ, E) c).target,
      ((chartPartition 𝓘(ℝ, E) E).1 c ((extChartAt 𝓘(ℝ, E) c).symm y) *
          frameSign (o.toFun ((extChartAt 𝓘(ℝ, E) c).symm y))
            (chartFrame 𝓘(ℝ, E) c ((extChartAt 𝓘(ℝ, E) c).symm y))) •
        α ((extChartAt 𝓘(ℝ, E) c).symm y)
          (fun i => chartFrame 𝓘(ℝ, E) c ((extChartAt 𝓘(ℝ, E) c).symm y) (Fin.cast h i))
      ∂(finBasis ℝ E).addHaar =
      ∫ z, frameSign (o.toFun z) b • α z (fun i => b (Fin.cast h i)) ∂b.addHaar := by
  refine (tsum_chart_eq_tsum_chartIntegral 𝓘(ℝ, E) o α h b).trans ?_
  set ρ := (chartPartition 𝓘(ℝ, E) E).1.toPartitionOfUnity
  set t : Set E := {c | (support (ρ c)).Nonempty}
  have : Countable t := (countable_support_partition ρ).to_subtype
  have hterm : ∀ c : E, chartIntegral 𝓘(ℝ, E) b.addHaar (formDensity 𝓘(ℝ, E) o α h b) c ⇑(ρ c) =
      ∫ z, ρ c z • (frameSign (o.toFun z) b • α z (fun i => b (Fin.cast h i))) ∂b.addHaar := by
    intro c
    unfold chartIntegral
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq, Measure.restrict_univ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hj : chartJac 𝓘(ℝ, E) c z = 1 := by
      rw [chartJac, tangentCoordChange_modelSpace_eq_id]
      simp [ContinuousLinearMap.det]
    show (ρ c z * chartJac 𝓘(ℝ, E) c z) • _ = _
    rw [hj, mul_one]
    rfl
  refine (tsum_congr hterm).trans ?_
  have hsupp : support (fun c => ∫ z, ρ c z •
      (frameSign (o.toFun z) b • α z (fun i => b (Fin.cast h i))) ∂b.addHaar) ⊆ t := fun c hc => by
    by_contra hne
    refine hc (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_))
    have : ρ c z = 0 := by
      by_contra hz
      exact hne ⟨z, hz⟩
    simp [this]
  refine HasSum.tsum_eq ((hasSum_subtype_iff_of_support_subset hsupp).1 ?_)
  exact hasSum_integral_smul_of_sum_eq_one
    (fun i => (ρ i.1).continuous.aestronglyMeasurable) (fun i z => ρ.nonneg i.1 z)
    (Filter.Eventually.of_forall fun z => (hasSum_subtype_iff_of_support_subset
      (show (support fun c => ρ c z) ⊆ t from fun c hc => ⟨z, hc⟩)).2 (hasSum_partition ρ z))
    hint

end Manifold
