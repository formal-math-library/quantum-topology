/-
Top forms of positive integral on a manifold with boundary.
-/
import Canon.Lemmas.Manifold.Integral.Positive

/-!
# Positive integrals on a manifold with boundary

The integral of a continuous top form with non-negative density is positive, unless the density
vanishes.  `Manifold.eq_zero_of_formDensity_nonneg` says so for a manifold without boundary.  Here
the manifold may have a boundary: the target of a chart is in the closure of its interior, so a
continuous function on it that vanishes almost everywhere is zero.

## Main results

* `StatementNotions.CurveArea.integral_pos`: the integral is positive.
-/

open Function MeasureTheory Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.CurveArea

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] (o : Manifold.Orientation I M) {k : ℕ}
  {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}

/-- **A continuous top form with non-negative density that is not zero has positive integral**, also
on a manifold with boundary. -/
theorem integral_pos (h : k = finrank ℝ E) (hc : Manifold.ContinuousInCharts I α)
    (hnn : ∀ x, 0 ≤ Manifold.formDensity I o α h (finBasis ℝ E) x) {p : M}
    (hp : Manifold.formDensity I o α h (finBasis ℝ E) p ≠ 0) : 0 < Manifold.integral I o α := by
  classical
  set μ := (finBasis ℝ E).addHaar
  set D := Manifold.formDensity I o α h (finBasis ℝ E)
  have hD : Manifold.IsContinuousDensity I D :=
    Manifold.isContinuousDensity_formDensity I o hc h _
  have hDc : HasCompactSupport D :=
    Manifold.hasCompactSupport_formDensity I o isClosed_closure.isCompact h _
  set ρ := (Manifold.chartPartition I M).1
  have hρ : ∀ c, tsupport (ρ c) ⊆ (extChartAt I c).source :=
    Manifold.chartPartition_isSubordinate I
  let G : M → E → ℝ := fun c y => (ρ c ((extChartAt I c).symm y) *
    Manifold.chartJac I c ((extChartAt I c).symm y)) • D ((extChartAt I c).symm y)
  have hG : ∀ c y, 0 ≤ G c y := fun c y =>
    mul_nonneg (mul_nonneg (ρ.nonneg c _) (abs_nonneg _)) (hnn _)
  have hterm : ∀ c, 0 ≤ Manifold.chartIntegral I μ D c (ρ c) := fun c =>
    integral_nonneg (hG c)
  have hfin : (support fun c => Manifold.chartIntegral I μ D c (ρ c)).Finite := by
    refine (ρ.locallyFinite.finite_nonempty_inter_compact hDc).subset fun c hne => ?_
    by_contra hcon
    refine hne (Manifold.chartIntegral_eq_zero I _ D c _ fun x => ?_)
    by_contra! hx
    exact hcon ⟨x, hx.1, subset_tsupport D hx.2⟩
  obtain ⟨c, hcp⟩ : ∃ c, ρ c p ≠ 0 := by
    by_contra! hall
    exact one_ne_zero ((ρ.sum_eq_one (mem_univ p)).symm.trans
      (finsum_eq_zero_of_forall_eq_zero hall))
  have hpc : p ∈ (extChartAt I c).source := hρ c (subset_tsupport _ hcp)
  have hsum : Manifold.integral I o α = ∑ᶠ c, Manifold.chartIntegral I μ D c (ρ c) := by
    rw [Manifold.integral, dif_pos h]
    exact Manifold.chartSum_eq_finsum_chartIntegral I o α h _ μ _ id
  rw [hsum]
  refine lt_of_lt_of_le (lt_of_le_of_ne (hterm c) fun h0 => ?_) (single_le_finsum c hfin hterm)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall (hG c))
    (Manifold.integrableOn_chart I μ hDc hD c (ρ c).2.continuous (hρ c))).1 h0.symm
  have hcont : ContinuousOn (G c) (extChartAt I c).target :=
    (((ρ c).2.continuous.comp_continuousOn (continuousOn_extChartAt_symm (I := I) c)).smul
      ((hD c).comp (continuousOn_extChartAt_symm (I := I) c) (extChartAt I c).mapsTo_symm)).congr
      fun y _ => mul_smul _ _ _
  have hzero := Measure.eqOn_of_ae_eq hae hcont continuousOn_const
    (extChartAt_target_subset_closure_interior) ((extChartAt I c).map_source hpc)
  simp only [G, (extChartAt I c).left_inv hpc, Pi.zero_apply, smul_eq_mul] at hzero
  exact mul_ne_zero (mul_ne_zero hcp
    (abs_ne_zero.2 (Manifold.det_tangentCoordChange_ne_zero I hpc))) hp hzero

end StatementNotions.CurveArea
