/-
Top forms of non-negative value with integral zero.
-/
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Manifold.Integral
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Positivity of the integral

A continuous top form which is non-negative on the positive bases of a closed manifold has
non-negative integral, and the integral vanishes only for the zero form: the terms of the sum
over a partition of unity are integrals of non-negative continuous functions.

## Main results

* `Manifold.integral_nonneg_of_nonneg`
* `Manifold.eq_zero_of_integral_eq_zero`
* `Manifold.eq_zero_of_formDensity_nonneg`: the same in every dimension, for a non-negative
  density.
-/

open Function MeasureTheory Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] (o : Orientation I M) {k : ℕ}
  {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hE : 0 < finrank ℝ E) (h : k = finrank ℝ E)
  (hα : ∀ (x : M) (v : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)),
    v.orientation = o.toFun x → 0 ≤ α x (fun i => v (Fin.cast h i)))

include hE hα in
/-- A top form non-negative on positive bases has non-negative integral. -/
theorem integral_nonneg_of_nonneg : 0 ≤ Manifold.integral I o α := by
  have := chartSum_nonneg I o hE α h hα (finBasis ℝ E) (finBasis ℝ E).addHaar
    (fun c => ⇑((chartPartition I M).1 c)) (fun c x => (chartPartition I M).1.nonneg c x) id
  rw [Manifold.integral, dif_pos h]
  exact this

include hE hα in
omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] in
/-- The density of a top form non-negative on positive bases is the absolute value of its
coefficient. -/
theorem formDensity_eq_abs (b : Basis (Fin (finrank ℝ E)) ℝ E) (x : M) :
    formDensity I o α h b x = |α x (fun i => (b (Fin.cast h i) : TangentSpace I x))| := by
  have hfin : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact @frameSign_mul_eq_abs (TangentSpace I x) _ _ hfin (finrank ℝ E) hE rfl (o.toFun x)
    ((α x).toAlternatingMap.domDomCongr (finCongr h)) (fun v hv => hα x v hv)
    (fun i => (b i : TangentSpace I x))

variable [I.Boundaryless]

include h in
/-- **A continuous top form with non-negative density and integral zero vanishes.** -/
theorem eq_zero_of_formDensity_nonneg (hc : ContinuousInCharts I α)
    (hnn : ∀ x, 0 ≤ formDensity I o α h (finBasis ℝ E) x) (h0 : Manifold.integral I o α = 0) :
    α = 0 := by
  classical
  set b := finBasis ℝ E
  set D := formDensity I o α h b with hDdef
  have hD : IsContinuousDensity I D := isContinuousDensity_formDensity I o hc h b
  have hDc : HasCompactSupport D :=
    hasCompactSupport_formDensity I o isClosed_closure.isCompact h b
  set ρ := fun c : M => ⇑((chartPartition I M).1 c)
  have hsum : ∑ᶠ c, chartIntegral I b.addHaar D c (ρ c) = 0 := by
    rw [Manifold.integral, dif_pos h] at h0
    exact (chartSum_eq_finsum_chartIntegral I o α h b b.addHaar ρ id).symm.trans h0
  have hpos : ∀ c y, 0 ≤ (ρ c ((extChartAt I c).symm y) *
      chartJac I c ((extChartAt I c).symm y)) • D ((extChartAt I c).symm y) := fun c y => by
    rw [hDdef, smul_eq_mul]
    exact mul_nonneg (mul_nonneg ((chartPartition I M).1.nonneg c _) (abs_nonneg _)) (hnn _)
  have hfin : (support fun c => chartIntegral I b.addHaar D c (ρ c)).Finite := by
    refine ((chartPartition I M).1.locallyFinite.finite_nonempty_inter_compact hDc).subset
      fun c hne => ?_
    by_contra hcon
    refine hne (chartIntegral_eq_zero I _ D c _ fun x => ?_)
    by_contra hx
    push Not at hx
    exact hcon ⟨x, hx.1, subset_tsupport D hx.2⟩
  have hterm : ∀ c, chartIntegral I b.addHaar D c (ρ c) = 0 := fun c => by
    refine le_antisymm ?_ (setIntegral_nonneg (measurableSet_extChartAt_target I c)
      fun y _ => hpos c y)
    rw [← hsum]
    exact single_le_finsum c hfin fun j => setIntegral_nonneg
      (measurableSet_extChartAt_target I j) fun y _ => hpos j y
  funext x
  obtain ⟨c, hcx⟩ : ∃ c, ρ c x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact one_ne_zero (((chartPartition I M).1.sum_eq_one (mem_univ x)).symm.trans
      (finsum_eq_zero_of_forall_eq_zero hall))
  have hsub : tsupport (ρ c) ⊆ (extChartAt I c).source := chartPartition_isSubordinate I c
  have hxc : x ∈ (extChartAt I c).source := hsub (subset_tsupport _ hcx)
  have hint := integrableOn_chart I b.addHaar hDc hD c (g := ρ c)
    ((chartPartition I M).1 c).2.continuous hsub
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall (hpos c))
    hint).1 (hterm c)
  have hcont : ContinuousOn (fun y => (ρ c ((extChartAt I c).symm y) *
      chartJac I c ((extChartAt I c).symm y)) • D ((extChartAt I c).symm y))
      (extChartAt I c).target := by
    refine ((((chartPartition I M).1 c).2.continuous.comp_continuousOn
      (continuousOn_extChartAt_symm (I := I) c)).smul ((hD c).comp
        (continuousOn_extChartAt_symm (I := I) c) (extChartAt I c).mapsTo_symm)).congr
      fun y _ => ?_
    exact mul_smul _ _ _
  have hzero := Measure.eqOn_open_of_ae_eq hae (isOpen_extChartAt_target c) hcont continuousOn_const
    ((extChartAt I c).map_source hxc)
  simp only [(extChartAt I c).left_inv hxc, Pi.zero_apply, smul_eq_mul] at hzero
  have hDx : D x = 0 := by
    refine (mul_eq_zero.1 hzero).resolve_left (mul_ne_zero hcx ?_)
    exact abs_ne_zero.2 (det_tangentCoordChange_ne_zero I hxc)
  rw [hDdef] at hDx
  replace hDx : α x (fun i => (b (Fin.cast h i) : TangentSpace I x)) = 0 := by
    refine (mul_eq_zero.1 hDx).resolve_left ?_
    unfold frameSign
    split_ifs <;> norm_num
  have hfin : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
  refine Basis.ext_alternating (show Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) from b)
    fun v hv => ?_
  let σ : Equiv.Perm (Fin (finrank ℝ E)) := Equiv.ofBijective (v ∘ Fin.cast h.symm)
    (Finite.injective_iff_bijective.1 (hv.comp (Fin.cast_injective _)))
  have hv' : (fun i => (show TangentSpace I x from b (v i))) =
      (fun i => (show TangentSpace I x from b (Fin.cast h i))) ∘
        ((finCongr h).trans (σ.trans (finCongr h.symm))) := funext fun i => by
    rfl
  show (α x).toAlternatingMap (fun i => (show TangentSpace I x from b (v i))) = 0
  rw [hv', AlternatingMap.map_perm]
  show _ • α x (fun i => (b (Fin.cast h i) : TangentSpace I x)) = 0
  rw [hDx, smul_zero]

include hE hα in
/-- **A non-negative continuous top form with integral zero vanishes.** -/
theorem eq_zero_of_integral_eq_zero (hc : ContinuousInCharts I α)
    (h0 : Manifold.integral I o α = 0) : α = 0 :=
  eq_zero_of_formDensity_nonneg o h hc
    (fun x => formDensity_eq_abs o hE h hα (finBasis ℝ E) x ▸ abs_nonneg _) h0

end Manifold
