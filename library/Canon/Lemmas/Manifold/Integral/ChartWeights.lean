/-
The integral of a form as a sum of integrals over compact sets in the charts.
-/
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Manifold.DifferentialForm
import Canon.Manifold.Integral

/-!
# The integral through continuous weights on compact sets

`Manifold.exists_weights_integral_eq_sum`: on a compact oriented manifold there are finitely many
charts, compact subsets of their images and continuous weights on these images, vanishing off the
compact sets, through which the integral of every form of top degree is computed.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral of a form of top degree on a compact manifold is a sum of integrals over compact
sets in the images of finitely many charts, with continuous weights. -/
theorem exists_weights_integral_eq_sum (o : Orientation I M) {k : ℕ} (hk : k = finrank ℝ E) :
    ∃ (S : Finset M) (w : M → E → ℝ) (K : M → Set E),
      (∀ c, ContinuousOn (w c) (extChartAt I c).target) ∧
      (∀ c, IsCompact (K c) ∧ K c ⊆ (extChartAt I c).target) ∧
      ∀ η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F,
        integral I o η = ∑ c ∈ S, ∫ y in K c,
          w c y • formInChartB I c η y (fun i => finBasis ℝ E (Fin.cast hk i))
            ∂(finBasis ℝ E).addHaar := by
  set ρ := (chartPartition I M).1
  have hsub : ρ.toPartitionOfUnity.IsSubordinate fun c : M => (extChartAt I c).source :=
    chartPartition_isSubordinate I
  have hfin : {c | (Function.support (ρ c)).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_of_compact
  set w : M → E → ℝ := fun c y =>
    ρ c ((extChartAt I c).symm y) * frameSign (o.toFun ((extChartAt I c).symm y))
      (chartFrame I c ((extChartAt I c).symm y))
  set K : M → Set E := fun c => extChartAt I c '' tsupport (ρ c)
  have hK : ∀ c, IsCompact (K c) ∧ K c ⊆ (extChartAt I c).target := fun c =>
    ⟨(isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt c).mono (hsub c)),
      image_subset_iff.2 fun x hx => (extChartAt I c).map_source (hsub c hx)⟩
  refine ⟨hfin.toFinset, w, K, fun c => ?_, hK, fun η => ?_⟩
  · have h1 : ContinuousOn (fun x => ρ c x * frameSign (o.toFun x) (chartFrame I c x))
        (extChartAt I c).source := by
      refine (ρ c).contMDiff.continuous.continuousOn.mul fun x hx => ?_
      exact (continuousAt_const.congr (Filter.EventuallyEq.symm
        (frameSign_chartFrame_eventuallyEq I o hx))).continuousWithinAt
    exact h1.comp (continuousOn_extChartAt_symm c) (extChartAt I c).symm.mapsTo
  · rw [Manifold.integral, dif_pos hk, finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_extChartAt_target I c) (hK c).2 fun y hy => ?_
      have h0 : ρ c ((extChartAt I c).symm y) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hy.2 ⟨_, h, (extChartAt I c).right_inv hy.1⟩
      show (ρ c ((extChartAt I c).symm y) * _) • _ = (0 : F)
      rw [h0, zero_mul, zero_smul]
    · intro c hc
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      by_contra h0
      rw [mem_ofPred_eq, not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at h0
      exact hc (by simp [ρ, h0] at *)

end Manifold
