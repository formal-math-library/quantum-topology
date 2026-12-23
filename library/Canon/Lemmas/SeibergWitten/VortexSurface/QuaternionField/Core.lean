/-
First lemmas: quaternionic fields as square integrable fields.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.PathSections
import Canon.Lemmas.SeibergWitten.VortexSurface.SwitchedLine.Core

/-!
# Quaternionic fields as square integrable fields: first lemmas

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.dense_quaternionLp`: test fields are dense.
-/

open Manifold MeasureTheory MonopoleFloer SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {V W : ℝ → D.Slice → SpinorPair}

section Isometry

variable {U : ℝ × D.Slice → SpinorPair ≃ₗᵢ[ℝ] PairSpace}
  (hU : ∀ c κ q, D.pathEquiv (c, κ) q = U q (extendedSection (c q.1, κ q.1) q.2))
include hU

theorem quaternionPath_eq (V : ℝ → D.Slice → SpinorPair) :
    D.quaternionPath V = fun q => U q (V q.1 q.2) := pathEquiv_symm hU V

/-- Continuous fields are measurable in the frames of the bundle. -/
private theorem aestronglyMeasurable_apply (hV : Continuous fun q : ℝ × D.Slice => V q.1 q.2) :
    AEStronglyMeasurable (fun q => U q (V q.1 q.2)) D.metric.cylinder.volume := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  let b := stdOrthonormalBasis ℝ SpinorPair
  have h1 : (fun q => U q (V q.1 q.2)) = fun q => ∑ i, ⟪b i, V q.1 q.2⟫ • U q (b i) := by
    funext q
    refine (congrArg (U q) (b.sum_repr' (V q.1 q.2)).symm).trans ?_
    simp only [map_sum, map_smul]
  have h2 (x : SpinorPair) : StronglyMeasurable fun q => U q x := by
    have h3 : D.spinc.pairs.IsSmooth fun q => U q x := by
      rw [← pathEquiv_symm hU fun _ _ => x]
      exact SliceDatum.isSmooth_path.2 (isSmoothFamily_triple (v := fun _ _ => x) contMDiff_const)
    exact h3.stronglyMeasurable
  rw [h1]
  refine (Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_).aestronglyMeasurable
  have h3 : Continuous fun q : ℝ × D.Slice => ⟪b i, V q.1 q.2⟫ := continuous_const.inner hV
  exact h3.stronglyMeasurable.fun_smul (h2 (b i))

/-- The values of continuous fields with compact support. -/
theorem coeFn_quaternionLp (hV : IsCompactPath V) :
    D.quaternionLp V =ᵐ[D.metric.cylinder.volume] fun q => U q (V q.1 q.2) := by
  have h1 : MemLp (D.quaternionPath V) 2 D.metric.cylinder.volume := by
    rw [quaternionPath_eq hU]
    refine MemLp.congr_norm (f := fun q : ℝ × D.Slice => V q.1 q.2) ?_
      (aestronglyMeasurable_apply hU hV.1) (.of_forall fun q => ((U q).norm_map _).symm)
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
    have h : D.metric.cylinder.volume = (volume : Measure ℝ).prod (frameVolume D.frame) :=
      MetricFrame.volume_cylinder D.metric
    rw [h]
    exact hV.memLp D.isLocalFrameOn 2
  rw [quaternionLp, dif_pos h1, ← quaternionPath_eq hU]
  exact h1.coeFn_toLp

end Isometry

/-- **Norms** of quaternionic fields. -/
theorem norm_quaternionLp (hV : IsCompactPath V) : ‖D.quaternionLp V‖ = pathMean D.frame V :=
  have ⟨_, hU⟩ := exists_forall_isometry D
  norm_eq_pathMean (coeFn_quaternionLp hU hV)

theorem quaternionLp_add (hV : IsCompactPath V) (hW : IsCompactPath W) :
    D.quaternionLp (fun t y => V t y + W t y) = D.quaternionLp V + D.quaternionLp W := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  refine Lp.ext ?_
  filter_upwards [coeFn_quaternionLp hU hV, coeFn_quaternionLp hU hW,
    coeFn_quaternionLp hU (hV.add hW), Lp.coeFn_add (D.quaternionLp V) (D.quaternionLp W)] with
    q h1 h2 h3 h4
  rw [h3, h4, Pi.add_apply, h1, h2, map_add]

theorem quaternionLp_smul (hV : IsCompactPath V) (c : ℝ) :
    D.quaternionLp (fun t y => c • V t y) = c • D.quaternionLp V := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  have h : IsCompactPath fun t y => c • V t y :=
    hV.of_eq_zero (hV.1.const_smul c) fun t y h => by rw [h, smul_zero]
  refine Lp.ext ?_
  filter_upwards [coeFn_quaternionLp hU hV, coeFn_quaternionLp hU h,
    Lp.coeFn_smul c (D.quaternionLp V)] with q h1 h2 h3
  rw [h2, h3, Pi.smul_apply, h1, map_smul]

/-- **Test fields are dense** in the square integrable fields. -/
theorem dense_quaternionLp : Dense (D.quaternionLp '' {V | IsTestField univ V}) := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  refine fun f => D.spinc.pairs.denseRange_jetValue.induction_on f isClosed_closure fun J => ?_
  refine MetricBundle.jets_induction (isClosed_closure.preimage D.spinc.pairs.jetValue.continuous)
    (fun J w hw hJ => subset_closure ?_) J
  obtain ⟨V, hV, rfl⟩ := exists_isTestField hU hJ.isSmooth hw
  exact ⟨V, hV, Lp.ext ((coeFn_quaternionLp hU (IsTestField.isCompactPath hV)).trans
    hJ.fst_ae_eq.symm)⟩

end FurtherProofs.MonopoleKnot.SliceDatum
