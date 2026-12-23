/-
The integral of a form for the charts pulled back along a homeomorphism.
-/
import Canon.Lemmas.Manifold.HomeomorphPullbackMFDeriv
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Manifold.Integral

/-!
# Integrals for the charts pulled back along a homeomorphism

Let `e : M' ≃ₜ M` be a homeomorphism onto a manifold and give `M'` the charts of `M` composed
with `e`.  An orientation of `M` is one of `M'`, the pull-back of a form along `e` is the form
itself read at the corresponding points, and its integral over `M'` is the integral over `M`.

## Main results

* `Homeomorph.orientationPullback`: the orientation of `M'`.
* `Homeomorph.pullback_pullback_apply`: the pull-back of a form along `e`.
* `Homeomorph.integral_pullback`: the integrals agree.
-/

open Module MeasureTheory Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] (e : M' ≃ₜ M)

/-- The extended chart at a point, for the pulled-back charts. -/
theorem extChartAt_pullback_apply (x z : M') :
    letI := e.chartedSpacePullback (H := H)
    extChartAt I x z = extChartAt I (e x) (e z) :=
  rfl

/-- The inverse of the extended chart at a point, for the pulled-back charts. -/
theorem extChartAt_pullback_symm_apply (x : M') (y : E) :
    letI := e.chartedSpacePullback (H := H)
    (extChartAt I x).symm y = e.symm ((extChartAt I (e x)).symm y) :=
  rfl

/-- The pulled-back charts have the targets of the charts. -/
theorem extChartAt_pullback_target (x : M') :
    letI := e.chartedSpacePullback (H := H)
    (extChartAt I x).target = (extChartAt I (e x)).target := by
  let _ := e.chartedSpacePullback (H := H)
  rw [extChartAt_target, extChartAt_target,
    show chartAt H x = e.toOpenPartialHomeomorph.trans (chartAt H (e x)) from rfl]
  simp

/-- The changes of coordinates of the pulled-back charts are those of the charts. -/
theorem tangentCoordChange_pullback [IsManifold I 1 M] (x y z : M') :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I 1
    (tangentCoordChange I x y z : E →L[ℝ] E) = tangentCoordChange I (e x) (e y) (e z) := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I 1
  rw [tangentCoordChange_def, tangentCoordChange_def, extChartAt_pullback_apply]
  refine congrArg (fun f => fderivWithin ℝ f (range I) _) (funext fun w => ?_)
  show extChartAt I (e y) (e (e.symm ((extChartAt I (e x)).symm w))) = _
  rw [e.apply_symm_apply]
  rfl

/-- An orientation of the target, read at the corresponding points of the source. -/
def orientationPullback [IsManifold I 1 M] (o : Manifold.Orientation I M) :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I 1
    Manifold.Orientation I M' :=
  letI := e.chartedSpacePullback (H := H)
  haveI := e.isManifold_pullback I 1
  { toFun := fun x => o.toFun (e x)
    locally_const := fun x₀ => by
      filter_upwards [e.continuous.continuousAt.eventually (o.locally_const (e x₀))]
        with x ⟨A, hA, h⟩
      exact ⟨A, fun v => by rw [tangentCoordChange_pullback]; exact hA v, h⟩ }

/-- The pull-back of a form along the homeomorphism is the form at the corresponding points. -/
theorem pullback_pullback_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) (x : M') :
    letI := e.chartedSpacePullback (H := H)
    (Manifold.pullback I I e η x : E [⋀^Fin k]→L[ℝ] V) = η (e x) := by
  let _ := e.chartedSpacePullback (H := H)
  show (η (e x)).compContinuousLinearMap (mfderiv I I e x) = _
  rw [e.mfderiv_pullback_self I x]
  rfl

variable [IsManifold I ∞ M]

/-- **The integral does not change under pull-back** of a continuous form on a compact
manifold, for the pulled-back charts and orientation. -/
theorem integral_pullback [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M'] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (o : Manifold.Orientation I M) {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hη : Manifold.ContinuousInCharts I η)
    (hk : k = finrank ℝ E) :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I ∞
    Manifold.integral I (e.orientationPullback I o) (fun x => η (e x)) =
      Manifold.integral I o η := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I ∞
  have := e.isManifold_pullback I 1
  set o' := e.orientationPullback I o
  set b := finBasis ℝ E
  set ρ' := (Manifold.chartPartition I M').1.toPartitionOfUnity
  let ρ : PartitionOfUnity M M univ :=
    { toFun := fun c => (ρ' (e.symm c)).comp (e.symm : C(M, M'))
      locallyFinite' := (ρ'.locallyFinite.comp_injective e.symm.injective).preimage_continuous
        e.symm.continuous
      nonneg' := fun c x => ρ'.nonneg _ _
      sum_eq_one' := fun x _ =>
        (finsum_comp_equiv e.symm.toEquiv (f := fun c => ρ' c (e.symm x))).trans
          (ρ'.sum_eq_one (mem_univ _))
      sum_le_one' := fun x =>
        ((finsum_comp_equiv e.symm.toEquiv (f := fun c => ρ' c (e.symm x))).trans
          (ρ'.sum_eq_one (mem_univ _))).le }
  have hρ : ρ.IsSubordinate fun c => (extChartAt I c).source := fun c x hx => by
    have h1 := Manifold.chartPartition_isSubordinate I (e.symm c)
      (show e.symm x ∈ tsupport (ρ' (e.symm c)) from tsupport_comp_subset_preimage _
        e.symm.continuous hx)
    simp only [extChartAt_source] at h1 ⊢
    have h2 : e.symm x ∈ (e.toOpenPartialHomeomorph.trans (chartAt H (e (e.symm c)))).source := h1
    simpa using h2
  unfold Manifold.integral
  rw [dif_pos hk, dif_pos hk]
  show Manifold.chartSum I o' (fun x => η (e x)) hk b b.addHaar (fun c => ⇑(ρ' c)) id =
    Manifold.chartSum I o η hk b b.addHaar
      (fun c => ⇑((Manifold.chartPartition I M).1.toPartitionOfUnity c)) id
  refine Eq.trans ?_ (Manifold.chartSum_eq_of_partition I o hη isClosed_closure.isCompact hk b
    ρ id hρ _ id (Manifold.chartPartition_isSubordinate I))
  unfold Manifold.chartSum
  rw [← finsum_comp_equiv e.symm.toEquiv]
  refine finsum_congr fun c => ?_
  have hpoint : ∀ (c' x' : M') (d z : M) (f : M' → ℝ), e c' = d → e x' = z →
      (f x' * Manifold.frameSign (o'.toFun x') fun j => tangentCoordChange I c' x' x' (b j)) •
          η (e x') (fun j => tangentCoordChange I c' x' x' (b (Fin.cast hk j))) =
        (f x' * Manifold.frameSign (o.toFun z) fun j => tangentCoordChange I d z z (b j)) •
          η z (fun j => tangentCoordChange I d z z (b (Fin.cast hk j))) := by
    rintro c' x' _ _ f rfl rfl
    rw [tangentCoordChange_pullback]
    rfl
  show ∫ y in (extChartAt I (e.symm c)).target, _ ∂b.addHaar = _
  rw [extChartAt_pullback_target, e.apply_symm_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [id, Homeomorph.coe_toEquiv]
  have hs : (extChartAt I (e.symm c)).symm y = e.symm ((extChartAt I c).symm y) := by
    rw [extChartAt_pullback_symm_apply, e.apply_symm_apply]
  rw [hs]
  exact hpoint (e.symm c) (e.symm ((extChartAt I c).symm y)) c _ (ρ' (e.symm c))
    (e.apply_symm_apply c) (e.apply_symm_apply _)

end Homeomorph

end
