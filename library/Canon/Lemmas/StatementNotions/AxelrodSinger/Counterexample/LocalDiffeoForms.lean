/-
Derivatives and Hodge stars of forms under local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.DifferentialForm.DiffeomorphDeriv
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.MetricPullback
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Forms under local diffeomorphisms

The exterior derivative of any form, differentiable or not, is natural in local diffeomorphisms,
and the Hodge star is natural in orientation-preserving local isometries.

## Main results

* `StatementNotions.AxelrodSinger.extDeriv_pullback_of_isLocalDiffeomorphAt`.
* `StatementNotions.AxelrodSinger.hodgeStar_pullback_of_inner_eq`.
-/

open Set Filter Module Bundle Manifold
open scoped Manifold ContDiff Topology Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {f : M → N} {x : M}

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- A local diffeomorphism at a point is smooth near it. -/
theorem eventually_contMDiffAt_of_isLocalDiffeomorphAt (hf : IsLocalDiffeomorphAt I I' ∞ f x) :
    ∀ᶠ x' in 𝓝 x, ContMDiffAt I I' ∞ f x' := by
  obtain ⟨Φ, hx, heq⟩ := hf
  refine eventually_of_mem (Φ.open_source.mem_nhds hx) fun x' hx' => ?_
  exact IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hx', heq⟩

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- Near the image a form is the pull-back by the local inverse of its pull-back. -/
theorem pullback_localInverse_pullback (hf : IsLocalDiffeomorphAt I I' ∞ f x)
    (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V) :
    ∀ᶠ y in 𝓝 (f x), pullback I' I hf.localInverse (pullback I I' f η) y = η y := by
  have hev : ∀ᶠ y in 𝓝 (f x), ContMDiffAt I I' ∞ f (hf.localInverse y) := by
    have h := hf.localInverse_contMDiffAt.continuousAt.eventually
      (p := fun z => ContMDiffAt I I' ∞ f z) (by
        rw [hf.localInverse_left_inv hf.localInverse_mem_target]
        exact eventually_contMDiffAt_of_isLocalDiffeomorphAt hf)
    exact h
  filter_upwards [hev, hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source]
    with y hy hys
  have hd : MDifferentiableAt I' I hf.localInverse y :=
    (hf.localInverse_contMDiffOn.contMDiffAt
      (hf.localInverse.open_source.mem_nhds hys)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (I' := I) y (hy.mdifferentiableAt (by simp)) hd
  have hid : f ∘ hf.localInverse =ᶠ[𝓝 y] _root_.id :=
    eventually_of_mem (hf.localInverse.open_source.mem_nhds hys) hf.localInverse_eqOn_right
  rw [hid.mfderiv_eq, mfderiv_id] at hc
  ext v
  simp only [pullback_apply]
  have hv : (fun i => (mfderiv I I' f (hf.localInverse y)
      (mfderiv I' I hf.localInverse y (v i)) : E')) = fun i => (v i : E') :=
    funext fun i => (DFunLike.congr_fun hc (v i)).symm
  have key : ∀ (y' : N), y' = y → ∀ w : Fin k → E', η y' w = η y w := fun y' h w => by
    subst h; rfl
  exact (key _ (hf.localInverse_right_inv hys) _).trans (congrArg (η y) hv)

/-- **The exterior derivative commutes with local diffeomorphisms.** -/
theorem extDeriv_pullback_of_isLocalDiffeomorphAt (hf : IsLocalDiffeomorphAt I I' ∞ f x)
    (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V) :
    extDeriv I (pullback I I' f η) x = pullback I I' f (extDeriv I' η) x := by
  have hev := eventually_contMDiffAt_of_isLocalDiffeomorphAt hf
  by_cases hη : DifferentiableWithinAt ℝ (formInChartB I' (f x) η) (range I')
      (extChartAt I' (f x) (f x))
  · exact extDeriv_pullback_apply hev hη
  · have hp : ¬DifferentiableWithinAt ℝ (formInChartB I x (pullback I I' f η)) (range I)
        (extChartAt I x x) := fun hd => hη (by
      have h := differentiableWithinAt_formInChart_pullback (f := hf.localInverse) (x := f x)
        (eventually_contMDiffAt_of_isLocalDiffeomorphAt hf.localInverse_isLocalDiffeomorphAt)
        (η := pullback I I' f η) (by rwa [hf.localInverse_left_inv hf.localInverse_mem_target])
      have heq := formInChart_eventuallyEq_of_eventuallyEq (I := I') (f x)
        (mem_extChartAt_target (f x)) (η := η)
        (η' := pullback I' I hf.localInverse (pullback I I' f η)) (by
          rw [extChartAt_to_inv]
          exact (pullback_localInverse_pullback hf η).mono fun y hy => hy.symm)
      exact h.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin (mem_range_self _)))
    rw [extDeriv_of_not_differentiableWithinAt hp]
    show _ = (extDeriv I' η (f x)).compContinuousLinearMap _
    rw [extDeriv_of_not_differentiableWithinAt hη]
    ext v
    rfl

/-- **The Hodge star is natural** at a point where a map preserves metric and orientation. -/
theorem hodgeStar_pullback_of_inner_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {f : M → N} {x : M}
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {g' : ContMDiffRiemannianMetric I' ∞ E (fun y : N => TangentSpace I' y)}
    (hg : ∀ v w, g'.inner (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) = g.inner x v w)
    {o : Orientation I M} {o' : Orientation I' N} (ho : o.PreservesAt o' f x) (l : ℕ)
    (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V) :
    hodgeStar g o l (pullback I I' f η) x = pullback I I' f (hodgeStar g' o' l η) x := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (fun y : N => TangentSpace I' y) := ⟨g'.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : Fact (finrank ℝ (TangentSpace I' (f x)) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace I' (f x)) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨A, hA, hAo⟩ := ho
  let φ : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I' (f x) :=
    A.isometryOfInner fun v w => by
      show g'.inner (f x) (A v) (A w) = g.inner x v w
      rw [hA, hA]
      exact hg v w
  have hidx : ∀ {m : ℕ} (hm : m = m)
      (u : _root_.Orientation ℝ (TangentSpace I' (f x)) (Fin m)),
      _root_.Orientation.reindex ℝ _ (finCongr hm) u = u := fun hm u => by simp
  have key := Orientation.hodgeStar_compContinuousLinearMap_map (o.toFun x) φ
    (o' := o'.toFun (f x)) ((hidx _ _).symm.trans hAo) l (η (f x))
  have hφ : (φ.toContinuousLinearEquiv : TangentSpace I x →L[ℝ] TangentSpace I' (f x)) =
      mfderiv I I' f x := ContinuousLinearMap.ext hA
  rw [hφ] at key
  exact key.symm

end StatementNotions.AxelrodSinger

end
