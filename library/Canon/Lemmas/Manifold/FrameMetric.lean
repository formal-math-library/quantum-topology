/-
A global frame is orthonormal for some Riemannian metric.
-/
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.FrameForm
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The metric of a frame

On a manifold without boundary a smooth global frame is orthonormal for the metric which is the
sum of the squares of its coefficients.  In a chart the coefficients are the readings of the
smooth one-forms dual to the frame, so the metric is smooth.

## Main results

* `Manifold.exists_metric_orthonormal`: the metric.
-/

open Bundle Set Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}

set_option backward.isDefEq.respectTransparency false in
/-- **A global frame is orthonormal for a smooth metric.** -/
theorem exists_metric_orthonormal (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x),
      ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0 := by
  let δ : ι → ι → M → ℝ := fun k j _ => if j = k then 1 else 0
  let c : ι → M → E →L[ℝ] ℝ := fun k x => (ofFrameMap he (δ k) x).toContinuousLinearMap
  have hc : ∀ k x (v : E), c k x v = he.coeff k x v := fun k x v => by
    show ∑ j, he.coeff j x v • δ k j x = _
    simp [δ]
  have hce : ∀ k i x, c k x (e i x) = if i = k then 1 else 0 := fun k i x => by
    rw [hc, he.coeff_apply_of_mem (mem_univ x) (e i) k, ← he.toBasisAt_coe (mem_univ x) i,
      Basis.repr_self, Finsupp.single_apply]
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun x => ∑ k, (c k x).smulRight (c k x)
  have hB : ∀ x (v w : E), B x v w = ∑ k, c k x v * c k x w := fun x v w => by
    simp [B, sum_apply]
  have hpos : ∀ x (v : E), v ≠ 0 → 0 < B x v v := fun x v hv => by
    rw [hB]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg _) fun h0 => hv ?_
    have hz : ∀ k, he.coeff k x v = 0 := fun k => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (c k x v)).1 h0.symm k
        (Finset.mem_univ k)
      rw [← hc]
      exact mul_self_eq_zero.1 this
    have hsum : (∑ k, he.coeff k x v • e k x : TangentSpace I x) = v := by
      conv_rhs => rw [← (he.toBasisAt (mem_univ x)).sum_repr v]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [he.toBasisAt_coe]
      exact congrArg (· • e k x) (he.coeff_apply_of_mem (mem_univ x) (fun _ => _) k)
    rw [← hsum]
    simp [hz]
  refine ⟨{
    inner := B
    symm := fun x v w => by
      show B x v w = B x w v
      rw [hB, hB]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    pos := fun x v hv => hpos x v hv
    isVonNBounded := fun x => isVonNBounded_setOf_posDef_lt_one (F := E) (B x) (hpos x)
    contMDiff := ?_ }, fun x i j => ?_⟩
  · intro x₀
    rw [contMDiffAt_section]
    let F : ι → E → E →L[ℝ] ℝ := fun k z =>
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm
        (formInChartB I x₀ (ofFrame he (δ k)) z)
    have hF : ∀ k, ContDiffAt ℝ ∞ (F k) (extChartAt I x₀ x₀) := fun k =>
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
        (0 : Fin 1)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
        ((isSmoothForm_ofFrame he (fun _ => contMDiff_const) x₀).contDiffAt
          ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds (mem_extChartAt_target x₀)))
    have hG : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun y => ∑ k, (F k (extChartAt I x₀ y)).smulRight (F k (extChartAt I x₀ y))) x₀ :=
      contMDiffAt_finsetSum fun k _ =>
        (((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).isBoundedBilinearMap.contDiff
          |>.contDiffAt.comp _ ((hF k).prodMk (hF k))).contMDiffAt).comp x₀ contMDiffAt_extChartAt
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with y hy
    have hy' : y ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    have hbase : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := hy
    ext v w
    have key : ∀ k z, F k (extChartAt I x₀ y) z =
        c k y ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y z) := fun k z => by
      show formInChartB I x₀ (ofFrame he (δ k)) (extChartAt I x₀ y) ![z] = _
      rw [formInChart_apply, (extChartAt I x₀).left_inv hy',
        TangentBundle.symmL_trivializationAt_eq_core hy]
      rfl
    have hL : (∑ k, (F k (extChartAt I x₀ y)).smulRight (F k (extChartAt I x₀ y))) v w =
        B y ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y v)
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ y w) := by
      rw [hB]
      simp [sum_apply, ← key]
    rw [hL]
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      Trivialization.linearMapAt_apply, TangentSpace, hy]
  · show B x (e i x) (e j x) = _
    rw [hB]
    simp [hce]

end Manifold

end
