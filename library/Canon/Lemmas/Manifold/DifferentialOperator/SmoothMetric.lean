/-
Smooth metrics on real vector bundles, tested on sections and in Mathlib's sense.
-/
import Canon.Geometry.Manifold.DifferentialOperator.FormalAdjoint
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Smooth metrics on real vector bundles

For a real vector bundle of finite rank over a Hausdorff manifold of finite dimension, the inner
products of smooth sections are smooth if and only if the bundle is Riemannian in the sense of
Mathlib, that is, if the metric is a smooth section of the bundle of bilinear forms
(`Manifold.isSmoothHermitianBundle_real_iff`).
-/

open Bundle Module
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- The inner product of two sections that are smooth on an open set is smooth there, if that of
any two global smooth sections is smooth. -/
theorem contMDiffAt_inner_of_isSmoothHermitianBundle [IsSmoothHermitianBundle I ℝ F V] {U : Set M}
    (hU : IsOpen U) {s t : ∀ x, V x} (hs : CMDiff[U] ∞ (T% s)) (ht : CMDiff[U] ∞ (T% t)) {x : M}
    (hx : x ∈ U) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => ⟪s y, t y⟫_ℝ) x := by
  obtain ⟨s', hs', hss'⟩ := FiberBundle.exists_contMDiff_section_eventuallyEq I F hU hs hx
  obtain ⟨t', ht', htt'⟩ := FiberBundle.exists_contMDiff_section_eventuallyEq I F hU ht hx
  refine (IsSmoothHermitianBundle.contMDiff_inner (I := I) (F := F) ⟨s', hs'⟩
    ⟨t', ht'⟩).contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hss', htt'] with y h₁ h₂
  rw [h₁, h₂]

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

/-- **Smooth metrics on real bundles.**  The inner products of the fibres of a real vector bundle
of finite rank vary smoothly, that is, the inner product of two smooth sections is smooth, if and
only if the bundle is Riemannian in the sense of Mathlib. -/
theorem isSmoothHermitianBundle_real_iff :
    IsSmoothHermitianBundle I ℝ F V ↔ IsContMDiffRiemannianBundle I ∞ F V := by
  refine ⟨fun h => ⟨fun x => innerSL ℝ, fun x₀ => ?_, fun _ _ _ => rfl⟩,
    fun _ => ⟨fun s t => s.2.inner_bundle t.2⟩⟩
  rw [contMDiffAt_section]
  let e := trivializationAt F V x₀
  let b := finBasis ℝ F
  let c : Fin (finrank ℝ F) → F →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V x₀
  have hsm : ContMDiffAt I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ (fun x => ∑ i, ∑ j,
      ⟪e.localFrame b i x, e.localFrame b j x⟫_ℝ • (c i).smulRight (c j)) x₀ :=
    ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
      (contMDiffAt_inner_of_isSmoothHermitianBundle e.open_baseSet
        (e.contMDiffOn_localFrame_baseSet ∞ b i) (e.contMDiffOn_localFrame_baseSet ∞ b j)
        hx₀).smul contMDiffAt_const
  refine hsm.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have hsum : ∀ u : F, e.symm x u = ∑ i, b.coord i u • e.localFrame b i x := fun u => by
    conv_lhs => rw [← b.sum_repr u]
    rw [← e.symmₗ_apply (R := ℝ) hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, e.localFrame_apply_of_mem_baseSet b hx, e.symmₗ_apply (R := ℝ) hx]
    simp [Trivialization.basisAt]
  have hl : (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun y => V y →L[ℝ] V y →L[ℝ] ℝ) x₀
      ⟨x, innerSL ℝ⟩).2 v w = ⟪e.symm x v, e.symm x w⟫_ℝ := by
    rw [hom_trivializationAt_apply]
    exact (inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := Trivial M ℝ) hx hx (Set.mem_univ x)).trans
      (LinearMap.congr_fun (Trivial.linearMapAt_trivialization ℝ M ℝ x) _)
  rw [hl, hsum, hsum]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, sum_apply, smul_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, c,
    LinearMap.coe_toContinuousLinearMap', conj_trivial]
  ring

end Manifold
