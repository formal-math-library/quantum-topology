/-
The differential, in one direction, of a mix of two maps of manifolds.
-/
import Canon.Lemmas.Manifold.ChartMix

/-!
# Mixing two maps that agree to first order in a direction

If two maps of manifolds have the same value at a point and the same image of a tangent vector
there, their mix in a chart has that value and that image too.

## Main statements

* `Manifold.exists_curve_hasMFDerivAt`: a curve with a given velocity.
* `Manifold.mfderiv_chartMix_apply`: the differential of a mix.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- Through every point of a manifold without boundary there is a curve with a given velocity. -/
theorem exists_curve_hasMFDerivAt (y : N) (v : E) :
    ∃ c : ℝ → N, c 0 = y ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight v : ℝ →L[ℝ] E) := by
  set ψ := extChartAt I y with hψ
  have hl : Continuous fun u : ℝ => ψ y + u • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (fun u : ℝ => ψ.symm (ψ y + u • v)) 0 = y := by
    simp [hψ]
  have hT : ∀ᶠ u in 𝓝 (0 : ℝ), ψ y + u • v ∈ ψ.target :=
    (hl.tendsto' 0 (ψ y) (by simp)).eventually
      ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
  refine ⟨fun u => ψ.symm (ψ y + u • v), h0, ?_, ?_⟩
  · have h1 : ContinuousAt ψ.symm ((fun u : ℝ => ψ y + u • v) 0) := by
      simpa [hψ] using continuousAt_extChartAt_symm (I := I) y
    exact ContinuousAt.comp (f := fun u : ℝ => ψ y + u • v) (x := (0 : ℝ)) h1 hl.continuousAt
  · have hd : HasFDerivAt (fun u : ℝ => ψ y + u • v) ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add _
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id_eq, Function.comp_def, modelWithCornersSelf_coe, range_id]
    rw [show ψ.symm (ψ y + (0 : ℝ) • v) = y from h0]
    refine (hd.congr_of_eventuallyEq ?_).hasFDerivWithinAt
    filter_upwards [hT] with u hu using ψ.right_inv hu

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N']
  [ChartedSpace H' N'] [IsManifold J ∞ N']

/-- **The differential of a mix in one direction.** Where two maps agree and send the tangent
vector `v` to the same vector, a map which is near the point their mix in a chart, in a ratio
with values in `[0, 1]`, sends `v` to that vector as well. -/
theorem mfderiv_chartMix_apply {q₀ : N'} {r : ℝ}
    (hr : Metric.ball (extChartAt J q₀ q₀) r ∩ range J ⊆ (extChartAt J q₀).target)
    {f f' F : N → N'} {a : N → ℝ} {y : N} (ha : MDifferentiableAt I 𝓘(ℝ, ℝ) a y)
    (ha01 : ∀ y', a y' ∈ Icc (0 : ℝ) 1) (hf : MDifferentiableAt I J f y)
    (hf' : MDifferentiableAt I J f' y) (hfD : f y ∈ chartDisc J q₀ r) (hff' : f y = f' y)
    (hF : MDifferentiableAt I J F y)
    (hFeq : ∀ᶠ y' in 𝓝 y, F y' = chartMix J q₀ (a y') (f y') (f' y')) {v : E}
    (hv : (mfderiv I J f y v : E') = (mfderiv I J f' y v : E')) :
    (mfderiv I J F y v : E') = (mfderiv I J f y v : E') := by
  obtain ⟨c, rfl, hc⟩ := exists_curve_hasMFDerivAt (I := I) y v
  have hcc : Tendsto c (𝓝 0) (𝓝 (c 0)) := hc.continuousAt
  have key : ∀ {G : N → N'}, MDifferentiableAt I J G (c 0) →
      modelDerivWithin J (G ∘ c) univ (0 : ℝ) (1 : ℝ) = (mfderiv I J G (c 0) v : E') := by
    intro G hG
    show (mfderivWithin 𝓘(ℝ, ℝ) J (G ∘ c) univ (0 : ℝ) (1 : ℝ) : E') = _
    rw [mfderivWithin_univ, (hG.hasMFDerivAt.comp (0 : ℝ) hc).mfderiv]
    show (mfderiv I J G (c 0)) ((1 : ℝ) • v) = _
    rw [one_smul]
  have hdisc : ∀ {G : N → N'}, MDifferentiableAt I J G (c 0) → G (c 0) ∈ chartDisc J q₀ r →
      ∀ᶠ u in 𝓝[univ] (0 : ℝ), (G ∘ c) u ∈ chartDisc J q₀ r := by
    intro G hG hmem
    rw [nhdsWithin_univ]
    exact (hG.continuousAt.tendsto.comp hcc).eventually ((isOpen_chartDisc q₀ r).mem_nhds hmem)
  have h := modelDerivWithin_chartMix hr uniqueDiffWithinAt_univ (mem_univ (0 : ℝ))
    (a := a ∘ c) (f := f ∘ c) (f' := f' ∘ c) (F := F ∘ c)
    ((ha.comp (0 : ℝ) hc.mdifferentiableAt).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall fun u => ha01 _)
    (hf.comp (0 : ℝ) hc.mdifferentiableAt).mdifferentiableWithinAt
    (hf'.comp (0 : ℝ) hc.mdifferentiableAt).mdifferentiableWithinAt
    (hdisc hf hfD) (hdisc hf' (hff' ▸ hfD)) hff'
    (hF.comp (0 : ℝ) hc.mdifferentiableAt).mdifferentiableWithinAt
    (by rw [nhdsWithin_univ]; exact hcc.eventually hFeq)
  have h1 := congrArg (fun L : ℝ →L[ℝ] E' => L 1) h
  simp only [add_apply, smul_apply] at h1
  rw [key hF, key hf, key hf', ← hv] at h1
  exact h1.trans ((add_smul _ _ _).symm.trans ((congrArg (· • (mfderiv I J f (c 0) v : E')) (sub_add_cancel 1 ((a ∘ c) 0))).trans
    (one_smul ℝ _)))

end Manifold

end
