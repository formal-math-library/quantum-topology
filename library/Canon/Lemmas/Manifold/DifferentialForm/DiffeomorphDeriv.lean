/-
The exterior derivative commutes with diffeomorphisms, for arbitrary forms.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The exterior derivative under diffeomorphisms

For a diffeomorphism `Φ` `d (Φ^* η) = Φ^* (d η)` needs no
differentiability: where the form read in a chart is not differentiable, neither is its
pull-back, and both derivatives are zero by convention.

## Main results

* `Manifold.extDeriv_pullback_diffeomorph`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- A form is the pull-back by the inverse of its pull-back by a diffeomorphism. -/
theorem pullback_symm_pullback (Φ : M ≃ₘ^∞⟮I, I'⟯ N)
    (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V) :
    pullback I' I Φ.symm (pullback I I' Φ η) = η := by
  funext y
  ext v
  obtain ⟨x, rfl⟩ : ∃ x, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  simp only [pullback_apply]
  have hc := mfderiv_comp (I' := I) (Φ x) (Φ.mdifferentiable (by simp) (Φ.symm (Φ x)))
    (Φ.symm.mdifferentiable (by simp) (Φ x))
  rw [show Φ ∘ Φ.symm = _root_.id from funext fun y => Φ.apply_symm_apply y, mfderiv_id] at hc
  have hv : (fun i => (mfderiv I I' Φ (Φ.symm (Φ x)) (mfderiv I' I Φ.symm (Φ x) (v i)) : E')) =
      fun i => (v i : E') := funext fun i => (DFunLike.congr_fun hc (v i)).symm
  have key : ∀ (y' : N), y' = Φ x → ∀ w : Fin k → E', η y' w = η (Φ x) w := fun y' h w => by
    subst h; rfl
  exact (key _ (Φ.apply_symm_apply (Φ x)) _).trans (congrArg (η (Φ x)) hv)

/-- The form read in a chart at the image is differentiable if that of the pull-back is. -/
theorem differentiableWithinAt_formInChart_pullback {f : M → N} {x : M}
    (hf : ∀ᶠ x' in 𝓝 x, ContMDiffAt I I' ∞ f x')
    {η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V}
    (hη : DifferentiableWithinAt ℝ (formInChartB I' (f x) η) (range I')
      (extChartAt I' (f x) (f x))) :
    DifferentiableWithinAt ℝ (formInChartB I x (pullback I I' f η)) (range I)
      (extChartAt I x x) := by
  have heq := formInChart_pullback_eventuallyEq
    (hf.mono fun x' hx' => hx'.mdifferentiableAt (by simp)) η
  refine DifferentiableWithinAt.congr_of_eventuallyEq ?_ heq
    (heq.self_of_nhdsWithin (mem_range_self _))
  have hF : ContDiffWithinAt ℝ ∞ (writtenInExtChartAt I I' x f) (range I) (extChartAt I x x) :=
    (contMDiffAt_iff.1 hf.self_of_nhds).2
  have hFx : writtenInExtChartAt I I' x f (extChartAt I x x) = extChartAt I' (f x) (f x) := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  rw [← hFx] at hη
  have h1 : DifferentiableWithinAt ℝ
      (fun z => formInChartB I' (f x) η (writtenInExtChartAt I I' x f z)) (range I)
      (extChartAt I x x) :=
    DifferentiableWithinAt.comp (g := formInChartB I' (f x) η) (t := range I') _ hη
      (hF.differentiableWithinAt (by simp)) fun _ _ => mem_range_self _
  have h2 : DifferentiableWithinAt ℝ
      (fun z => fderivWithin ℝ (writtenInExtChartAt I I' x f) (range I) z) (range I)
      (extChartAt I x x) :=
    (hF.fderivWithin_right I.uniqueDiffOn (m := ∞) (by simp)
      (mem_range_self _)).differentiableWithinAt (by simp)
  exact (contDiff_alternating_compContinuousLinearMap.differentiable (by simp)
    _).comp_differentiableWithinAt _ (h1.prodMk h2)

/-- Where the form read in the chart is not differentiable the derivative is zero. -/
theorem extDeriv_of_not_differentiableWithinAt {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    {x : M} (h : ¬DifferentiableWithinAt ℝ (formInChartB I x η) (range I) (extChartAt I x x)) :
    extDeriv I η x = 0 := by
  show extDerivWithin (formInChartB I x η) (range I) (extChartAt I x x) = 0
  rw [extDerivWithin, fderivWithin_zero_of_not_differentiableWithinAt h]
  exact map_zero _

/-- **The exterior derivative commutes with diffeomorphisms.** -/
theorem extDeriv_pullback_diffeomorph
    (Φ : M ≃ₘ^∞⟮I, I'⟯ N) (η : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V) :
    extDeriv I (pullback I I' Φ η) = pullback I I' Φ (extDeriv I' η) := by
  funext x
  have hev : ∀ᶠ x' in 𝓝 x, ContMDiffAt I I' ∞ Φ x' :=
    Eventually.of_forall fun x' => Φ.contMDiff x'
  by_cases hη : DifferentiableWithinAt ℝ (formInChartB I' (Φ x) η) (range I')
      (extChartAt I' (Φ x) (Φ x))
  · exact extDeriv_pullback_apply hev hη
  · have hp : ¬DifferentiableWithinAt ℝ (formInChartB I x (pullback I I' Φ η)) (range I)
        (extChartAt I x x) := fun hd => hη (by
      have h := differentiableWithinAt_formInChart_pullback (f := Φ.symm) (x := Φ x)
        (Eventually.of_forall fun y' => Φ.symm.contMDiff y')
        (η := pullback I I' Φ η) (by rwa [Φ.symm_apply_apply])
      rwa [pullback_symm_pullback] at h)
    rw [extDeriv_of_not_differentiableWithinAt hp]
    show _ = (extDeriv I' η (Φ x)).compContinuousLinearMap _
    rw [extDeriv_of_not_differentiableWithinAt hη]
    ext v
    rfl

end Manifold

end
