/-
Derivatives for the charts pulled back along a homeomorphism.
-/
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Derivatives for the charts pulled back along a homeomorphism

Let `e : M' ≃ₜ M` be a homeomorphism onto a manifold and give `M'` the charts of `M` composed
with `e` (`Homeomorph.chartedSpacePullback`).  The tangent spaces of `M'` are those of `M` at the
corresponding points, and with this identification the derivative of `e` is the identity: the
derivative of a map into `M'` is that of its composite with `e`, and the derivative of a map out
of `M'` is that of its composite with the inverse of `e`.

## Main results

* `Homeomorph.mfderiv_pullback`: the derivative of a map `f` into `M'` is that of `e ∘ f`.
* `Homeomorph.mfderiv_pullback_self`: the derivative of `e` is the identity.
* `Homeomorph.mfderiv_comp_pullback`: the derivative of a map `h` out of `M'` at `x` is that of
  `h ∘ e.symm` at `e x`.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Homeomorph

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  {M' : Type*} [TopologicalSpace M']
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (I : ModelWithCorners 𝕜 E H)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners 𝕜 F G) {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- For the charts pulled back along a homeomorphism `e`, the derivative of a map `f` into the
source is the derivative of `e ∘ f`. -/
theorem mfderiv_pullback (e : M' ≃ₜ M) [ChartedSpace H M] (f : N → M') (y : N) :
    letI := e.chartedSpacePullback (H := H)
    (mfderiv J I f y : F →L[𝕜] E) = (mfderiv J I (e ∘ f) y : F →L[𝕜] E) := by
  let _ := e.chartedSpacePullback (H := H)
  have key : ∀ L : TangentSpace J y →L[𝕜] E,
      HasMFDerivAt J I f y L ↔ HasMFDerivAt J I (e ∘ f) y L := fun L ↦
    (hasMFDerivWithinAt_univ.symm.trans (e.hasMFDerivWithinAt_pullback_iff I J)).trans
      hasMFDerivWithinAt_univ
  by_cases h : MDifferentiableAt J I (e ∘ f) y
  · exact ((key _).2 h.hasMFDerivAt).mfderiv
  · have h' : ¬ MDifferentiableAt J I f y := fun hf ↦
      h ((key _).1 hf.hasMFDerivAt).mdifferentiableAt
    rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt h']
    rfl

/-- For the charts pulled back along a homeomorphism `e`, the derivative of `e` is the
identity. -/
theorem mfderiv_pullback_self (e : M' ≃ₜ M) [ChartedSpace H M] (x : M') :
    letI := e.chartedSpacePullback (H := H)
    (mfderiv I I e x : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E := by
  let _ := e.chartedSpacePullback (H := H)
  have h := e.mfderiv_pullback I I (id : M' → M') x
  rw [mfderiv_id] at h
  exact h.symm

/-- For the charts pulled back along a homeomorphism `e`, the derivative at `x` of a map `h` out
of the source is the derivative at `e x` of `h ∘ e.symm`, when that map is differentiable. -/
theorem mfderiv_comp_pullback (e : M' ≃ₜ M) [ChartedSpace H M] (h : M' → N) (x : M')
    (hh : MDifferentiableAt I J (h ∘ e.symm) (e x)) :
    letI := e.chartedSpacePullback (H := H)
    (mfderiv I J h x : E →L[𝕜] F) = (mfderiv I J (h ∘ e.symm) (e x) : E →L[𝕜] F) := by
  let _ := e.chartedSpacePullback (H := H)
  have he : MDifferentiableAt I I e x := (e.contMDiff_pullback I 1).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp x hh he
  have h2 : (h ∘ e.symm) ∘ e = h := funext fun z ↦ congrArg h (e.symm_apply_apply z)
  rw [h2] at h1
  refine h1.trans ?_
  show (mfderiv I J (h ∘ e.symm) (e x) : E →L[𝕜] F).comp (mfderiv I I e x : E →L[𝕜] E) = _
  rw [e.mfderiv_pullback_self I x]
  rfl

end Homeomorph
