/-
Paths in the domain of an immersion.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Paths in the domain of an immersion

A continuous path in the domain of an immersion whose image is differentiable at a time is
differentiable at that time.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.exists_hasDerivWithinAt_of_comp`
-/

open Set Topology

namespace ComparisonTheorems.RibbonTangleFunctor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Paths through an immersion.** Let the derivative `L` of `g` at the point `q t₀` be injective
and let the path `q` be continuous at `t₀`.  If `g ∘ q` has a derivative at `t₀`, then so has `q`,
and `L` carries the second one to the first. -/
theorem exists_hasDerivWithinAt_of_comp {g : E → F} {q : ℝ → E} {s : Set ℝ} {t₀ : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t₀) {L : E →L[ℝ] F} (hg : HasStrictFDerivAt g L (q t₀))
    (hL : Function.Injective L) (hq : ContinuousWithinAt q s t₀) {w : F}
    (hw : HasDerivWithinAt (fun t => g (q t)) w s t₀) :
    ∃ k, HasDerivWithinAt q k s t₀ ∧ L k = w := by
  obtain ⟨A, hA⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.2 hL)
  let A' : F →L[ℝ] E := A.toContinuousLinearMap
  have h1 : HasStrictFDerivAt (fun x => A' (g x))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (q t₀) := by
    refine (A'.hasStrictFDerivAt.comp (q t₀) hg).congr_fderiv ?_
    ext x
    exact LinearMap.congr_fun hA x
  have h2 : HasDerivWithinAt q (A' w) s t₀ := by
    have h3 := (A'.hasFDerivAt.comp_hasDerivWithinAt t₀ hw)
    have h4 := h1.to_localInverse.hasFDerivAt.comp_hasDerivWithinAt t₀ h3
    refine (h4.congr_of_eventuallyEq ?_ ?_)
    · filter_upwards [hq.eventually h1.eventually_left_inverse] with t ht using ht.symm
    · exact h1.eventually_left_inverse.self_of_nhds.symm
  refine ⟨_, h2, ?_⟩
  exact hs.eq_deriv _ (hg.hasFDerivAt.comp_hasDerivWithinAt t₀ h2) hw

end ComparisonTheorems.RibbonTangleFunctor
