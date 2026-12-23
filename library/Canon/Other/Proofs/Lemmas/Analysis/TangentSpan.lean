import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Differentials on the span of a tangent cone

On the linear span of the tangent cone of a set, the differential of a map within the set is
unique, maps into the span of the tangent cone of the target, and obeys the chain rule, although
the set itself need not have unique derivatives.
-/

open Set Filter Topology

namespace Canon

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set V} {t : Set W} {x : V}
  {f f₁ : V → W} {f' f₁' : V →L[ℝ] W} {g : W → Z}

/-- The differential of a map between two sets maps tangent spans to tangent spans. -/
theorem HasFDerivWithinAt.mapsTo_span_tangentConeAt (hf : HasFDerivWithinAt f f' s x)
    (hst : MapsTo f s t) {v : V} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ s x)) :
    f' v ∈ Submodule.span ℝ (tangentConeAt ℝ t (f x)) := by
  refine (Submodule.map_span_le (f' : V →ₗ[ℝ] W) _ _).2 (fun w hw => ?_) ⟨v, hv, rfl⟩
  exact Submodule.subset_span (tangentConeAt_mono hst.image_subset (hf.mapsTo_tangent_cone hw))

/-- Two differentials within a set agree on its tangent span. -/
theorem HasFDerivWithinAt.eqOn_span_tangentConeAt (hf : HasFDerivWithinAt f f' s x)
    (hf₁ : HasFDerivWithinAt f f₁' s x) :
    EqOn f' f₁' (Submodule.span ℝ (tangentConeAt ℝ s x) : Set V) :=
  LinearMap.eqOn_span (f := (f' : V →ₗ[ℝ] W)) (g := (f₁' : V →ₗ[ℝ] W))
    fun _ hv => hf.unique_on hf₁ hv

/-- A differential within a set agrees on its tangent span with `fderivWithin`. -/
theorem HasFDerivWithinAt.fderivWithin_apply (hf : HasFDerivWithinAt f f' s x) {v : V}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ s x)) : fderivWithin ℝ f s x v = f' v :=
  HasFDerivWithinAt.eqOn_span_tangentConeAt hf.differentiableWithinAt.hasFDerivWithinAt hf hv

/-- The chain rule for the differentials within sets, on the tangent span. -/
theorem fderivWithin_comp_apply (hg : DifferentiableWithinAt ℝ g t (f x))
    (hf : DifferentiableWithinAt ℝ f s x) (hst : MapsTo f s t) {v : V}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ s x)) :
    fderivWithin ℝ (g ∘ f) s x v = fderivWithin ℝ g t (f x) (fderivWithin ℝ f s x v) :=
  HasFDerivWithinAt.fderivWithin_apply
    (hg.hasFDerivWithinAt.comp x hf.hasFDerivWithinAt hst) hv

/-- The differential within a set of a map that is the identity near the point fixes the tangent
span. -/
theorem fderivWithin_apply_of_eventuallyEq_id {h : V → V} (hh : h =ᶠ[𝓝[s] x] id) (hx : h x = x)
    {v : V} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ s x)) :
    fderivWithin ℝ h s x v = v :=
  HasFDerivWithinAt.fderivWithin_apply
    ((hasFDerivWithinAt_id x s).congr_of_eventuallyEq hh hx) hv

end Canon
