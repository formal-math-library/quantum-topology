import Canon.Other.Proofs.Manifold.Triangulation
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Derivatives within a closed simplex

A closed simplex has no interior in the space of all coordinates, but on vectors parallel to it the
derivative within it of a map is determined, and is that of any differentiable extension.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem single_sub_mem_tangentConeAt {s : Finset V} {x : V → ℝ} (hx : x ∈ closedSimplex s)
    {v : V} (hv : v ∈ s) :
    Pi.single v (1 : ℝ) - x ∈ tangentConeAt ℝ (closedSimplex s) x := by
  refine mem_tangentConeAt_of_segment_subset ?_
  have hc : Convex ℝ (closedSimplex s) := fun p hp q hq a b ha hb hab =>
    ⟨convex_stdSimplex ℝ _ hp.1 hq.1 ha hb hab, fun w hw => by simp [hp.2 w hw, hq.2 w hw]⟩
  exact hc.segment_subset hx
    ⟨single_mem_stdSimplex ℝ v, fun w hw => Pi.single_eq_of_ne (fun h => hw (by rwa [h])) _⟩

/-- The vectors parallel to a simplex lie in the span of its tangent cone. -/
theorem parallel_mem_span_tangentConeAt {s : Finset V} {x : V → ℝ} (hx : x ∈ closedSimplex s)
    {w : V → ℝ} (hw0 : ∑ v, w v = 0) (hws : ∀ v ∉ s, w v = 0) :
    w ∈ Submodule.span ℝ (tangentConeAt ℝ (closedSimplex s) x) := by
  have : w = ∑ v, w v • (Pi.single v (1 : ℝ) - x) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw0, zero_smul, sub_zero]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases hv : v ∈ s
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (single_sub_mem_tangentConeAt hx hv))
  · simp [hws v hv]

/-- Two derivatives within a simplex agree on the vectors parallel to it. -/
theorem hasFDerivWithinAt_closedSimplex_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (V → ℝ) → E} {L L' : (V → ℝ) →L[ℝ] E} {s : Finset V} {x : V → ℝ}
    (hx : x ∈ closedSimplex s) (h : HasFDerivWithinAt f L (closedSimplex s) x)
    (h' : HasFDerivWithinAt f L' (closedSimplex s) x) {w : V → ℝ} (hw0 : ∑ v, w v = 0)
    (hws : ∀ v ∉ s, w v = 0) : L w = L' w :=
  LinearMap.eqOn_span' (f := L.toLinearMap) (h.unique_on h')
    (parallel_mem_span_tangentConeAt hx hw0 hws)

/-- On vectors parallel to a simplex the derivative within it is that of any extension. -/
theorem mfderivWithin_closedSimplex_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f g : (V → ℝ) → M} {s : Finset V} {x : V → ℝ}
    (hx : x ∈ closedSimplex s) (hgf : EqOn g f (closedSimplex s))
    (hf : MDifferentiableAt 𝓘(ℝ, V → ℝ) I f x) {w : V → ℝ} (hw0 : ∑ v, w v = 0)
    (hws : ∀ v ∉ s, w v = 0) :
    mfderivWithin 𝓘(ℝ, V → ℝ) I g (closedSimplex s) x w = mfderiv 𝓘(ℝ, V → ℝ) I f x w := by
  have hL := (hf.hasMFDerivAt.hasMFDerivWithinAt (s := closedSimplex s)).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall hgf) (hgf hx)
  have h1 := hL.2
  have h2 := hL.mdifferentiableWithinAt.hasMFDerivWithinAt.2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id, inter_univ] at h1 h2
  exact hasFDerivWithinAt_closedSimplex_unique hx h2 h1 hw0 hws

end Canon

end
