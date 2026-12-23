import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.Calculus.TangentCone.DimOne

/-!
# Tangent spans of subsets of normed spaces

The tangent span of a set at a point is the span of its tangent cone there.
Velocities of curves in a set belong to its tangent span, maps that are constant on the set have
differentials that vanish there, and differentiable maps carry tangent spans to tangent spans.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {S : Set V} {p : V}

/-- A differential of a map sending `S` into `T` sends tangent span into tangent span. -/
theorem tangentSpan_le_comap {T : Set W} {f : V → W} {f' : V →L[ℝ] W}
    (hf : HasFDerivWithinAt f f' S p) (hmaps : MapsTo f S T) :
    Submodule.span ℝ (tangentConeAt ℝ S p) ≤
      (Submodule.span ℝ (tangentConeAt ℝ T (f p))).comap f'.toLinearMap :=
  Submodule.span_le.2 fun _ hv =>
    Submodule.subset_span (tangentConeAt_mono hmaps.image_subset (hf.mapsTo_tangent_cone hv))

/-- A differential of a map that is constant on `S` near `p` vanishes on the tangent span. -/
theorem tangentSpan_le_ker {f : V → W} {f' : V →L[ℝ] W} (hf : HasFDerivAt f f' p)
    (hconst : ∀ᶠ q in 𝓝[S] p, f q = f p) : Submodule.span ℝ (tangentConeAt ℝ S p) ≤ LinearMap.ker f'.toLinearMap := by
  refine Submodule.span_le.2 fun v hv => ?_
  have h0 : HasFDerivWithinAt f (0 : V →L[ℝ] W) S p :=
    (hasFDerivWithinAt_const (f p) p S).congr_of_eventuallyEq hconst rfl
  simpa using hf.hasFDerivWithinAt.unique_on h0 hv

/-- The velocity of a curve lying in `S` is in the tangent span. -/
theorem mem_tangentSpan_of_hasDerivWithinAt {γ : ℝ → V} {v : V} {A : Set ℝ} {a : ℝ}
    (hγ : HasDerivWithinAt γ v A a) (hA : AccPt a (𝓟 A)) (hmaps : MapsTo γ A S) :
    v ∈ Submodule.span ℝ (tangentConeAt ℝ S (γ a)) := by
  have h1 : (1 : ℝ) ∈ Submodule.span ℝ (tangentConeAt ℝ A a) := by
    refine Submodule.subset_span ?_
    rw [tangentConeAt_eq_univ hA]
    exact mem_univ _
  simpa using tangentSpan_le_comap hγ.hasFDerivWithinAt hmaps h1

/-- The velocity of a curve lying in `S` near a parameter is in the tangent span. -/
theorem mem_tangentSpan_of_eventually {γ : ℝ → V} {v : V} {a : ℝ} (hγ : HasDerivAt γ v a)
    (hmem : ∀ᶠ u in 𝓝 a, γ u ∈ S) : v ∈ Submodule.span ℝ (tangentConeAt ℝ S (γ a)) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 hmem
  refine mem_tangentSpan_of_hasDerivWithinAt (A := Ioo (a - ε) (a + ε)) hγ.hasDerivWithinAt ?_
    fun u hu => hsub (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hu.1, hu.2])
  rw [accPt_iff_frequently_nhdsNE]
  exact ((eventually_nhdsWithin_of_eventually_nhds
    (Ioo_mem_nhds (by linarith) (by linarith) : Ioo (a - ε) (a + ε) ∈ 𝓝 a)).frequently)

end Canon
