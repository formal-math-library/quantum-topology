/-
Relative classes represented by forms, read on simplices smooth on the closed simplex.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothHomology
import Canon.Lemmas.Manifold.CornerSimplices.NullIntegrals
import Canon.FurtherNotions.FramingNumber.RepresentsClass

/-!
# Periods over simplices which leave the boundary transversally

A form represents a relative class if its integrals over relative cycles are the values of the
class.  The relative cycles may be those of all simplices which are smooth on the closed standard
simplex: the flattening of such a cycle extends to an open set, with values in the manifold, and has
the same integrals and the same values.

## Main results

* `ComparisonTheorems.FramingNumber.representsClass_iff_closedSmoothChains`
-/

open AlgebraicTopology Manifold Manifold.DeRhamPeriods SingularSubdivision
open scoped ContDiff

universe u

namespace ComparisonTheorems.FramingNumber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {q : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
  {c : relativeCohomology ℤ M ℤ (I.boundary M) q}

/-- **Forms that represent a relative class, with simplices smooth on the closed simplex.**  A form
represents the class exactly when its integral over every relative cycle of simplices smooth on the
closed standard simplex, which may leave the boundary transversally, is the value of the class. -/
theorem representsClass_iff_closedSmoothChains :
    RepresentsClass I η c ↔ IsSmoothForm I η ∧ ∀ z ∈ closedSmoothChains I M q,
      ∀ hz : (chainEquiv (TopCat.of M) q).symm z ∈ relativeCycles M (I.boundary M) q,
        formIntegral I η z =
          relativeCohomology.evalChain ℤ ℤ ((chainEquiv (TopCat.of M) q).symm z) hz c := by
  have hs (d : SmoothSimplex I M q →₀ ℤ) :
      toSingularChain q d = (chainEquiv (TopCat.of M) q).symm (toSChain q d) :=
    ((LinearEquiv.symm_apply_eq _).2 (chainEquiv_toSingularChain d).symm).symm
  refine and_congr_right fun _ => ⟨fun h z hz hzr => ?_, fun h d hd => ?_⟩
  · obtain ⟨d, hd⟩ := exists_toSChain_eq (flattenChain_mem_smoothChains hz)
    have hzr' : IsRelCycle (I.boundary M) q z := by
      have h' := mem_relativeCycles_iff_isRelCycle.1 hzr
      rwa [show chainEquiv (TopCat.of M) q ((chainEquiv (TopCat.of M) q).symm z) = z from
        (chainEquiv (TopCat.of M) q).apply_symm_apply z] at h'
    have hdr : (chainEquiv (TopCat.of M) q).symm (flattenChain M q z) ∈
        relativeCycles M (I.boundary M) q := mem_relativeCycles_iff_isRelCycle.2 <| by
      rw [show chainEquiv (TopCat.of M) q ((chainEquiv (TopCat.of M) q).symm
        (flattenChain M q z)) = flattenChain M q z from
          (chainEquiv (TopCat.of M) q).apply_symm_apply _]
      exact hzr'.flattenChain
    have h₁ := h d
    simp only [hs, ← formIntegral_toSChain, hd] at h₁
    rw [← formIntegral_flattenChain hz, h₁ hdr]
    exact congrArg Int.cast (evalChain_flattenChain hzr' hzr hdr c)
  · have h₁ := h (toSChain q d) (smoothChains_le_closedSmoothChains (toSChain_mem d))
    simp only [← hs, formIntegral_toSChain] at h₁
    exact h₁ hd

end ComparisonTheorems.FramingNumber
