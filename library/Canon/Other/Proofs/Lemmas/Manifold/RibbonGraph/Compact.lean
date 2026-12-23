import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph

/-!
# Ribbon graphs are compact

The cores and coupons of an embedded ribbon graph cover a compact set.

## Main results

* `Canon.EmbeddedRibbonGraph.isCompact_image`
-/

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A ribbon graph covers a compact set. -/
lemma EmbeddedRibbonGraph.isCompact_image {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (T : EmbeddedRibbonGraph κ Coupon I M) : IsCompact T.image := by
  refine (isCompact_iUnion fun e => ?_).union (isCompact_iUnion fun c =>
    isCompact_Icc.image (T.smooth_coupon c).continuous)
  rcases e with i | i
  · show IsCompact ((fun t => (T.loop i t).proj) '' univ)
    rw [image_univ, ← Periodic.image_Icc (fun t => congrArg (fun q => q.proj)
      (T.isFramedLinkBand.periodic i t)) one_pos 0]
    exact isCompact_Icc.image (T.isFramedLinkBand.contMDiff_proj i).continuous
  · exact isCompact_Icc.image_of_continuousOn
      ((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp_contMDiffOn
        (T.smooth_edge i)).continuousOn

end Canon
