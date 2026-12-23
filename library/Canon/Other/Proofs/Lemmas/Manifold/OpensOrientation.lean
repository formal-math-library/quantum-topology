import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The orientation of an open subset at a point

At each of its points an open subset has the orientation of the whole manifold.
-/

noncomputable section

open scoped Manifold

namespace Canon

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- On an open subset the orientation is that of the whole manifold. -/
theorem ManifoldOrientation.orient_restrict (o : ManifoldOrientation I M)
    (U : TopologicalSpace.Opens M) (x : U) : (o.restrict U).orient x = o.orient x.val := by
  have h := ManifoldOrientation.isOrientationPreserving_restrict o U x
  rw [show differential I I (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ E from
    mfderiv_subtypeVal_opens U x] at h
  exact (preservesOrientation_id _).unique h

end Canon

end
