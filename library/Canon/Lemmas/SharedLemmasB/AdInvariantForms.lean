/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Algebra.Lie.AdInvariantForm
import Canon.Lemmas.SharedLemmasB.AdjointInvariance

/-!
# Forms invariant under a Lie group and ad-invariant forms

A bilinear form on the Lie algebra of a Lie group that is invariant under the adjoint action of the
group, `Gauge.IsInvariantUnderAdjointAction`, is ad-invariant, `LinearMap.BilinForm.IsAdInvariant`.
For a connected group the two agree.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.AdInvariantForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*}
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [LieGroup I (minSmoothness ℝ 3) G] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

/-- A form that is invariant under the adjoint action of the group is ad-invariant. -/
theorem isAdInvariant (hB : Gauge.IsInvariantUnderAdjointAction I G B) : B.IsAdInvariant := by
  obtain ⟨g, -, hg⟩ := AdjointInvariance.exists_bracket_eq I G
  exact (AdjointInvariance.isInvariantForm_iff hg).1 (AdjointInvariance.isInvariantForm hg hB)

/-- For a connected group the forms that are invariant under its adjoint action are the ad-invariant
ones. -/
theorem isInvariantUnderAdjointAction_iff [PreconnectedSpace G] :
    Gauge.IsInvariantUnderAdjointAction I G B ↔ B.IsAdInvariant := by
  obtain ⟨g, -, hg⟩ := AdjointInvariance.exists_bracket_eq I G
  exact (AdjointInvariance.isInvariantUnderAdjointAction_iff hg).trans
    (AdjointInvariance.isInvariantForm_iff hg)

end SharedLemmasB.AdInvariantForms
