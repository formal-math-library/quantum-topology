/-
The limit of a form on pairs at points with given relative positions.
-/
import Canon.Lemmas.Supplements.BVBFV.CollapseLimit
import Canon.FieldTheoryResults.BVBFV.BulkFace.RelativePositions

/-!
# The limit at points with given relative positions

The relative positions of points that come together are linear functions of their coordinates, so
the limit of a form on pairs at two of them is the limit form of an edge at their difference.

## Main definitions

* `Supplements.relativePoint a`: one relative position as a linear map.

## Main results

* `Supplements.tendsto_pullback_collapsingPoints`: **the limit.**

This file contains lemmas and auxiliary definitions only.
-/

open Filter
open scoped Manifold Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

open _root_.BVBFV _root_.QuantisationTheory.BVBFV

variable {n m j : ℕ}

/-- One of the relative positions, as a linear map. -/
def relativePoint : Fin (j + 2) → RelativePositions n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.cons 0 fun a => LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun i =>
        u (Fin.cast (Nat.succ_mul j (n + 1)) (finProdFinEquiv (a, i)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The linear map has the relative position as its value. -/
@[simp] theorem relativePoint_apply (a : Fin (j + 2)) (u : RelativePositions n j) :
    relativePoint a u = relativePoints u a := by
  obtain rfl | ⟨a, rfl⟩ := a.eq_zero_or_eq_succ <;> rfl

variable {P : PolarisedManifold n} {η : P.PairForm m} {x : P.M}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ}

/-- **The limit of a form on pairs at two of the points that come together.** -/
theorem tendsto_pullback_collapsingPoints (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (hα : IsClusterEdgeLimit η x α) {u : RelativePositions n j} {a b : Fin (j + 2)}
    (hu : relativePoints u a ≠ relativePoints u b) :
    Tendsto (fun t => (show (EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j)
        [⋀^Fin m]→L[ℝ] ℝ from
        Manifold.pullback 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j)
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (fun z => (collapsingPoints x t z a, collapsingPoints x t z b)) η (0, u)))
      (𝓝[>] 0)
      (𝓝 ((α (relativePoints u b - relativePoints u a)).compContinuousLinearMap
        ((ContinuousLinearMap.fst ℝ _ _).prod
          ((relativePoint b - relativePoint a).comp (ContinuousLinearMap.snd ℝ _ _))))) := by
  have h := tendsto_pullback_collapse hx hα (relativePoint a) (relativePoint b) (u := u)
    (by simpa using hu)
  simp only [linearPoint, relativePoint_apply] at h
  exact h

end Supplements
