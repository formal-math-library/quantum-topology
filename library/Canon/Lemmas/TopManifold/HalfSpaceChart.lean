/-
Coordinates of the closed half-space: the coordinate of index `0` replaced or clamped.
-/
import Canon.Lemmas.TopManifold.Corner
import Canon.TopManifold.Submanifold

/-!
# The coordinate of index `0` of the closed half-space

The closed half-space of `ℝⁿ` is cut out by its coordinate of index `0`.  Charts that unfold a
manifold with boundary along its boundary change this coordinate only; this file collects what
they need about `TopManifold.setZeroth`, which replaces the coordinate, and about the retraction
of `ℝⁿ` onto the closed half-space along it.

## Main definitions

* `TopManifold.clampZeroth`: replaces the coordinate of index `0` by its positive part; this is
  the retraction of `ℝⁿ` onto the closed half-space along the coordinate of index `0`.

## Main results

* `TopManifold.setZeroth_mem_coordPlane_iff`: for `k > 0` the coordinate of index `0` is free in
  the model plane of dimension `k`.
-/

open Set Topology

namespace TopManifold

variable {n : ℕ} [NeZero n]

/-- Replacing the coordinate of index `0` does not change the other coordinates. -/
theorem setZeroth_apply_of_ne (p : EuclideanSpace ℝ (Fin n)) (c : ℝ) {i : Fin n} (hi : i ≠ 0) :
    setZeroth p c i = p i := by
  simp [setZeroth, hi]

/-- For `k > 0` the coordinate of index `0` is free in the model plane of dimension `k`. -/
theorem setZeroth_mem_coordPlane_iff {k : ℕ} (hk : 0 < k) (p : EuclideanSpace ℝ (Fin n))
    (c : ℝ) : setZeroth p c ∈ coordPlane n k ↔ p ∈ coordPlane n k := by
  have hne : ∀ i : Fin n, k ≤ (i : ℕ) → i ≠ 0 := fun i hi h0 => by
    rw [h0] at hi
    exact absurd (lt_of_lt_of_le hk hi) (by simp)
  constructor
  · intro h i hi
    rw [← setZeroth_apply_of_ne p c (hne i hi)]
    exact h i hi
  · intro h i hi
    rw [setZeroth_apply_of_ne p c (hne i hi)]
    exact h i hi

/-- The point of the closed half-space obtained from a point of `ℝⁿ` by replacing the coordinate
of index `0` by its positive part. -/
noncomputable def clampZeroth (y : EuclideanSpace ℝ (Fin n)) : EuclideanHalfSpace n :=
  ⟨setZeroth y (max (y 0) 0), by
    rw [setZeroth_apply_zero]
    exact le_max_right _ _⟩

/-- The coordinate of index `0` of `clampZeroth y` is the positive part of that of `y`. -/
theorem clampZeroth_apply_zero (y : EuclideanSpace ℝ (Fin n)) :
    (clampZeroth y).1 0 = max (y 0) 0 :=
  setZeroth_apply_zero _ _

/-- Replacing the coordinate of index `0` by its positive part is continuous. -/
theorem continuous_clampZeroth :
    Continuous (clampZeroth : EuclideanSpace ℝ (Fin n) → EuclideanHalfSpace n) := by
  refine Continuous.subtype_mk ?_ _
  have h0 : Continuous fun y : EuclideanSpace ℝ (Fin n) => y 0 := by fun_prop
  exact continuous_setZeroth.comp (continuous_id.prodMk (h0.max continuous_const))

end TopManifold
