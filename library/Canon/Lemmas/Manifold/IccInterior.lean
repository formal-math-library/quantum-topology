/-
The interior and the boundary of the closed unit interval as a manifold with boundary.
-/
import Canon.Lemmas.Manifold.IccCurve

/-!
# The interior and the boundary of the closed unit interval

The closed interval `Set.Icc (0 : ℝ) 1` is a manifold with boundary modelled on the half-line.
Its boundary points are the points `0` and `1`, and its interior is the set of the points strictly
between `0` and `1`.
-/

open Set
open scoped Manifold

namespace Manifold

/-- The interior of the closed unit interval, as a manifold with boundary, is the set of its
points strictly between `0` and `1`. -/
theorem interior_Icc_eq_setOf :
    (𝓡∂ 1).interior (Icc (0 : ℝ) 1) = {t : Icc (0 : ℝ) 1 | 0 < (t : ℝ) ∧ (t : ℝ) < 1} :=
  Set.ext fun t => mem_interior_Icc_iff t

/-- The boundary points of the closed unit interval, as a manifold with boundary, are `0` and
`1`. -/
theorem mem_boundary_Icc_iff (t : Icc (0 : ℝ) 1) :
    t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  rw [boundary_Icc, mem_insert_iff, mem_singleton_iff]
  exact or_congr Subtype.ext_iff Subtype.ext_iff

end Manifold
