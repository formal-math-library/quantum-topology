/-
Piecewise linear paths through a sequence of points indexed by the integers.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Piecewise linear paths

For a sequence of points `v k`, `k : ℤ`, of a real normed space, `Reidemeister.polyPath v` is the
piecewise linear path `ℝ → E` that is at `v k` at the integer time `k` and runs along the straight
segment from `v k` to `v (k + 1)` on `[k, k + 1]`.  A closed polygon with `m` vertices is the case
of a sequence of period `m`.

The file proves that the path is continuous, and that at every time it has the right derivative
`v (k + 1) - v k` of the edge that begins or continues there.
-/

namespace Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The piecewise linear path through the points `v k`, `k : ℤ`: at the time `x` it is the point
of the segment from `v ⌊x⌋` to `v (⌊x⌋ + 1)` that divides it in the ratio given by the fractional
part of `x`. -/
noncomputable def polyPath (v : ℤ → E) (x : ℝ) : E :=
  v ⌊x⌋ + Int.fract x • (v (⌊x⌋ + 1) - v ⌊x⌋)

/-- On the closed interval `[k, k + 1]` the path is the affine motion from `v k` to `v (k + 1)`;
this includes the right end point, where the next edge begins. -/
theorem polyPath_of_mem (v : ℤ → E) {k : ℤ} {x : ℝ} (h1 : (k : ℝ) ≤ x) (h2 : x ≤ k + 1) :
    polyPath v x = v k + (x - k) • (v (k + 1) - v k) := by
  rcases h2.lt_or_eq with h2 | h2
  · have hk : ⌊x⌋ = k := Int.floor_eq_iff.2 ⟨h1, h2⟩
    simp only [polyPath, Int.fract, hk]
  · have hk : ⌊x⌋ = k + 1 := by
      rw [h2]
      exact_mod_cast Int.floor_intCast (k + 1)
    have hf : Int.fract x = 0 := by
      rw [h2]
      exact_mod_cast Int.fract_intCast (k + 1)
    simp only [polyPath, hk, hf, zero_smul, add_zero]
    rw [h2]
    simp

/-- At an integer time the path is at the corresponding point. -/
@[simp] theorem polyPath_intCast (v : ℤ → E) (k : ℤ) : polyPath v k = v k := by
  rw [polyPath_of_mem v (le_refl _) (le_add_of_nonneg_right zero_le_one)]
  simp

/-- The path through a sequence of period `m` has period `m`. -/
theorem polyPath_add_intCast (v : ℤ → E) (m : ℤ) (hv : ∀ k, v (k + m) = v k) (x : ℝ) :
    polyPath v (x + m) = polyPath v x := by
  simp only [polyPath, Int.floor_add_intCast, Int.fract_add_intCast, hv]
  rw [show ⌊x⌋ + m + 1 = ⌊x⌋ + 1 + m from add_right_comm _ _ _, hv]

/-- At every time the path has a right derivative: the vector of the edge that begins or continues
there. -/
theorem hasDerivWithinAt_polyPath (v : ℤ → E) (x : ℝ) :
    HasDerivWithinAt (polyPath v) (v (⌊x⌋ + 1) - v ⌊x⌋) (Set.Ici x) x := by
  have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hg : HasDerivAt (fun y : ℝ => v ⌊x⌋ + (y - ⌊x⌋) • (v (⌊x⌋ + 1) - v ⌊x⌋))
      (v (⌊x⌋ + 1) - v ⌊x⌋) x := by
    have h3 : HasDerivAt (fun y : ℝ => y - (⌊x⌋ : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
    have h4 := h3.smul_const (v (⌊x⌋ + 1) - v ⌊x⌋)
    simpa using h4.const_add (v ⌊x⌋)
  refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hmem : Set.Icc x (⌊x⌋ + 1) ∈ nhdsWithin x (Set.Ici x) := Icc_mem_nhdsGE h2
    filter_upwards [hmem] with y hy
    exact polyPath_of_mem v (h1.trans hy.1) hy.2
  · exact polyPath_of_mem v h1 h2.le

/-- The path is continuous. -/
theorem continuous_polyPath (v : ℤ → E) : Continuous (polyPath v) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hg : ∀ k : ℤ, Continuous fun y : ℝ => v k + (y - k) • (v (k + 1) - v k) := fun k => by
    fun_prop
  have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have h2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hright : ContinuousWithinAt (polyPath v) (Set.Ici x) x :=
    (hasDerivWithinAt_polyPath v x).continuousWithinAt
  have hleft : ContinuousWithinAt (polyPath v) (Set.Iic x) x := by
    rcases h1.lt_or_eq with h1 | h1
    · refine ((hg ⌊x⌋).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · have hmem : Set.Icc (⌊x⌋ : ℝ) x ∈ nhdsWithin x (Set.Iic x) := Icc_mem_nhdsLE h1
        filter_upwards [hmem] with y hy
        exact polyPath_of_mem v hy.1 (hy.2.trans h2.le)
      · exact polyPath_of_mem v h1.le h2.le
    · have h3 : ((⌊x⌋ - 1 : ℤ) : ℝ) < x := by
        push_cast
        linarith
      have h4 : x ≤ ((⌊x⌋ - 1 : ℤ) : ℝ) + 1 := by
        push_cast
        exact sub_le_iff_le_add.1 (sub_le_sub h1.ge (by norm_num))
      refine ((hg (⌊x⌋ - 1)).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · have hmem : Set.Icc (((⌊x⌋ - 1 : ℤ) : ℝ)) x ∈ nhdsWithin x (Set.Iic x) :=
          Icc_mem_nhdsLE h3
        filter_upwards [hmem] with y hy
        exact polyPath_of_mem v hy.1 (hy.2.trans h4)
      · exact polyPath_of_mem v h3.le h4
  exact continuousAt_iff_continuous_left_right.2 ⟨hleft, hright⟩

end Reidemeister
