/-
Tests for the self-intersection number of an immersed surface.
-/
import Canon.Manifold.SelfIntersection
import Canon.Lemmas.Manifold.SelfIntersectionCancelling
import Canon.Lemmas.Manifold.SelfIntersectionSign

/-!
# Tests for `Manifold.selfIntersectionNumber`

* A double point is counted once although it gives two ordered pairs: twice the number is the
  sum over the ordered pairs.
* An injective map has number `0`.
* Reversing the surface changes nothing; reversing the 4-manifold changes the sign.
* The plane immersed in `ℝ⁴` with one double point, `(x, y) ↦ (x² - 1, y, x³ - x, x y)`, has
  number `-1`, and its mirror image has number `1`.
* The plane `(x, y) ↦ (x², y, x⁵ - 5x³ + 4x, x y)`, whose two double points have opposite signs,
  has number `0`.
-/

namespace Manifold
namespace SelfIntersectionSanity

open scoped Manifold
open Module Function

noncomputable section

section General

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

open scoped Classical in
/-- Twice the self-intersection number is the sum over the ordered pairs of distinct points. -/
theorem two_mul_selfIntersectionNumber (hA : finrank ℝ EA = 2) (oA : Orientation IA A)
    (oN : Orientation IN N) (g : A → N) :
    2 * selfIntersectionNumber oA oN g =
      ∑ᶠ p : A × A, if p.1 = p.2 then 0 else intersectionSign oA oA oN g g p.1 p.2 :=
  Int.mul_ediv_cancel' (two_dvd_finsum_intersectionSign_pair hA oA oN g)

/-- An injective map has self-intersection number `0`. -/
theorem selfIntersectionNumber_of_injective (oA : Orientation IA A) (oN : Orientation IN N)
    {g : A → N} (hg : Injective g) : selfIntersectionNumber oA oN g = 0 := by
  unfold selfIntersectionNumber
  rw [finsum_eq_zero_of_forall_eq_zero fun p => ?_]
  · rfl
  split_ifs with h
  · rfl
  · exact intersectionSign_of_ne fun he => h (hg he)

/-- Reversing the orientation of the surface changes nothing. -/
theorem selfIntersectionNumber_neg_source (oA : Orientation IA A) (oN : Orientation IN N)
    (g : A → N) : selfIntersectionNumber (-oA) oN g = selfIntersectionNumber oA oN g := by
  unfold selfIntersectionNumber
  congr 1
  refine finsum_congr fun p => ?_
  split_ifs with h
  · rfl
  · rw [intersectionSign_neg_left, intersectionSign_neg_right, neg_neg]

/-- Reversing the orientation of the 4-manifold changes the sign. -/
theorem selfIntersectionNumber_neg_target (hA : finrank ℝ EA = 2) (oA : Orientation IA A)
    (oN : Orientation IN N) (g : A → N) :
    selfIntersectionNumber oA (-oN) g = -selfIntersectionNumber oA oN g := by
  have h1 := two_mul_selfIntersectionNumber hA oA (-oN) g
  have h2 := two_mul_selfIntersectionNumber hA oA oN g
  have key : 2 * selfIntersectionNumber oA (-oN) g = -(2 * selfIntersectionNumber oA oN g) := by
    rw [h1, h2, ← finsum_neg_distrib]
    refine finsum_congr fun p => ?_
    split_ifs
    · rw [neg_zero]
    · exact intersectionSign_neg_target
  omega

end General

open WhitneyPlane

/-- The plane with one double point has self-intersection number `-1`. -/
theorem selfIntersectionNumber_whitneyPlane :
    selfIntersectionNumber oPlane oFour whitneyPlane = -1 := by
  unfold selfIntersectionNumber
  convert congrArg (fun z : ℤ => z / 2) finsum_intersectionSign_whitneyPlane using 4
  · split_ifs <;> rfl
  · norm_num

/-- Its mirror image has self-intersection number `1`. -/
theorem selfIntersectionNumber_whitneyPlane_mirror :
    selfIntersectionNumber oPlane (-oFour) whitneyPlane = 1 := by
  unfold selfIntersectionNumber
  convert congrArg (fun z : ℤ => z / 2) finsum_intersectionSign_whitneyPlane_neg using 4
  · split_ifs <;> rfl
  · norm_num

/-- Two double points of opposite sign cancel: the plane with two such points has number `0`. -/
theorem selfIntersectionNumber_cancellingPlane :
    selfIntersectionNumber oPlane oFour cancellingPlane = 0 := by
  unfold selfIntersectionNumber
  convert congrArg (fun z : ℤ => z / 2) (finsum_cancellingPlane id rfl) using 4
  · split_ifs <;> rfl
  · norm_num

end

end SelfIntersectionSanity
end Manifold
