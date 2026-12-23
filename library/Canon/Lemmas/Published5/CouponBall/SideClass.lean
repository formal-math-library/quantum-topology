/-
The class of the ball without the coupon that extends the class of a standard sphere.
-/
import Canon.Lemmas.AlgebraicTopology.WindingClassMap
import Canon.Lemmas.Published5.CouponBall.Side

/-!
# The class of a ball with one coupon

The classes of the maps `side` of the ball without the coupon add up to a class which restricts to
the class of the standard decorated sphere.

## Main definitions and results

* `Published5.CouponModel.sideClass`: the class, on a space mapped to the ball without the coupon.
* `Published5.CouponModel.map_sideClass`: its restriction to the sphere.
-/

open AlgebraicTopology CGP CGP.DecoratedSurface BordismB Set

noncomputable section

namespace Published5.CouponModel

universe v

variable {X : Type} {A : Type v} [TopologicalSpace X] [AddCommGroup A] {n : ℕ} (κ : C(X, ℝ × ℝ × ℝ))
  (hκ : ∀ x, radius (κ x) ≤ 1 ∧ κ x ∉ graphSet n)

/-- The direction of the function of the ball given by the first and another marked point. -/
def sideMap (k : Fin n) (hk : (k : ℕ) ≠ 0) : C(X, Circle) :=
  Circle.unitVectorMap
    (fun x => side (IsStandardSphere.point n 0).1 (IsStandardSphere.point n k).1 (κ x))
    ((continuous_side _ _).comp κ.continuous)
    fun x h => (hκ x).2 (mem_graphSet_of_side_eq_zero hk (hκ x).1 h)

/-- The class given by values `t k`: the sum over `k ≠ 0` of the classes with the values `t k` of
the directions. -/
def sideClass (T : Set X) (hT : T.Subsingleton) (t : Fin n → A) :
    relativeCohomology ℤ X A T 1 :=
  ∑ k : Fin n, if h : (k : ℕ) = 0 then 0 else windingClass ℤ (sideMap κ hκ k h) T hT (t k)

/-- **The restriction of the class to the sphere** is the class of the standard sphere with the same
values. -/
theorem map_sideClass {P : Set (ClosedOrientedManifold.sphere 2).carrier}
    (hP : ∀ k : Fin n, IsStandardSphere.point n k ∈ P) (j : C(↥Pᶜ, X))
    (hj : ∀ x, κ (j x) = spherePoint 0 1 x.1) {T : Set X} (hT : T.Subsingleton) {T₀ : Set ↥Pᶜ}
    (hT₀ : T₀.Subsingleton) (hm : MapsTo j T₀ T) (t : Fin n → A) :
    relativeCohomology.map ℤ A 1 j hm (sideClass κ hκ T hT t) =
      anchoredClass P (fun k : Fin n => IsStandardSphere.point n k)
        (fun _ => IsStandardSphere.point_apply_one _ _)
        (fun _ _ h => Fin.ext (IsStandardSphere.point_injective _ h)) hP T₀ hT₀ t := by
  unfold anchoredClass
  rw [sideClass, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : (k : ℕ) = 0
  · rw [dif_pos hk, dif_pos hk, map_zero]
  · rw [dif_neg hk, dif_neg hk, relativeCohomology.map_windingClass ℤ j hm _ hT hT₀, pairClass]
    congr 1
    ext1 x
    have h0 : IsStandardSphere.point n 0 ≠ IsStandardSphere.point n k := fun e =>
      hk (IsStandardSphere.point_injective n e).symm
    have h1 := (congrArg (side _ _) (hj x)).trans (side_one
      (IsStandardSphere.point_apply_one n 0) (IsStandardSphere.point_apply_one n k) h0 x.1)
    have h2 := fun h => (hκ (j x)).2 (mem_graphSet_of_side_eq_zero hk (hκ _).1 h)
    exact Circle.unitVector_congr h1 h2 (h1 ▸ h2)

end Published5.CouponModel
