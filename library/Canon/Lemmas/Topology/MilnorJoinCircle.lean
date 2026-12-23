import Canon.Topology.MilnorJoin
import Mathlib.Analysis.Complex.Circle

/-!
# A rotation-equivariant map from the universal space of the circle group

On Milnor's infinite join of the circle group, the product `t₀ g₀` of the first weight and the
first group coordinate is a continuous complex function, which the circle group, acting on the
complex plane by rotations, carries along: it vanishes where the weight does, and the group
coordinate, of absolute value one, is continuous elsewhere.

## Main definitions

* `MilnorJoin.circleCoord`: the map `x ↦ t₀(x) g₀(x)` from the infinite join of the circle
  group to the complex plane.
-/

open Filter Set Topology

namespace MilnorJoin

/-- The complex function `x ↦ t₀(x) g₀(x)` on the infinite join of the circle group: the first
group coordinate, scaled by the first weight. -/
noncomputable def circleCoord : C(MilnorJoin Circle, ℂ) where
  toFun x := (x.weight 0 : ℂ) * (x.coord 0 : ℂ)
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x.weight 0 = 0
    · have h0 : Tendsto (fun y : Point Circle => y.weight 0) (𝓝 x) (𝓝 0) :=
        hx ▸ (continuous_weight (G := Circle) 0).continuousAt
      have hval : (x.weight 0 : ℂ) * (x.coord 0 : ℂ) = 0 := by rw [hx]; simp
      rw [ContinuousAt, hval]
      refine squeeze_zero_norm (fun y => ?_) (tendsto_norm_zero.comp h0)
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
      rfl
    · have hU : {y : Point Circle | y.weight 0 ≠ 0} ∈ 𝓝 x := (isOpen_weight_ne_zero 0).mem_nhds hx
      have hc : ContinuousOn (fun y : Point Circle => (y.weight 0 : ℂ) * (y.coord 0 : ℂ))
          {y | y.weight 0 ≠ 0} :=
        (Complex.continuous_ofReal.comp (continuous_weight 0)).continuousOn.mul
          (continuous_subtype_val.comp_continuousOn (continuousOn_coord 0))
      exact hc.continuousAt hU

/-- The function `circleCoord` sends a point of the infinite join of the circle group to the product
of its weight and its coordinate at the index `0`. -/
theorem circleCoord_apply (x : MilnorJoin Circle) :
    circleCoord x = (x.weight 0 : ℂ) * (x.coord 0 : ℂ) :=
  rfl

/-- The map `x ↦ t₀(x) g₀(x)` commutes with the rotations. -/
theorem circleCoord_smul (g : Circle) (x : MilnorJoin Circle) :
    circleCoord (g • x) = g • circleCoord x := by
  rw [circleCoord_apply, circleCoord_apply, Circle.smul_def, smul_weight, smul_eq_mul]
  by_cases hx : x.weight 0 = 0
  · rw [hx]
    simp
  · rw [smul_coord_of_ne hx, Circle.coe_mul]
    ring

/-- The map `x ↦ t₀(x) g₀(x)` takes the vertex of a rotation to that rotation. -/
theorem circleCoord_vertex (g : Circle) : circleCoord (vertex g) = g := by
  rw [circleCoord_apply]
  simp [vertex]

end MilnorJoin
