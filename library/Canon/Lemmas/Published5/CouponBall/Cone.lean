/-
The cube carried into the ball by a map which sends vertical lines to rays from the centre.
-/
import Canon.CGP.Pants
import Canon.CGP.StandardSphere
import Canon.Lemmas.CGP.Pants.Chart
import Canon.Lemmas.CGP.UnitBall.Model

/-!
# The cone over the plane

The height of a point of the cube becomes its distance from the centre of the ball, and its
position in the square becomes a complex number, which is a point of the sphere `S² = ℂ ∪ {∞}` at
the scale of a sequence of `n` terms.  The real numbers from `-1` to `n + 2` are the points of the
centre line of the square.

## Main definitions and results

* `Published5.CouponModel.direction n`: the map of the square to the sphere.
* `Published5.CouponModel.cone n`: the map of the cube into the ball.
* `Published5.CouponModel.det3_fderiv_cone_pos`: it preserves the orientation.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set CGP CGP.DecoratedSurface

noncomputable section

namespace Published5.CouponModel

variable (n : ℕ)

/-- The first stereographic coordinate of the point of the sphere over a point of the square. -/
def coordA (q : ℝ × ℝ) : ℝ :=
  IsStandardSphere.scale n * ((n + 3) * q.2 - 2) - 1

/-- The second stereographic coordinate of the point of the sphere over a point of the square. -/
def coordB (q : ℝ × ℝ) : ℝ :=
  IsStandardSphere.scale n * (1 / 2 - q.1)

/-- The point of the sphere over a point `(x, y)` of the square: the complex number
`(n + 3) y - 1 + (1 / 2 - x) i`. -/
def direction (q : ℝ × ℝ) : (ClosedOrientedManifold.sphere 2).carrier :=
  ⟨stereoVector (coordA n q) (coordB n q), mem_sphere_zero_iff_norm.2 (norm_stereoVector _ _)⟩

/-- The map of the cube into the ball. -/
def cone (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  spherePoint 0 p.2.2 (direction n (p.1, p.2.1))

/-- The map of the cube in coordinates. -/
theorem cone_eq (p : ℝ × ℝ × ℝ) :
    cone n p = (2 * coordA n (p.1, p.2.1) * p.2.2 /
        (1 + (coordA n (p.1, p.2.1) ^ 2 + coordB n (p.1, p.2.1) ^ 2)),
      2 * coordB n (p.1, p.2.1) * p.2.2 /
        (1 + (coordA n (p.1, p.2.1) ^ 2 + coordB n (p.1, p.2.1) ^ 2)),
      2 * p.2.2 / (1 + (coordA n (p.1, p.2.1) ^ 2 + coordB n (p.1, p.2.1) ^ 2)) - p.2.2) := by
  have h : 1 + (coordA n (p.1, p.2.1) ^ 2 + coordB n (p.1, p.2.1) ^ 2) ≠ 0 := by positivity
  simp only [cone, spherePoint, direction, stereoVector_apply_zero, stereoVector_apply_one,
    stereoVector_apply_two]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    ring
  · simp only
    ring
  · simp only
    field_simp
    ring

/-- The map of the cube is smooth. -/
theorem contDiff_cone : ContDiff ℝ ∞ (cone n) := by
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => coordA n (p.1, p.2.1) := by
    unfold coordA
    fun_prop
  have hB : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => coordB n (p.1, p.2.1) := by
    unfold coordB
    fun_prop
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      1 + (coordA n (p.1, p.2.1) ^ 2 + coordB n (p.1, p.2.1) ^ 2) :=
    contDiff_const.add ((hA.pow 2).add (hB.pow 2))
  have hD0 : ∀ p : ℝ × ℝ × ℝ,
      1 + (coordA n (p.1, p.2.1) ^ 2 + coordB n (p.1, p.2.1) ^ 2) ≠ 0 := fun p => by positivity
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
  rw [show cone n = _ from funext (cone_eq n)]
  exact (((contDiff_const.mul hA).mul ht).div hD hD0).prodMk
    ((((contDiff_const.mul hB).mul ht).div hD hD0).prodMk
      (((contDiff_const.mul ht).div hD hD0).sub ht))

/-- A point of positive height goes to a point at this distance from the centre. -/
theorem sq_cone (p : ℝ × ℝ × ℝ) :
    (cone n p).1 ^ 2 + (cone n p).2.1 ^ 2 + (cone n p).2.2 ^ 2 = p.2.2 ^ 2 := by
  have h := sphere_sq_sum (direction n (p.1, p.2.1))
  simp only [cone, spherePoint, zero_add]
  linear_combination p.2.2 ^ 2 * h

/-- The points of the square have different directions. -/
theorem injective_direction : Function.Injective (direction n) := by
  intro q q' h
  obtain ⟨h1, h2⟩ := stereoVector_inj.1 (congrArg Subtype.val h)
  have hs := IsStandardSphere.scale_pos n
  have h3 : ((n : ℝ) + 3) * q.2 = (n + 3) * q'.2 := by
    simp only [coordA] at h1
    have := mul_left_cancel₀ hs.ne' (sub_left_injective h1)
    linarith
  have h4 : 1 / 2 - q.1 = 1 / 2 - q'.1 := mul_left_cancel₀ hs.ne' h2
  exact Prod.ext (by linarith) (mul_left_cancel₀ (by positivity) h3)

/-- The map of the cube is injective on the points of positive height. -/
theorem injOn_cone : InjOn (cone n) {p | 0 < p.2.2} := by
  intro p hp q hq h
  have hp' : 0 < p.2.2 := hp
  have hq' : 0 < q.2.2 := hq
  have h1 : p.2.2 = q.2.2 := by
    have := sq_cone n p
    rw [h, sq_cone] at this
    exact ((sq_eq_sq₀ hp'.le hq'.le).1 this.symm)
  have h2 : direction n (p.1, p.2.1) = direction n (q.1, q.2.1) := by
    simp only [cone, spherePoint, h1, Prod.mk.injEq, zero_add] at h
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hq'.ne' h.1
    · exact mul_left_cancel₀ hq'.ne' h.2.1
    · exact mul_left_cancel₀ hq'.ne' h.2.2
  obtain ⟨h3, h4⟩ := Prod.mk.inj (injective_direction n h2)
  exact Prod.ext h3 (Prod.ext h4 h1)

/-- The derivative of the map of the cube in a direction `(a, b, c)`. -/
theorem fderiv_cone (p : ℝ × ℝ × ℝ) (a b c : ℝ) :
    fderiv ℝ (cone n) p (a, b, c) =
      (let s := IsStandardSphere.scale n
      let A := coordA n (p.1, p.2.1)
      let B := coordB n (p.1, p.2.1)
      let D := 1 + (A ^ 2 + B ^ 2)
      let d := 2 * A * (s * ((n + 3) * b)) - 2 * B * (s * a)
      ((2 * (s * ((n + 3) * b)) * p.2.2 + 2 * A * c) / D - 2 * A * p.2.2 * d / D ^ 2,
        (-(2 * (s * a) * p.2.2) + 2 * B * c) / D - 2 * B * p.2.2 * d / D ^ 2,
        2 * c / D - 2 * p.2.2 * d / D ^ 2 - c)) := by
  have hl : HasDerivAt (fun t : ℝ => p + t • (a, b, c)) (a, b, c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a, b, c)).const_add p
  refine (((contDiff_cone n).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)).unique ?_
  have hx : HasDerivAt (fun t : ℝ => p.1 + t * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add p.1
  have hy : HasDerivAt (fun t : ℝ => p.2.1 + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add p.2.1
  have ht : HasDerivAt (fun t : ℝ => p.2.2 + t * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add p.2.2
  have hA : HasDerivAt (fun t : ℝ => coordA n (p.1 + t * a, p.2.1 + t * b))
      (IsStandardSphere.scale n * ((n + 3) * b)) 0 :=
    (((hy.const_mul ((n : ℝ) + 3)).sub_const 2).const_mul _).sub_const 1
  have hB : HasDerivAt (fun t : ℝ => coordB n (p.1 + t * a, p.2.1 + t * b))
      (-(IsStandardSphere.scale n * a)) 0 :=
    ((hx.const_sub (1 / 2)).const_mul _).congr_deriv (by ring)
  have hD := ((hA.pow 2).add (hB.pow 2)).const_add 1
  have hD0 : 1 + (coordA n (p.1 + 0 * a, p.2.1 + 0 * b) ^ 2 +
      coordB n (p.1 + 0 * a, p.2.1 + 0 * b) ^ 2) ≠ 0 := by positivity
  have h := ((((hA.const_mul 2).mul ht).div hD hD0).prodMk ((((hB.const_mul 2).mul ht).div hD
    hD0).prodMk (((ht.const_mul 2).div hD hD0).sub ht)))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp [cone_eq]
  · have hD1 : 1 + (coordA n (p.1, p.2.1) ^ 2 + coordB n (p.1, p.2.1) ^ 2) ≠ 0 := by positivity
    simp only [zero_mul, add_zero, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    all_goals
      simp only
      field_simp
      ring

/-- The map of the cube preserves the orientation at the points of positive height. -/
theorem det3_fderiv_cone_pos {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.2) :
    0 < det3 (fderiv ℝ (cone n) p (1, 0, 0)) (fderiv ℝ (cone n) p (0, 1, 0))
      (fderiv ℝ (cone n) p (0, 0, 1)) := by
  rw [fderiv_cone, fderiv_cone, fderiv_cone]
  have hs := IsStandardSphere.scale_pos n
  have hD : 0 < 1 + (coordA n (p.1, p.2.1) ^ 2 + coordB n (p.1, p.2.1) ^ 2) := by positivity
  refine lt_of_lt_of_eq (show 0 < 4 * p.2.2 ^ 2 * IsStandardSphere.scale n ^ 2 * (n + 3) /
    (1 + (coordA n (p.1, p.2.1) ^ 2 + coordB n (p.1, p.2.1) ^ 2)) ^ 2 by positivity) ?_
  simp only [det3]
  field_simp
  ring

end Published5.CouponModel
