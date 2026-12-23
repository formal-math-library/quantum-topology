/-
A solid torus of revolution in three-space and its homeomorphism with the product of a disc and
a circle.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Homeomorph.Defs

/-!
# The solid torus of revolution

In `ℂ × ℝ`, a copy of three-space, the points at distance at most `1` from the circle of radius
`2` in the plane `t = 0` form a solid torus. The homeomorphism with `D² × S¹`, where `D²` is the
closed unit disc of `ℂ`, sends `(z, t)` to the pair of `(‖z‖ - 2) + t i` and `z / ‖z‖`; the circle
of radius `2` corresponds to `{0} × S¹`.

## Main definitions and results

* `Manifold3.RevolutionTorus.solidTorus`, `Manifold3.RevolutionTorus.centreCircle`: the solid
  torus of revolution and its central circle, as subsets of `ℂ × ℝ`.
* `Manifold3.RevolutionTorus.homeomorph`: the homeomorphism with `D² × S¹`.
* `Manifold3.RevolutionTorus.homeomorph_fst_eq_zero_iff`: the central circle is the set of points
  sent to `{0} × S¹`.
-/

namespace Manifold3.RevolutionTorus

open Set Metric

/-- The solid torus of revolution: the points of `ℂ × ℝ` at distance at most `1` from the circle
of radius `2` about the origin in the plane `t = 0`. -/
def solidTorus : Set (ℂ × ℝ) := {y | (‖y.1‖ - 2) ^ 2 + y.2 ^ 2 ≤ 1}

/-- The central circle of the solid torus of revolution: the circle of radius `2` about the origin
in the plane `t = 0`. -/
def centreCircle : Set (ℂ × ℝ) := {y | ‖y.1‖ = 2 ∧ y.2 = 0}

/-- A point of the solid torus of revolution lies at distance at least `1` from the axis. -/
theorem one_le_norm_of_mem {y : ℂ × ℝ} (hy : y ∈ solidTorus) : 1 ≤ ‖y.1‖ := by
  have h : (‖y.1‖ - 2) ^ 2 + y.2 ^ 2 ≤ 1 := hy
  nlinarith [sq_nonneg y.2, sq_nonneg (‖y.1‖ - 1), norm_nonneg y.1]

/-- The complex number `a + b i` has norm at most `1` if `a² + b² ≤ 1`. -/
theorem norm_mk_le_one {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) : ‖(⟨a, b⟩ : ℂ)‖ ≤ 1 := by
  have h2 : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_mk]
    nlinarith
  nlinarith [norm_nonneg (⟨a, b⟩ : ℂ)]

/-- The direction `z / ‖z‖` of a non-zero complex number, a point of the circle. -/
noncomputable def direction (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]⟩

/-- The direction of `z`, as a complex number, is `z / ‖z‖`. -/
theorem coe_direction (z : ℂ) (hz : z ≠ 0) : (direction z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

/-- A point of the solid torus of revolution does not lie on the axis. -/
theorem ne_zero_of_mem {y : ℂ × ℝ} (hy : y ∈ solidTorus) : y.1 ≠ 0 := by
  have h := one_le_norm_of_mem hy
  intro h0
  rw [h0, norm_zero] at h
  linarith

/-- The map `(z, t) ↦ ((‖z‖ - 2) + t i, z / ‖z‖)` from the solid torus of revolution to
`D² × S¹`. -/
noncomputable def toModel (y : solidTorus) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨⟨‖y.1.1‖ - 2, y.1.2⟩, mem_closedBall_zero_iff.mpr (norm_mk_le_one y.2)⟩,
    direction y.1.1 (ne_zero_of_mem y.2))

/-- For `w` in the closed unit disc, `2 + Re w` is positive. -/
theorem two_add_re_pos (w : closedBall (0 : ℂ) 1) : 0 < 2 + (w : ℂ).re := by
  have h1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
  have h2 := Complex.abs_re_le_norm (w : ℂ)
  have h3 := neg_abs_le (w : ℂ).re
  linarith

/-- The distance from the axis of the point of `(w, u)` is `2 + Re w`. -/
theorem norm_ofModel_fst (x : closedBall (0 : ℂ) 1 × Circle) :
    ‖((2 + (x.1 : ℂ).re : ℝ) : ℂ) * (x.2 : ℂ)‖ = 2 + (x.1 : ℂ).re := by
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (two_add_re_pos x.1)]

/-- The map `(w, u) ↦ ((2 + Re w) u, Im w)` from `D² × S¹` to the solid torus of revolution. -/
noncomputable def ofModel (x : closedBall (0 : ℂ) 1 × Circle) : solidTorus :=
  ⟨(((2 + (x.1 : ℂ).re : ℝ) : ℂ) * (x.2 : ℂ), (x.1 : ℂ).im), by
    show (‖((2 + (x.1 : ℂ).re : ℝ) : ℂ) * (x.2 : ℂ)‖ - 2) ^ 2 + (x.1 : ℂ).im ^ 2 ≤ 1
    rw [norm_ofModel_fst]
    have h1 : ‖(x.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.1.2
    have h2 : ‖(x.1 : ℂ)‖ ^ 2 = (x.1 : ℂ).re ^ 2 + (x.1 : ℂ).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg (x.1 : ℂ)]⟩

/-- The map `ofModel` is a left inverse of `toModel`. -/
theorem ofModel_toModel (y : solidTorus) : ofModel (toModel y) = y := by
  apply Subtype.ext
  have hy : (‖y.1.1‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (ne_zero_of_mem y.2)
  refine Prod.ext ?_ rfl
  show ((2 + (‖y.1.1‖ - 2) : ℝ) : ℂ) * (y.1.1 / (‖y.1.1‖ : ℂ)) = y.1.1
  rw [show (2 + (‖y.1.1‖ - 2) : ℝ) = ‖y.1.1‖ by ring]
  field_simp

/-- The map `ofModel` is a right inverse of `toModel`. -/
theorem toModel_ofModel (x : closedBall (0 : ℂ) 1 × Circle) : toModel (ofModel x) = x := by
  have hpos := two_add_re_pos x.1
  refine Prod.ext (Subtype.ext ?_) (Circle.ext ?_)
  · show (⟨‖((2 + (x.1 : ℂ).re : ℝ) : ℂ) * (x.2 : ℂ)‖ - 2, (x.1 : ℂ).im⟩ : ℂ) = (x.1 : ℂ)
    rw [norm_ofModel_fst]
    apply Complex.ext <;> simp
  · show ((2 + (x.1 : ℂ).re : ℝ) : ℂ) * (x.2 : ℂ) /
      ((‖((2 + (x.1 : ℂ).re : ℝ) : ℂ) * (x.2 : ℂ)‖ : ℝ) : ℂ) = (x.2 : ℂ)
    rw [norm_ofModel_fst]
    have h : ((2 + (x.1 : ℂ).re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp

/-- The map from the solid torus of revolution to `D² × S¹` is continuous. -/
theorem continuous_toModel : Continuous toModel := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
  · have h1 : Continuous fun y : solidTorus => ‖y.1.1‖ - 2 := by fun_prop
    have h2 : Continuous fun y : solidTorus => y.1.2 := by fun_prop
    have h3 : Continuous fun y : solidTorus =>
        ((‖y.1.1‖ - 2 : ℝ) : ℂ) + ((y.1.2 : ℝ) : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp h1).add
        ((Complex.continuous_ofReal.comp h2).mul continuous_const)
    exact h3.congr fun y => by apply Complex.ext <;> simp
  · have h1 : Continuous fun y : solidTorus => y.1.1 := by fun_prop
    have h2 : Continuous fun y : solidTorus => ((‖y.1.1‖ : ℝ) : ℂ) := by fun_prop
    exact h1.div h2 fun y => by
      exact_mod_cast norm_ne_zero_iff.mpr (ne_zero_of_mem y.2)

/-- The map from `D² × S¹` to the solid torus of revolution is continuous. -/
theorem continuous_ofModel : Continuous ofModel := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · have h1 : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ) := by fun_prop
    have h2 : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => (x.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    have h3 : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => (2 + (x.1 : ℂ).re : ℝ) :=
      continuous_const.add (Complex.continuous_re.comp h1)
    exact (Complex.continuous_ofReal.comp h3).mul h2
  · have h1 : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ) := by fun_prop
    exact Complex.continuous_im.comp h1

/-- The solid torus of revolution is homeomorphic to the standard solid torus `D² × S¹`. -/
noncomputable def homeomorph : solidTorus ≃ₜ closedBall (0 : ℂ) 1 × Circle where
  toFun := toModel
  invFun := ofModel
  left_inv := ofModel_toModel
  right_inv := toModel_ofModel
  continuous_toFun := continuous_toModel
  continuous_invFun := continuous_ofModel

/-- The first coordinate of the image of `y` under the homeomorphism is `(‖z‖ - 2) + t i`, for
`y = (z, t)`. -/
theorem coe_homeomorph_fst (y : solidTorus) :
    ((homeomorph y).1 : ℂ) = ⟨‖y.1.1‖ - 2, y.1.2⟩ := rfl

/-- The central circle of the solid torus of revolution lies in it. -/
theorem centreCircle_subset : centreCircle ⊆ solidTorus := by
  rintro y ⟨h1, h2⟩
  show (‖y.1‖ - 2) ^ 2 + y.2 ^ 2 ≤ 1
  rw [h1, h2]
  norm_num

/-- The points of the solid torus of revolution sent to `{0} × S¹` by the homeomorphism with
`D² × S¹` are those of the central circle. -/
theorem homeomorph_fst_eq_zero_iff (y : solidTorus) :
    ((homeomorph y).1 : ℂ) = 0 ↔ (y : ℂ × ℝ) ∈ centreCircle := by
  rw [coe_homeomorph_fst]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at hre him
    exact ⟨by linarith, him⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    apply Complex.ext <;> simp

end Manifold3.RevolutionTorus
