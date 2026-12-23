/-
The gnomonic chart of the unit 3-sphere: the central projection of an open hemisphere onto
`ℝ³`, in which great spheres and great circles are planes and lines.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The gnomonic chart of the 3-sphere

The central projection `x ↦ (x₁ / x₀, x₂ / x₀, x₃ / x₀)` maps the open hemisphere `x₀ > 0` of the
unit sphere of `ℝ⁴` bijectively onto `ℝ³`, with inverse `y ↦ (1, y₀, y₁, y₂) / √(1 + |y|²)`.  It
is a chart of the maximal atlas of the sphere for Mathlib's manifold structure, and it carries the
intersection of the hemisphere with a linear subspace of `ℝ⁴` to a linear subspace of `ℝ³`.  This
gives explicit straightening charts for pieces of great 2-spheres and great circles.

## Main definitions and results

* `Manifold.gnomonicChart`: the chart, as an open partial homeomorphism.
* `Manifold.gnomonicChart_mem_maximalAtlas`: it belongs to the maximal atlas.
* `Manifold.gnomonicChart_image_halfSphere`, `Manifold.gnomonicChart_image_greatCircle`,
  `Manifold.gnomonicChart_image_hemisphere`, `Manifold.gnomonicChart_image_greatSphere`: the
  images of half of a great 2-sphere, of its bounding great circle, and of a great 2-sphere.
-/

open scoped Manifold ContDiff
open Metric Module

noncomputable section

namespace Manifold

/-- The central projection of `ℝ⁴` minus the hyperplane `x₀ = 0` to the affine hyperplane
`x₀ = 1`, read in the coordinates `(x₁, x₂, x₃)`: the map `x ↦ (x₁ / x₀, x₂ / x₀, x₃ / x₀)`. -/
def gnomonicFun (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  (x 0)⁻¹ • !₂[x 1, x 2, x 3]

/-- The inverse of the central projection on the open hemisphere `x₀ > 0` of the unit sphere:
the map `y ↦ (1, y₀, y₁, y₂) / √(1 + |y|²)`. -/
def gnomonicInvFun (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ • !₂[1, y 0, y 1, y 2]

/-- The normalising factor `√(1 + |y|²)` of the inverse central projection is positive. -/
theorem sqrt_one_add_norm_sq_pos (y : EuclideanSpace ℝ (Fin 3)) :
    0 < Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_pos.2 (by positivity)

/-- The inverse central projection takes values in the unit sphere. -/
theorem norm_gnomonicInvFun (y : EuclideanSpace ℝ (Fin 3)) : ‖gnomonicInvFun y‖ = 1 := by
  have h := sqrt_one_add_norm_sq_pos y
  have h2 : ‖(!₂[1, y 0, y 1, y 2] : EuclideanSpace ℝ (Fin 4))‖ = Real.sqrt (1 + ‖y‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.real_norm_sq_eq]
    congr 1
    simp [Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  rw [gnomonicInvFun, norm_smul, h2, norm_inv, Real.norm_eq_abs, abs_of_pos h,
    inv_mul_cancel₀ h.ne']

/-- The coordinate `x₀` of the inverse central projection of `y` is `1 / √(1 + |y|²)`. -/
theorem gnomonicInvFun_apply_zero (y : EuclideanSpace ℝ (Fin 3)) :
    gnomonicInvFun y 0 = (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ := by
  simp [gnomonicInvFun]

/-- The coordinate `x₁` of the inverse central projection of `y` is `y₀ / √(1 + |y|²)`. -/
theorem gnomonicInvFun_apply_one (y : EuclideanSpace ℝ (Fin 3)) :
    gnomonicInvFun y 1 = (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ * y 0 := by
  simp [gnomonicInvFun]

/-- The coordinate `x₂` of the inverse central projection of `y` is `y₁ / √(1 + |y|²)`. -/
theorem gnomonicInvFun_apply_two (y : EuclideanSpace ℝ (Fin 3)) :
    gnomonicInvFun y 2 = (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ * y 1 := by
  simp [gnomonicInvFun]

/-- The coordinate `x₃` of the inverse central projection of `y` is `y₂ / √(1 + |y|²)`. -/
theorem gnomonicInvFun_apply_three (y : EuclideanSpace ℝ (Fin 3)) :
    gnomonicInvFun y 3 = (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ * y 2 := by
  simp [gnomonicInvFun]

/-- The central projection is a left inverse of the inverse central projection. -/
theorem gnomonicFun_gnomonicInvFun (y : EuclideanSpace ℝ (Fin 3)) :
    gnomonicFun (gnomonicInvFun y) = y := by
  have h := sqrt_one_add_norm_sq_pos y
  ext i
  fin_cases i <;> simp [gnomonicFun, gnomonicInvFun] <;> field_simp

/-- On the open hemisphere `x₀ > 0` of the unit sphere the inverse central projection is a left
inverse of the central projection. -/
theorem gnomonicInvFun_gnomonicFun {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (h0 : 0 < x 0) :
    gnomonicInvFun (gnomonicFun x) = x := by
  have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq x
    rw [hx, Fin.sum_univ_four] at this
    linarith
  have h2 : ‖gnomonicFun x‖ ^ 2 = (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / x 0 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [gnomonicFun]
    field_simp
  have h3 : Real.sqrt (1 + ‖gnomonicFun x‖ ^ 2) = (x 0)⁻¹ := by
    rw [h2]
    have : 1 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / x 0 ^ 2 = ((x 0)⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [this, Real.sqrt_sq (inv_pos.2 h0).le]
  ext i
  fin_cases i <;> simp [gnomonicInvFun, h3] <;> simp [gnomonicFun] <;> field_simp

/-- The central projection is analytic away from the hyperplane `x₀ = 0`. -/
theorem contDiffOn_gnomonicFun : ContDiffOn ℝ ω gnomonicFun {x | x 0 ≠ 0} := by
  have h1 : ContDiffOn ℝ ω (fun x : EuclideanSpace ℝ (Fin 4) => (x 0)⁻¹) {x | x 0 ≠ 0} :=
    (contDiffOn_piLp_apply (p := 2)).inv fun x hx => hx
  have h2 : ContDiff ℝ ω (fun x : EuclideanSpace ℝ (Fin 4) =>
      (!₂[x 1, x 2, x 3] : EuclideanSpace ℝ (Fin 3))) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  exact h1.smul h2.contDiffOn

/-- The inverse central projection is analytic. -/
theorem contDiff_gnomonicInvFun : ContDiff ℝ ω gnomonicInvFun := by
  have h1 : ContDiff ℝ ω (fun y : EuclideanSpace ℝ (Fin 3) => (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹) := by
    refine ContDiff.inv ?_ fun y => (sqrt_one_add_norm_sq_pos y).ne'
    refine ContDiff.sqrt ?_ fun y => by positivity
    exact contDiff_const.add (contDiff_norm_sq ℝ)
  have h2 : ContDiff ℝ ω (fun y : EuclideanSpace ℝ (Fin 3) =>
      (!₂[1, y 0, y 1, y 2] : EuclideanSpace ℝ (Fin 4))) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  exact h1.smul h2

/-- The gnomonic chart of the unit `3`-sphere: the central projection of the open hemisphere
`x₀ > 0` onto `ℝ³`, `x ↦ (x₁ / x₀, x₂ / x₀, x₃ / x₀)`. -/
def gnomonicChart :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (EuclideanSpace ℝ (Fin 3)) where
  toFun x := gnomonicFun x
  invFun y := ⟨gnomonicInvFun y, by simp [norm_gnomonicInvFun]⟩
  source := {x | 0 < (x : EuclideanSpace ℝ (Fin 4)) 0}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' y _ := by
    change 0 < gnomonicInvFun y 0
    rw [gnomonicInvFun_apply_zero]
    exact inv_pos.2 (sqrt_one_add_norm_sq_pos y)
  left_inv' x hx := Subtype.ext (gnomonicInvFun_gnomonicFun (by simp) hx)
  right_inv' y _ := gnomonicFun_gnomonicInvFun y
  open_source := by
    have : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (x : EuclideanSpace ℝ (Fin 4)) 0 := by fun_prop
    exact isOpen_lt continuous_const this
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine contDiffOn_gnomonicFun.continuousOn.comp continuous_subtype_val.continuousOn ?_
    intro x hx
    exact (ne_of_gt hx : (x : EuclideanSpace ℝ (Fin 4)) 0 ≠ 0)
  continuousOn_invFun :=
    (Continuous.subtype_mk contDiff_gnomonicInvFun.continuous fun y => by
      simp [norm_gnomonicInvFun]).continuousOn

/-- The domain of the gnomonic chart is the open hemisphere `x₀ > 0`. -/
@[simp] theorem gnomonicChart_source :
    gnomonicChart.source =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 < (x : EuclideanSpace ℝ (Fin 4)) 0} := rfl

/-- The gnomonic chart is onto `ℝ³`. -/
@[simp] theorem gnomonicChart_target : gnomonicChart.target = Set.univ := rfl

/-- The gnomonic chart is the central projection. -/
theorem gnomonicChart_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    gnomonicChart x = gnomonicFun x := rfl

/-- The inverse of the gnomonic chart is the inverse central projection. -/
theorem coe_gnomonicChart_symm (y : EuclideanSpace ℝ (Fin 3)) :
    (gnomonicChart.symm y : EuclideanSpace ℝ (Fin 4)) = gnomonicInvFun y := rfl

/-- The gnomonic chart belongs to the maximal atlas of the 3-sphere, for every degree of
smoothness. -/
theorem gnomonicChart_mem_maximalAtlas (n : WithTop ℕ∞) :
    gnomonicChart ∈
      IsManifold.maximalAtlas (𝓡 3) n (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : IsManifold (𝓡 3) n (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    IsManifold.of_le (n := ω) le_top
  refine gnomonicChart.mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 3) n gnomonicFun {x | x 0 ≠ 0} :=
      (contDiffOn_gnomonicFun.of_le le_top).contMDiffOn
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) n
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) :=
      contMDiff_coe_sphere
    refine h1.comp h2.contMDiffOn ?_
    intro x hx
    exact (ne_of_gt hx : (x : EuclideanSpace ℝ (Fin 4)) 0 ≠ 0)
  · have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) n gnomonicInvFun :=
      (contDiff_gnomonicInvFun.of_le le_top).contMDiff
    exact (h1.codRestrict_sphere fun y => by simp [norm_gnomonicInvFun]).contMDiffOn

/-- In the gnomonic chart, the closed half `x₂ ≥ 0` of the great 2-sphere `x₁ = 0` is the closed
half-plane `y₀ = 0`, `y₁ ≥ 0`. -/
theorem gnomonicChart_image_halfSphere :
    gnomonicChart '' (gnomonicChart.source ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 2}) =
      gnomonicChart.target ∩ {y | y 0 = 0 ∧ 0 ≤ y 1} := by
  rw [gnomonicChart.image_source_inter_eq']
  ext y
  have h := inv_pos.2 (sqrt_one_add_norm_sq_pos y)
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, coe_gnomonicChart_symm,
    gnomonicInvFun_apply_one, gnomonicInvFun_apply_two, mul_eq_zero, h.ne', false_or,
    mul_nonneg_iff_of_pos_left h]

/-- In the gnomonic chart, the great circle `x₁ = x₂ = 0` is the line `y₀ = y₁ = 0`. -/
theorem gnomonicChart_image_greatCircle :
    gnomonicChart '' (gnomonicChart.source ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 2 = 0}) =
      gnomonicChart.target ∩ {y | y 0 = 0 ∧ y 1 = 0} := by
  rw [gnomonicChart.image_source_inter_eq']
  ext y
  have h := inv_pos.2 (sqrt_one_add_norm_sq_pos y)
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, coe_gnomonicChart_symm,
    gnomonicInvFun_apply_one, gnomonicInvFun_apply_two, mul_eq_zero, h.ne', false_or]

/-- In the gnomonic chart, the closed half `x₀ ≥ 0` of the great 2-sphere `x₁ = 0` is the whole
plane `y₀ = 0`: the chart domain only meets the interior of this half. -/
theorem gnomonicChart_image_hemisphere :
    gnomonicChart '' (gnomonicChart.source ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 0}) =
      gnomonicChart.target ∩ {y | y 0 = 0} := by
  rw [gnomonicChart.image_source_inter_eq']
  ext y
  have h := inv_pos.2 (sqrt_one_add_norm_sq_pos y)
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, coe_gnomonicChart_symm,
    gnomonicInvFun_apply_one, gnomonicInvFun_apply_zero, mul_eq_zero, h.ne', false_or, h.le,
    and_true]

/-- In the gnomonic chart, the great 2-sphere `x₁ = 0` is the plane `y₀ = 0`. -/
theorem gnomonicChart_image_greatSphere :
    gnomonicChart '' (gnomonicChart.source ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 1 = 0}) =
      gnomonicChart.target ∩ {y | y 0 = 0} := by
  rw [gnomonicChart.image_source_inter_eq']
  ext y
  have h := inv_pos.2 (sqrt_one_add_norm_sq_pos y)
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, coe_gnomonicChart_symm,
    gnomonicInvFun_apply_one, mul_eq_zero, h.ne', false_or]

end Manifold
