import Canon.Lemmas.Skein.SignedHeight.Disc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A radial map onto a star-shaped domain

The map `x ↦ m x • x` of a normed space, with a positive factor `m` for which it grows along the
rays from the origin, is an injective immersion, and in the plane it preserves the orientation.  For
every positive smooth function `ρ` there is such a map of a Euclidean space onto itself that takes
the closed unit ball to the points `z` with `‖z‖ ≤ 1 + ρ (direction z)`.

## Main definitions and results

* `Published3.Links.MarkedDiagram.starMap`: this map.
* `Published3.Links.MarkedDiagram.norm_starMap_le_iff`, `det_fderiv_starMap_pos`.
-/

noncomputable section

open scoped ContDiff

namespace Published3.Links.MarkedDiagram

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The factor `m` is smooth and positive and the map `x ↦ m x • x` grows along the rays from the
origin. -/
structure IsRadialFactor (m : V → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ m
  pos : ∀ x, 0 < m x
  grows : ∀ x, 0 < m x + fderiv ℝ m x x

namespace IsRadialFactor

variable {m : V → ℝ} (hm : IsRadialFactor m)

include hm

/-- The differential of a radial map. -/
lemma hasFDerivAt (x : V) : HasFDerivAt (fun x => m x • x)
    (m x • ContinuousLinearMap.id ℝ V + (fderiv ℝ m x).smulRight x) x :=
  (hm.contDiff.differentiable (by simp) x).hasFDerivAt.smul (hasFDerivAt_id x)

/-- A radial map grows along each ray from the origin. -/
lemma strictMonoOn_ray (x : V) : StrictMonoOn (fun s : ℝ => s * m (s • x)) (Set.Ici 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s * m (s • x))
      (m (s • x) + fderiv ℝ m (s • x) (s • x)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => m (s • x)) (fderiv ℝ m (s • x) x) s := by
      have h2 : HasDerivAt (fun s : ℝ => s • x) x s := by
        simpa using (hasDerivAt_id s).smul_const x
      exact (hm.contDiff.differentiable (by simp) (s • x)).hasFDerivAt.comp_hasDerivAt s h2
    refine ((hasDerivAt_id s).mul h1).congr_deriv ?_
    rw [map_smul, one_mul, smul_eq_mul]
    rfl
  exact (strictMono_of_deriv_pos fun s => by
    rw [(hd s).deriv]
    exact hm.grows _).strictMonoOn _

/-- A radial map is injective. -/
lemma injective : Function.Injective fun x => m x • x := by
  intro x y h
  have h1 : m x • x = m y • y := h
  have hx := hm.pos x
  have hy := hm.pos y
  have h2 : y = (m x / m y) • x := by
    rw [div_eq_inv_mul, mul_smul, h1, smul_smul, inv_mul_cancel₀ hy.ne', one_smul]
  have h3 : m x / m y = 1 := by
    refine (hm.strictMonoOn_ray x).injOn (div_pos hx hy).le (Set.mem_Ici.2 zero_le_one) ?_
    show m x / m y * m ((m x / m y) • x) = 1 * m ((1 : ℝ) • x)
    rw [← h2, one_smul, one_mul, div_mul_cancel₀ _ hy.ne']
  rw [h2, h3, one_smul]

end IsRadialFactor

/-- A radial map of the plane preserves the orientation. -/
lemma IsRadialFactor.det_fderiv_pos {m : EuclideanSpace ℝ (Fin 2) → ℝ} (hm : IsRadialFactor m)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 < (fderiv ℝ (fun x => m x • x) x).det := by
  have hx : fderiv ℝ m x x = x 0 * fderiv ℝ m x (EuclideanSpace.single 0 1) +
      x 1 * fderiv ℝ m x (EuclideanSpace.single 1 1) := by
    have hv : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => arg 2; rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hap : ∀ v (i : Fin 2), (m x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (fderiv ℝ m x).smulRight x) v i = m x * v i + fderiv ℝ m x v * x i := fun v i => rfl
  rw [(hm.hasFDerivAt x).fderiv, Skein.SignedHeight.det_eq_planeDet]
  refine (mul_pos (hm.pos x) (hm.grows x)).trans_eq ?_
  simp only [Diagram.planeDet, hap, hx]
  simp
  ring

/-- The derivative of a function along the ray through a point. -/
lemma hasDerivAt_ray {m : V → ℝ} {x : V} (hm : DifferentiableAt ℝ m x) :
    HasDerivAt (fun s : ℝ => m (s • x)) (fderiv ℝ m x x) 1 := by
  have h1 : HasDerivAt (fun s : ℝ => s • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 : HasFDerivAt m (fderiv ℝ m x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact hm.hasFDerivAt
  exact h2.comp_hasDerivAt 1 h1

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The direction of a point from the origin. -/
def direction (y : W) : W := ‖y‖⁻¹ • y

/-- The direction of a positive multiple of a point is that of the point. -/
lemma direction_smul {c : ℝ} (hc : 0 < c) (y : W) : direction (c • y) = direction y := by
  rw [direction, direction, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  field_simp

/-- The direction of a point of the unit sphere is the point itself. -/
lemma direction_of_norm_eq_one {y : W} (hy : ‖y‖ = 1) : direction y = y := by
  rw [direction, hy, inv_one, one_smul]

/-- A point is a multiple of its direction. -/
lemma norm_smul_direction (y : W) : ‖y‖ • direction y = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [norm_zero, zero_smul]
  · rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

/-- The direction of a point different from the origin is a unit vector. -/
lemma norm_direction {y : W} (hy : y ≠ 0) : ‖direction y‖ = 1 := by
  rw [direction, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

/-- The factor of a radial map which takes the unit sphere to the points with the distance
`1 + ρ v` from the origin in the direction `v` and is the identity near the origin. -/
def starFactor (ρ : W → ℝ) (y : W) : ℝ :=
  1 + Real.smoothTransition ((4 * ‖y‖ ^ 2 - 1) / 3) * ρ (direction y)

/-- The radial map of the whole space onto itself which takes the closed unit ball to the
star-shaped domain of the points `z` with `‖z‖ ≤ 1 + ρ (direction z)`. -/
def starMap (ρ : W → ℝ) (y : W) : W := starFactor ρ y • y

/-- The factor on the ray through a unit vector. -/
lemma starFactor_smul (ρ : W → ℝ) {v : W} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) :
    starFactor ρ (r • v) = 1 + Real.smoothTransition ((4 * r ^ 2 - 1) / 3) * ρ v := by
  rw [starFactor, direction_smul hr, direction_of_norm_eq_one hv, norm_smul,
    Real.norm_of_nonneg hr.le, hv, mul_one]

variable {ρ : W → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ y, 0 < ρ y)

include hρ hpos

/-- The factor of the map onto a star-shaped domain makes it grow along the rays. -/
lemma isRadialFactor_starFactor : IsRadialFactor (starFactor ρ) := by
  have hsm : ContDiff ℝ ∞ (starFactor ρ) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = 0
    · have h1 : starFactor ρ =ᶠ[nhds y] fun _ => 1 := by
        have h2 : {z : W | ‖z‖ ^ 2 < 1 / 4} ∈ nhds y :=
          (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hy])
        filter_upwards [h2] with z hz
        rw [starFactor, Real.smoothTransition.zero_of_nonpos, zero_mul, add_zero]
        have : ‖z‖ ^ 2 < 1 / 4 := hz
        linarith
      exact contDiffAt_const.congr_of_eventuallyEq h1
    · have h1 : ContDiffAt ℝ ∞ (fun y : W => ‖y‖⁻¹ • y) y :=
        ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
      have h2 : ContDiffAt ℝ ∞ (fun y : W => (4 * ‖y‖ ^ 2 - 1) / 3) y :=
        ((contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt).sub contDiffAt_const).div_const 3
      exact contDiffAt_const.add ((Real.smoothTransition.contDiffAt.comp y h2).mul
        (hρ.contDiffAt.comp y h1))
  have hp : ∀ x, 0 < starFactor ρ x := fun x =>
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Real.smoothTransition.nonneg _) (hpos _).le)
  refine ⟨hsm, hp, fun x => add_pos_of_pos_of_nonneg (hp x) ?_⟩
  have h1 := hasDerivAt_ray (hsm.differentiable (by simp) x)
  have h2 : HasDerivAt (fun s : ℝ => (4 * (s * ‖x‖) ^ 2 - 1) / 3) (8 * ‖x‖ ^ 2 / 3) 1 := by
    refine ((((((hasDerivAt_id (1 : ℝ)).mul_const ‖x‖).pow 2).const_mul 4).sub_const 1).div_const
      3).congr_deriv ?_
    simp
    ring
  have h4 : HasDerivAt (fun s : ℝ => 1 + Real.smoothTransition ((4 * (s * ‖x‖) ^ 2 - 1) / 3) *
      ρ (direction x)) (deriv Real.smoothTransition ((4 * (1 * ‖x‖) ^ 2 - 1) / 3) *
        (8 * ‖x‖ ^ 2 / 3) * ρ (direction x)) 1 :=
    (((Real.smoothTransition.contDiff (n := ⊤).differentiable (by simp) _).hasDerivAt.comp 1
      h2).mul_const _).const_add 1
  have h5 : (fun s : ℝ => starFactor ρ (s • x)) =ᶠ[nhds 1] fun s : ℝ =>
      1 + Real.smoothTransition ((4 * (s * ‖x‖) ^ 2 - 1) / 3) * ρ (direction x) := by
    filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with s hs
    rw [starFactor, norm_smul, Real.norm_of_nonneg hs.le, direction_smul hs]
  rw [h1.unique (h4.congr_of_eventuallyEq h5)]
  have := Real.smoothTransition.monotone.deriv_nonneg (x := (4 * (1 * ‖x‖) ^ 2 - 1) / 3)
  have := hpos (direction x)
  positivity

/-- The map onto a star-shaped domain is smooth. -/
lemma contDiff_starMap : ContDiff ℝ ∞ (starMap ρ) :=
  (isRadialFactor_starFactor hρ hpos).contDiff.smul contDiff_id

/-- The map onto a star-shaped domain is injective. -/
lemma injective_starMap : Function.Injective (starMap ρ) :=
  (isRadialFactor_starFactor hρ hpos).injective

/-- The map onto a star-shaped domain keeps the directions from the origin. -/
lemma direction_starMap (y : W) : direction (starMap ρ y) = direction y :=
  direction_smul ((isRadialFactor_starFactor hρ hpos).pos y) y

/-- The norm of an image under the map onto a star-shaped domain. -/
lemma norm_starMap (y : W) : ‖starMap ρ y‖ = ‖y‖ * starFactor ρ (‖y‖ • direction y) := by
  rw [norm_smul_direction, starMap, norm_smul,
    Real.norm_of_nonneg ((isRadialFactor_starFactor hρ hpos).pos y).le, mul_comm]

omit hρ hpos in
/-- The boundary of the star-shaped domain on the ray through a point. -/
lemma one_add_eq {y : W} (hy : y ≠ 0) :
    1 + ρ (direction y) = 1 * starFactor ρ ((1 : ℝ) • direction y) := by
  rw [starFactor_smul ρ (norm_direction hy) one_pos, one_mul,
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

/-- The closed unit ball is mapped to the closed star-shaped domain. -/
lemma norm_starMap_le_iff (y : W) :
    ‖starMap ρ y‖ ≤ 1 + ρ (direction (starMap ρ y)) ↔ ‖y‖ ≤ 1 := by
  rw [direction_starMap hρ hpos]
  rcases eq_or_ne y 0 with rfl | hy
  · have := hpos (direction 0)
    simp only [starMap, smul_zero, norm_zero]
    exact iff_of_true (by linarith) zero_le_one
  · rw [norm_starMap hρ hpos, one_add_eq hy]
    exact ((isRadialFactor_starFactor hρ hpos).strictMonoOn_ray _).le_iff_le (norm_nonneg y)
      (Set.mem_Ici.2 zero_le_one)

/-- The open unit ball is mapped to the open star-shaped domain. -/
lemma norm_starMap_lt_iff (y : W) :
    ‖starMap ρ y‖ < 1 + ρ (direction (starMap ρ y)) ↔ ‖y‖ < 1 := by
  rw [direction_starMap hρ hpos]
  rcases eq_or_ne y 0 with rfl | hy
  · have := hpos (direction 0)
    simp only [starMap, smul_zero, norm_zero]
    exact iff_of_true (by linarith) zero_lt_one
  · rw [norm_starMap hρ hpos, one_add_eq hy]
    exact ((isRadialFactor_starFactor hρ hpos).strictMonoOn_ray _).lt_iff_lt (norm_nonneg y)
      (Set.mem_Ici.2 zero_le_one)

/-- The map onto a star-shaped domain reaches every point of the space. -/
lemma surjective_starMap : Function.Surjective (starMap ρ) := fun z => by
  have hm := isRadialFactor_starFactor hρ hpos
  have hc : ContinuousOn (fun s : ℝ => s * starFactor ρ (s • direction z)) (Set.Icc 0 ‖z‖) :=
    (continuous_id.mul (hm.contDiff.continuous.comp (continuous_id.smul continuous_const))
      ).continuousOn
  have h1 : ‖z‖ ≤ ‖z‖ * starFactor ρ (‖z‖ • direction z) :=
    le_mul_of_one_le_right (norm_nonneg z) (le_add_of_nonneg_right
      (mul_nonneg (Real.smoothTransition.nonneg _) (hpos _).le))
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (norm_nonneg z) hc ⟨by simp, h1⟩
  refine ⟨s • direction z, ?_⟩
  rw [starMap, smul_smul, mul_comm, show s * starFactor ρ (s • direction z) = ‖z‖ from hs,
    norm_smul_direction]

omit hρ hpos in
/-- The map onto a star-shaped domain of the plane preserves the orientation. -/
lemma det_fderiv_starMap_pos {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hpos : ∀ y, 0 < ρ y) (y : EuclideanSpace ℝ (Fin 2)) : 0 < (fderiv ℝ (starMap ρ) y).det :=
  (isRadialFactor_starFactor hρ hpos).det_fderiv_pos y

end Published3.Links.MarkedDiagram
