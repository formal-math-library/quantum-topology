/-
A homeomorphism from the closed triangle onto the closed unit disc, smooth with positive Jacobian
away from the vertices.
-/
import Canon.Lemmas.Surface.IdealRealization.Triangle
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The triangle as the closed disc with three marked boundary points

The closed unit disc with the three marked points `v₀ = (1, 0)`, `v₁ = (-3/5, 4/5)`,
`v₂ = (-3/5, -4/5)` on its boundary, listed counterclockwise, is a triangle with these vertices
and the three boundary arcs between them as sides.  This file gives the map explicitly.

A point of the triangle with barycentric coordinates `x = (x₀, x₁, x₂)` first goes to the point
`z = x₀ v₀ + x₁ v₁ + x₂ v₂` of the inscribed triangle, with coordinates
`zx x = x₀ - 3/5 (x₁ + x₂)` and `zy x = 4/5 (x₁ - x₂)`, and then `z` is divided by the square
root of `den x = |z|² + x₀ x₁ x₂`.  The result `(discX x, discY x)` has norm at most one, and norm
one exactly on the sides, where `x₀ x₁ x₂ = 0`; a side goes to the arc between its two vertices
by radial projection, and the point `(3/8, 5/16, 5/16)` goes to the centre.

## Main definitions and statements

* `Surface.DiscTriangle.discX`, `Surface.DiscTriangle.discY`: the coordinates of the map.
* `Surface.DiscTriangle.sq_add_sq_le`, `Surface.DiscTriangle.sq_add_sq_eq_one_iff`: the map sends
  the closed triangle into the closed unit disc, and exactly the sides to the unit circle.
* `Surface.DiscTriangle.eq_of_disc_eq`, `Surface.DiscTriangle.exists_disc_eq`: the map is
  injective on the closed triangle and onto the closed unit disc.
* `Surface.DiscTriangle.planeMap`: the map read in the plane through `Surface.planeToTriangle`.
* `Surface.DiscTriangle.contDiffAt_planeMap`: it is smooth near the closed triangle.
* `Surface.DiscTriangle.det_fderiv_planeMap_pos`: its Jacobian determinant is positive on the
  closed triangle minus the vertices.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Surface.DiscTriangle

/-- The first coordinate of the point `x₀ v₀ + x₁ v₁ + x₂ v₂` of the inscribed triangle, for
the vertices `v₀ = (1, 0)`, `v₁ = (-3/5, 4/5)`, `v₂ = (-3/5, -4/5)`. -/
def zx (x : Fin 3 → ℝ) : ℝ := x 0 - 3 / 5 * (x 1 + x 2)

/-- The second coordinate of the point `x₀ v₀ + x₁ v₁ + x₂ v₂` of the inscribed triangle. -/
def zy (x : Fin 3 → ℝ) : ℝ := 4 / 5 * (x 1 - x 2)

/-- The square of the factor by which the point of the inscribed triangle is divided: its squared
norm plus the product of the barycentric coordinates. -/
def den (x : Fin 3 → ℝ) : ℝ := zx x ^ 2 + zy x ^ 2 + x 0 * x 1 * x 2

/-- The barycentric coordinates of a point of the closed triangle add up to one. -/
theorem sum_three {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) : x 0 + x 1 + x 2 = 1 := by
  have := hx.2
  rw [Fin.sum_univ_three] at this
  exact this

/-- The squared norm of a point of the inscribed triangle, in terms of the products of two
barycentric coordinates. -/
theorem one_sub_sq {x : Fin 3 → ℝ} (hx : x 0 + x 1 + x 2 = 1) :
    1 - (zx x ^ 2 + zy x ^ 2) = 16 / 5 * (x 0 * x 1) + 16 / 5 * (x 0 * x 2)
      + 64 / 25 * (x 1 * x 2) := by
  have h0 : x 0 = 1 - x 1 - x 2 := by linarith
  simp only [zx, zy, h0]
  ring

/-- The denominator is positive on the closed triangle. -/
theorem den_pos {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) : 0 < den x := by
  have hs := sum_three hx
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have hp : 0 ≤ x 0 * x 1 * x 2 := mul_nonneg (mul_nonneg h0 h1) h2
  unfold den
  by_contra hcon
  have hz : zx x ^ 2 + zy x ^ 2 + x 0 * x 1 * x 2 = 0 := by
    have := add_nonneg (add_nonneg (sq_nonneg (zx x)) (sq_nonneg (zy x))) hp
    linarith
  have hzx : zx x = 0 := by nlinarith [sq_nonneg (zx x), sq_nonneg (zy x)]
  have hzy : zy x = 0 := by nlinarith [sq_nonneg (zx x), sq_nonneg (zy x)]
  have hP : x 0 * x 1 * x 2 = 0 := by nlinarith [sq_nonneg (zx x), sq_nonneg (zy x)]
  unfold zx at hzx
  unfold zy at hzy
  have e1 : x 1 = x 2 := by linarith
  have e0 : x 0 = 3 / 8 := by linarith
  have e1' : x 1 = 5 / 16 := by linarith
  rw [e0, ← e1, e1'] at hP
  norm_num at hP

/-- The key inequality: moving a point of the triangle towards the centre by the factor `μ`
multiplies the product of its coordinates by more than `μ ^ 2`. -/
theorem prod_lt {x y : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) {μ : ℝ} (h0 : 0 < μ)
    (h1 : μ < 1) (hy0 : y 0 = (1 - μ) * (3 / 8) + μ * x 0)
    (hy1 : y 1 = (1 - μ) * (5 / 16) + μ * x 1) (hy2 : y 2 = (1 - μ) * (5 / 16) + μ * x 2) :
    μ ^ 2 * (x 0 * x 1 * x 2) < y 0 * y 1 * y 2 := by
  have hs := sum_three hx
  have a0 := hx.1 0
  have a1 := hx.1 1
  have a2 := hx.1 2
  have hu : 0 < 1 - μ := by linarith
  have key : y 0 * y 1 * y 2 - μ ^ 2 * (x 0 * x 1 * x 2) =
      (1 - μ) ^ 3 * (3 / 8 * (5 / 16) * (5 / 16))
      + (1 - μ) ^ 2 * μ * (3 / 8 * (5 / 16) * x 2 + 3 / 8 * (5 / 16) * x 1
          + 5 / 16 * (5 / 16) * x 0)
      + (1 - μ) * μ ^ 2 * (3 / 8 * (x 1 * x 2) * (x 1 + x 2) + 5 / 16 * (x 0 * x 2) * (x 0 + x 2)
          + 5 / 16 * (x 0 * x 1) * (x 0 + x 1)) := by
    have h0' : x 0 = 1 - x 1 - x 2 := by linarith
    rw [hy0, hy1, hy2, h0']
    ring
  have t1 : 0 < (1 - μ) ^ 3 * (3 / 8 * (5 / 16) * (5 / 16)) := by positivity
  have t2 : 0 ≤ (1 - μ) ^ 2 * μ * (3 / 8 * (5 / 16) * x 2 + 3 / 8 * (5 / 16) * x 1
          + 5 / 16 * (5 / 16) * x 0) := by positivity
  have t3 : 0 ≤ (1 - μ) * μ ^ 2 * (3 / 8 * (x 1 * x 2) * (x 1 + x 2)
      + 5 / 16 * (x 0 * x 2) * (x 0 + x 2) + 5 / 16 * (x 0 * x 1) * (x 0 + x 1)) := by
    positivity
  linarith

/-- The first coordinate of the point of the disc. -/
def discX (x : Fin 3 → ℝ) : ℝ := zx x / Real.sqrt (den x)

/-- The second coordinate of the point of the disc. -/
def discY (x : Fin 3 → ℝ) : ℝ := zy x / Real.sqrt (den x)

/-- The squared norm of the image of a point of the closed triangle. -/
theorem sq_add_sq {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    discX x ^ 2 + discY x ^ 2 = 1 - x 0 * x 1 * x 2 / den x := by
  have hd := den_pos hx
  unfold discX discY
  rw [div_pow, div_pow, Real.sq_sqrt hd.le]
  field_simp
  unfold den
  ring

/-- The image of the closed triangle lies in the closed unit disc. -/
theorem sq_add_sq_le {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    discX x ^ 2 + discY x ^ 2 ≤ 1 := by
  rw [sq_add_sq hx]
  have hd := den_pos hx
  have hp : 0 ≤ x 0 * x 1 * x 2 := mul_nonneg (mul_nonneg (hx.1 0) (hx.1 1)) (hx.1 2)
  have : 0 ≤ x 0 * x 1 * x 2 / den x := div_nonneg hp hd.le
  linarith

/-- The image of a point of the closed triangle lies on the unit circle exactly when the point
lies on a side. -/
theorem sq_add_sq_eq_one_iff {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    discX x ^ 2 + discY x ^ 2 = 1 ↔ x 0 * x 1 * x 2 = 0 := by
  rw [sq_add_sq hx]
  have hd := den_pos hx
  constructor
  · intro h
    have h' : x 0 * x 1 * x 2 / den x = 0 := by linarith
    rcases div_eq_zero_iff.1 h' with h'' | h''
    · exact h''
    · exact absurd h'' hd.ne'
  · intro h
    rw [h]
    simp

/-- Two points of the closed triangle with the same image are equal; here for the point with the
smaller denominator second. -/
theorem eq_of_disc_eq_of_le {x y : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3))
    (hy : y ∈ stdSimplex ℝ (Fin 3)) (h1 : discX x = discX y) (h2 : discY x = discY y)
    (hle : den y ≤ den x) : x = y := by
  have hdx := den_pos hx
  have hdy := den_pos hy
  have ha : 0 < Real.sqrt (den x) := Real.sqrt_pos.2 hdx
  have hb : 0 < Real.sqrt (den y) := Real.sqrt_pos.2 hdy
  have haa : Real.sqrt (den x) * Real.sqrt (den x) = den x := Real.mul_self_sqrt hdx.le
  have hbb : Real.sqrt (den y) * Real.sqrt (den y) = den y := Real.mul_self_sqrt hdy.le
  have hba : Real.sqrt (den y) ≤ Real.sqrt (den x) := Real.sqrt_le_sqrt hle
  set a := Real.sqrt (den x) with ha_def
  set b := Real.sqrt (den y) with hb_def
  set μ := b / a with hμ
  have hμ0 : 0 < μ := div_pos hb ha
  have hμ1 : μ ≤ 1 := (div_le_one ha).2 hba
  have hzx : zx y = μ * zx x := by
    unfold discX at h1
    rw [← ha_def, ← hb_def] at h1
    rw [hμ]
    field_simp
    rw [div_eq_div_iff ha.ne' hb.ne'] at h1
    linarith
  have hzy : zy y = μ * zy x := by
    unfold discY at h2
    rw [← ha_def, ← hb_def] at h2
    rw [hμ]
    field_simp
    rw [div_eq_div_iff ha.ne' hb.ne'] at h2
    linarith
  have hsx := sum_three hx
  have hsy := sum_three hy
  have hy0 : y 0 = (1 - μ) * (3 / 8) + μ * x 0 := by
    unfold zx at hzx
    have e : μ * (x 0 - 3 / 5 * (x 1 + x 2)) = μ * x 0 - 3 / 5 * (μ * (x 1 + x 2)) := by ring
    have e' : μ * (x 1 + x 2) = μ * (1 - x 0) := by rw [← hsx]; ring
    have e'' : μ * (1 - x 0) = μ - μ * x 0 := by ring
    linarith
  have hy1 : y 1 = (1 - μ) * (5 / 16) + μ * x 1 := by
    unfold zy at hzy
    have e : μ * (4 / 5 * (x 1 - x 2)) = 4 / 5 * (μ * x 1) - 4 / 5 * (μ * x 2) := by ring
    have e' : μ * x 0 + μ * x 1 + μ * x 2 = μ := by
      have : μ * x 0 + μ * x 1 + μ * x 2 = μ * (x 0 + x 1 + x 2) := by ring
      rw [this, hsx, mul_one]
    linarith
  have hy2 : y 2 = (1 - μ) * (5 / 16) + μ * x 2 := by
    have e' : μ * x 0 + μ * x 1 + μ * x 2 = μ := by
      have : μ * x 0 + μ * x 1 + μ * x 2 = μ * (x 0 + x 1 + x 2) := by ring
      rw [this, hsx, mul_one]
    linarith
  rcases hμ1.lt_or_eq with hlt | heq
  · exfalso
    have hp := prod_lt hx hμ0 hlt hy0 hy1 hy2
    have hden : den y = μ ^ 2 * den x := by
      rw [hμ, div_pow, ← haa, ← hbb]
      field_simp
    unfold den at hden
    rw [hzx, hzy] at hden
    nlinarith
  · rw [heq] at hy0 hy1 hy2
    funext i
    fin_cases i
    · change x 0 = y 0
      linarith
    · change x 1 = y 1
      linarith
    · change x 2 = y 2
      linarith

/-- The map is injective on the closed triangle. -/
theorem eq_of_disc_eq {x y : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3))
    (hy : y ∈ stdSimplex ℝ (Fin 3)) (h1 : discX x = discX y) (h2 : discY x = discY y) :
    x = y := by
  rcases le_total (den y) (den x) with h | h
  · exact eq_of_disc_eq_of_le hx hy h1 h2 h
  · exact (eq_of_disc_eq_of_le hy hx h1.symm h2.symm h).symm

/-- The point of the plane of the triangle at the parameter `t` of the ray from the centre in
the direction `(w₁, w₂)`. -/
def ray (w₁ w₂ t : ℝ) : Fin 3 → ℝ :=
  ![3 / 8 + t * (5 / 8 * w₁), 5 / 16 + t * (-(5 / 16) * w₁ + 5 / 8 * w₂),
    5 / 16 + t * (-(5 / 16) * w₁ - 5 / 8 * w₂)]

/-- The coordinate `0` of a point of a ray from the centre. -/
theorem ray_zero (w₁ w₂ t : ℝ) : ray w₁ w₂ t 0 = 3 / 8 + t * (5 / 8 * w₁) := rfl

/-- The coordinate `1` of a point of a ray from the centre. -/
theorem ray_one (w₁ w₂ t : ℝ) : ray w₁ w₂ t 1 = 5 / 16 + t * (-(5 / 16) * w₁ + 5 / 8 * w₂) := rfl

/-- The coordinate `2` of a point of a ray from the centre. -/
theorem ray_two (w₁ w₂ t : ℝ) : ray w₁ w₂ t 2 = 5 / 16 + t * (-(5 / 16) * w₁ - 5 / 8 * w₂) := rfl

/-- The point of the inscribed triangle on a ray from the centre, first coordinate. -/
theorem zx_ray (w₁ w₂ t : ℝ) : zx (ray w₁ w₂ t) = t * w₁ := by
  rw [zx, ray_zero, ray_one, ray_two]
  ring

/-- The point of the inscribed triangle on a ray from the centre, second coordinate. -/
theorem zy_ray (w₁ w₂ t : ℝ) : zy (ray w₁ w₂ t) = t * w₂ := by
  rw [zy, ray_one, ray_two]
  ring

/-- A point of a ray from the centre with non-negative coordinates lies in the closed
triangle. -/
theorem ray_mem {w₁ w₂ t : ℝ} (h : ∀ i, 0 ≤ ray w₁ w₂ t i) :
    ray w₁ w₂ t ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨h, ?_⟩
  rw [Fin.sum_univ_three, ray_zero, ray_one, ray_two]
  ring

/-- The coordinates of the points of a ray depend continuously on the parameter. -/
theorem continuous_ray (w₁ w₂ : ℝ) (i : Fin 3) : Continuous fun t => ray w₁ w₂ t i := by
  fin_cases i
  · change Continuous fun t : ℝ => 3 / 8 + t * (5 / 8 * w₁)
    fun_prop
  · change Continuous fun t : ℝ => 5 / 16 + t * (-(5 / 16) * w₁ + 5 / 8 * w₂)
    fun_prop
  · change Continuous fun t : ℝ => 5 / 16 + t * (-(5 / 16) * w₁ - 5 / 8 * w₂)
    fun_prop

/-- An affine function of the parameter which is non-negative at both ends of an interval is
non-negative on the interval. -/
theorem affine_nonneg {c d t Λ : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (htΛ : t ≤ Λ)
    (hΛ : 0 ≤ c + Λ * d) : 0 ≤ c + t * d := by
  rcases le_total 0 d with hd | hd
  · have := mul_nonneg ht hd
    linarith
  · have := mul_le_mul_of_nonpos_right htΛ hd
    linarith

/-- The map sends the closed triangle onto the closed unit disc. -/
theorem exists_disc_eq {w₁ w₂ : ℝ} (hw : w₁ ^ 2 + w₂ ^ 2 ≤ 1) :
    ∃ x ∈ stdSimplex ℝ (Fin 3), discX x = w₁ ∧ discY x = w₂ := by
  have h0mem : ray w₁ w₂ 0 ∈ stdSimplex ℝ (Fin 3) := by
    refine ray_mem fun i => ?_
    fin_cases i
    · change 0 ≤ ray w₁ w₂ 0 0
      rw [ray_zero]
      norm_num
    · change 0 ≤ ray w₁ w₂ 0 1
      rw [ray_one]
      norm_num
    · change 0 ≤ ray w₁ w₂ 0 2
      rw [ray_two]
      norm_num
  by_cases hρ : w₁ ^ 2 + w₂ ^ 2 = 0
  · have h1 : w₁ = 0 := by nlinarith [sq_nonneg w₁, sq_nonneg w₂]
    have h2 : w₂ = 0 := by nlinarith [sq_nonneg w₁, sq_nonneg w₂]
    refine ⟨ray w₁ w₂ 0, h0mem, ?_, ?_⟩
    · unfold discX
      rw [zx_ray, zero_mul, zero_div, h1]
    · unfold discY
      rw [zy_ray, zero_mul, zero_div, h2]
  · have hρpos : 0 < w₁ ^ 2 + w₂ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hρ)
    set ρ := w₁ ^ 2 + w₂ ^ 2 with hρdef
    let m : ℝ → ℝ := fun t => min (ray w₁ w₂ t 0) (min (ray w₁ w₂ t 1) (ray w₁ w₂ t 2))
    have hm : Continuous m :=
      (continuous_ray w₁ w₂ 0).min ((continuous_ray w₁ w₂ 1).min (continuous_ray w₁ w₂ 2))
    have hmle : ∀ t i, m t ≤ ray w₁ w₂ t i := by
      intro t i
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hm0 : 0 < m 0 := by
      refine lt_min ?_ (lt_min ?_ ?_)
      · rw [ray_zero]
        norm_num
      · rw [ray_one]
        norm_num
      · rw [ray_two]
        norm_num
    have hmL : m (2 / ρ) < 0 := by
      by_contra hcon
      push Not at hcon
      have hall : ∀ i, 0 ≤ ray w₁ w₂ (2 / ρ) i := fun i => hcon.trans (hmle _ i)
      have hmem := ray_mem hall
      have h1 := one_sub_sq (sum_three hmem)
      rw [zx_ray, zy_ray] at h1
      have hnn : 0 ≤ 16 / 5 * (ray w₁ w₂ (2 / ρ) 0 * ray w₁ w₂ (2 / ρ) 1)
          + 16 / 5 * (ray w₁ w₂ (2 / ρ) 0 * ray w₁ w₂ (2 / ρ) 2)
          + 64 / 25 * (ray w₁ w₂ (2 / ρ) 1 * ray w₁ w₂ (2 / ρ) 2) := by
        have a0 := hall 0
        have a1 := hall 1
        have a2 := hall 2
        positivity
      have e : (2 / ρ * w₁) ^ 2 + (2 / ρ * w₂) ^ 2 = 4 / ρ := by
        rw [hρdef]
        field_simp
        ring
      have e' : 4 ≤ 4 / ρ := by
        rw [le_div_iff₀ hρpos]
        linarith
      linarith
    obtain ⟨Λ, hΛmem, hΛ⟩ : ∃ Λ ∈ Set.Icc 0 (2 / ρ), m Λ = 0 :=
      intermediate_value_Icc' (a := 0) (b := 2 / ρ) (by positivity) hm.continuousOn
        ⟨hmL.le, hm0.le⟩
    have hΛall : ∀ i, 0 ≤ ray w₁ w₂ Λ i := fun i => hΛ.symm.le.trans (hmle _ i)
    have hΛprod : ray w₁ w₂ Λ 0 * ray w₁ w₂ Λ 1 * ray w₁ w₂ Λ 2 = 0 := by
      have hΛ' : min (ray w₁ w₂ Λ 0) (min (ray w₁ w₂ Λ 1) (ray w₁ w₂ Λ 2)) = 0 := hΛ
      rcases min_choice (ray w₁ w₂ Λ 0) (min (ray w₁ w₂ Λ 1) (ray w₁ w₂ Λ 2)) with h | h
      · rw [h] at hΛ'
        rw [hΛ']
        ring
      · rw [h] at hΛ'
        rcases min_choice (ray w₁ w₂ Λ 1) (ray w₁ w₂ Λ 2) with h' | h'
        · rw [h'] at hΛ'
          rw [hΛ']
          ring
        · rw [h'] at hΛ'
          rw [hΛ']
          ring
    have hseg : ∀ t ∈ Set.Icc 0 Λ, ∀ i, 0 ≤ ray w₁ w₂ t i := by
      intro t ht i
      fin_cases i
      · exact affine_nonneg (by norm_num) ht.1 ht.2 (hΛall 0)
      · exact affine_nonneg (by norm_num) ht.1 ht.2 (hΛall 1)
      · exact affine_nonneg (by norm_num) ht.1 ht.2 (hΛall 2)
    let h : ℝ → ℝ := fun t =>
      t ^ 2 * (1 - ρ) - ray w₁ w₂ t 0 * ray w₁ w₂ t 1 * ray w₁ w₂ t 2
    have hh : Continuous h :=
      ((continuous_id.pow 2).mul continuous_const).sub
        (((continuous_ray w₁ w₂ 0).mul (continuous_ray w₁ w₂ 1)).mul (continuous_ray w₁ w₂ 2))
    have hh0 : h 0 < 0 := by
      change (0 : ℝ) ^ 2 * (1 - ρ) - ray w₁ w₂ 0 0 * ray w₁ w₂ 0 1 * ray w₁ w₂ 0 2 < 0
      rw [ray_zero, ray_one, ray_two]
      norm_num
    have hhΛ : 0 ≤ h Λ := by
      change 0 ≤ Λ ^ 2 * (1 - ρ) - ray w₁ w₂ Λ 0 * ray w₁ w₂ Λ 1 * ray w₁ w₂ Λ 2
      rw [hΛprod, sub_zero]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    obtain ⟨t, ht, hht⟩ : ∃ t ∈ Set.Icc 0 Λ, h t = 0 :=
      intermediate_value_Icc hΛmem.1 hh.continuousOn ⟨hh0.le, hhΛ⟩
    have hmem := ray_mem (hseg t ht)
    have hden : den (ray w₁ w₂ t) = t ^ 2 := by
      have hht' : t ^ 2 * (1 - ρ) - ray w₁ w₂ t 0 * ray w₁ w₂ t 1 * ray w₁ w₂ t 2 = 0 := hht
      unfold den
      rw [zx_ray, zy_ray]
      rw [hρdef] at hht'
      linear_combination (-1 : ℝ) * hht'
    have htpos : 0 < t := by
      have hd := den_pos hmem
      rw [hden] at hd
      rcases ht.1.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hd
        norm_num at hd
    have hsqrt : Real.sqrt (den (ray w₁ w₂ t)) = t := by
      rw [hden, Real.sqrt_sq htpos.le]
    refine ⟨ray w₁ w₂ t, hmem, ?_, ?_⟩
    · unfold discX
      rw [hsqrt, zx_ray]
      field_simp
    · unfold discY
      rw [hsqrt, zy_ray]
      field_simp


/-! ### The map in plane coordinates -/

/-- The map from the triangle to the disc, read in the plane through the affine parametrisation
`Surface.planeToTriangle` of the triangle. -/
def planeMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[discX (planeToTriangle p), discY (planeToTriangle p)]

/-- The first coordinate of the map read in the plane. -/
theorem planeMap_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planeMap p 0 = discX (planeToTriangle p) := by
  simp [planeMap]

/-- The second coordinate of the map read in the plane. -/
theorem planeMap_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planeMap p 1 = discY (planeToTriangle p) := by
  simp [planeMap]

/-- The first numerator in plane coordinates. -/
theorem zx_planeToTriangle (p : EuclideanSpace ℝ (Fin 2)) :
    zx (planeToTriangle p) = 1 - 8 / 5 * (p 0 + p 1) := by
  simp only [zx, planeToTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The second numerator in plane coordinates. -/
theorem zy_planeToTriangle (p : EuclideanSpace ℝ (Fin 2)) :
    zy (planeToTriangle p) = 4 / 5 * (p 0 - p 1) := by
  simp only [zy, planeToTriangle, Matrix.cons_val_one, Matrix.cons_val]

/-- The denominator in plane coordinates. -/
theorem den_planeToTriangle (p : EuclideanSpace ℝ (Fin 2)) :
    den (planeToTriangle p) = (1 - 8 / 5 * (p 0 + p 1)) ^ 2 + (4 / 5 * (p 0 - p 1)) ^ 2 +
      (1 - (p 0 + p 1)) * p 0 * p 1 := by
  rw [den, zx_planeToTriangle, zy_planeToTriangle]
  simp only [planeToTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The map from the triangle to the disc, read in the plane, is smooth at every point where the
denominator is positive, in particular at every point of the closed triangle. -/
theorem contDiffAt_planeMap {p : EuclideanSpace ℝ (Fin 2)} (h : 0 < den (planeToTriangle p)) :
    ContDiffAt ℝ ∞ planeMap p := by
  have hd : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => den (planeToTriangle q)) p := by
    simp only [den_planeToTriangle]
    fun_prop
  have hs : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => √(den (planeToTriangle q))) p :=
    hd.sqrt h.ne'
  have hs0 : √(den (planeToTriangle p)) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, planeMap_apply_zero, discX, zx_planeToTriangle]
    exact ContDiffAt.div (by fun_prop) hs hs0
  · simp only [Fin.mk_one, planeMap_apply_one, discY, zy_planeToTriangle]
    exact ContDiffAt.div (by fun_prop) hs hs0

/-- The derivative of the quotient of a function by the square root of a positive function. -/
theorem hasFDerivAt_div_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z Q : E → ℝ} {Z' Q' : E →L[ℝ] ℝ} {p : E} (hZ : HasFDerivAt Z Z' p)
    (hQ : HasFDerivAt Q Q' p) (h : 0 < Q p) :
    HasFDerivAt (fun q => Z q / √(Q q))
      ((√(Q p))⁻¹ • Z' - (Z p / (2 * Q p * √(Q p))) • Q') p := by
  have hs : 0 < √(Q p) := Real.sqrt_pos.2 h
  have h1 : HasFDerivAt (fun q => √(Q q)) ((1 / (2 * √(Q p))) • Q') p := hQ.sqrt h.ne'
  have h2 : HasFDerivAt (fun q => (√(Q q))⁻¹) ((-(√(Q p) ^ 2)⁻¹) • (1 / (2 * √(Q p))) • Q') p :=
    (hasDerivAt_inv hs.ne').comp_hasFDerivAt p h1
  have h3 := hZ.mul h2
  refine (h3.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  · ext v
    simp only [add_apply, smul_apply, smul_eq_mul, sub_apply, Real.sq_sqrt h.le]
    field_simp
    ring
  · simp [div_eq_mul_inv]

/-- The partial derivative of the denominator along the first coordinate of the plane. -/
def denFst (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(16 / 5) * (1 - 8 / 5 * (p 0 + p 1)) + 32 / 25 * (p 0 - p 1) +
    ((1 - (p 0 + p 1)) * p 1 - p 0 * p 1)

/-- The partial derivative of the denominator along the second coordinate of the plane. -/
def denSnd (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(16 / 5) * (1 - 8 / 5 * (p 0 + p 1)) - 32 / 25 * (p 0 - p 1) +
    ((1 - (p 0 + p 1)) * p 0 - p 0 * p 1)

/-- The coordinate `i` of the plane is differentiable, with derivative the projection. -/
theorem hasFDerivAt_coord (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => q i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p :=
  PiLp.hasFDerivAt_apply 2 p i

/-- The first numerator is differentiable in the plane, with constant partial derivatives. -/
theorem exists_hasFDerivAt_zx (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ Z' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => zx (planeToTriangle q)) Z' p ∧
      Z' (EuclideanSpace.single 0 1) = -(8 / 5) ∧ Z' (EuclideanSpace.single 1 1) = -(8 / 5) := by
  have h := (((hasFDerivAt_coord p 0).add (hasFDerivAt_coord p 1)).const_mul (8 / 5)).const_sub 1
  refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall zx_planeToTriangle), ?_, ?_⟩
  · simp
  · simp

/-- The second numerator is differentiable in the plane, with constant partial derivatives. -/
theorem exists_hasFDerivAt_zy (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ Z' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => zy (planeToTriangle q)) Z' p ∧
      Z' (EuclideanSpace.single 0 1) = 4 / 5 ∧ Z' (EuclideanSpace.single 1 1) = -(4 / 5) := by
  have h := ((hasFDerivAt_coord p 0).sub (hasFDerivAt_coord p 1)).const_mul (4 / 5)
  refine ⟨_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall zy_planeToTriangle), ?_, ?_⟩
  · simp
  · simp

/-- The denominator is differentiable in the plane, with partial derivatives
`Surface.DiscTriangle.denFst` and `Surface.DiscTriangle.denSnd`. -/
theorem exists_hasFDerivAt_den (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ Q' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => den (planeToTriangle q)) Q' p ∧
      Q' (EuclideanSpace.single 0 1) = denFst p ∧ Q' (EuclideanSpace.single 1 1) = denSnd p := by
  have h0 := hasFDerivAt_coord p 0
  have h1 := hasFDerivAt_coord p 1
  have hzx := ((h0.add h1).const_mul (8 / 5)).const_sub 1
  have hzy := (h0.sub h1).const_mul (4 / 5)
  have hx0 := (h0.add h1).const_sub 1
  have hQ := ((hzx.pow 2).add (hzy.pow 2)).add ((hx0.mul h0).mul h1)
  refine ⟨_, hQ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_), ?_, ?_⟩
  · exact den_planeToTriangle q
  · simp [denFst]
    ring
  · simp [denSnd]
    ring

/-- The first coordinate of the map is differentiable in the plane; its partial derivatives. -/
theorem exists_hasFDerivAt_planeMap_zero {p : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < den (planeToTriangle p)) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => planeMap q 0) D p ∧
      D (EuclideanSpace.single 0 1) = (√(den (planeToTriangle p)))⁻¹ * -(8 / 5) -
        zx (planeToTriangle p) / (2 * den (planeToTriangle p) * √(den (planeToTriangle p))) *
          denFst p ∧
      D (EuclideanSpace.single 1 1) = (√(den (planeToTriangle p)))⁻¹ * -(8 / 5) -
        zx (planeToTriangle p) / (2 * den (planeToTriangle p) * √(den (planeToTriangle p))) *
          denSnd p := by
  obtain ⟨Z', hZ, hZ0, hZ1⟩ := exists_hasFDerivAt_zx p
  obtain ⟨Q', hQ, hQ0, hQ1⟩ := exists_hasFDerivAt_den p
  refine ⟨_, (hasFDerivAt_div_sqrt hZ hQ h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => planeMap_apply_zero q), ?_, ?_⟩
  · simp only [sub_apply, smul_apply, smul_eq_mul, hZ0, hQ0]
  · simp only [sub_apply, smul_apply, smul_eq_mul, hZ1, hQ1]

/-- The second coordinate of the map is differentiable in the plane; its partial derivatives. -/
theorem exists_hasFDerivAt_planeMap_one {p : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < den (planeToTriangle p)) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q => planeMap q 1) D p ∧
      D (EuclideanSpace.single 0 1) = (√(den (planeToTriangle p)))⁻¹ * (4 / 5) -
        zy (planeToTriangle p) / (2 * den (planeToTriangle p) * √(den (planeToTriangle p))) *
          denFst p ∧
      D (EuclideanSpace.single 1 1) = (√(den (planeToTriangle p)))⁻¹ * -(4 / 5) -
        zy (planeToTriangle p) / (2 * den (planeToTriangle p) * √(den (planeToTriangle p))) *
          denSnd p := by
  obtain ⟨Z', hZ, hZ0, hZ1⟩ := exists_hasFDerivAt_zy p
  obtain ⟨Q', hQ, hQ0, hQ1⟩ := exists_hasFDerivAt_den p
  refine ⟨_, (hasFDerivAt_div_sqrt hZ hQ h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => planeMap_apply_one q), ?_, ?_⟩
  · simp only [sub_apply, smul_apply, smul_eq_mul, hZ0, hQ0]
  · simp only [sub_apply, smul_apply, smul_eq_mul, hZ1, hQ1]

/-- The coordinates of the derivative of the map are the derivatives of its coordinates. -/
theorem fderiv_planeMap_apply {p : EuclideanSpace ℝ (Fin 2)} (h : 0 < den (planeToTriangle p))
    (i : Fin 2) {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun q => planeMap q i) D p) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ planeMap p v i = D v := by
  have hΦ : DifferentiableAt ℝ planeMap p := (contDiffAt_planeMap h).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun q => planeMap q i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp (fderiv ℝ planeMap p)) p :=
    (hasFDerivAt_coord (planeMap p) i).comp p hΦ.hasFDerivAt
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) (h1.unique hD)

/-- The Jacobian determinant of the map, in terms of its numerators `a`, `b`, the denominator
`Q = r ^ 2` and the partial derivatives `u`, `w` of the denominator. -/
theorem det_formula {r Q a b u w : ℝ} (hr : 0 < r) (hr2 : r ^ 2 = Q) :
    (r⁻¹ * -(8 / 5) - a / (2 * Q * r) * u) * (r⁻¹ * -(4 / 5) - b / (2 * Q * r) * w) -
        (r⁻¹ * -(8 / 5) - a / (2 * Q * r) * w) * (r⁻¹ * (4 / 5) - b / (2 * Q * r) * u) =
      (128 / 25 * Q - 8 / 5 * b * (u - w) + 4 / 5 * a * (u + w)) / (2 * Q ^ 2) := by
  subst hr2
  field_simp
  ring

/-- The numerator of the Jacobian determinant is a combination with positive coefficients of
the products `x j * x k * (x j + x k)` of the barycentric coordinates. -/
theorem jacobian_key (p : EuclideanSpace ℝ (Fin 2)) :
    128 / 25 * den (planeToTriangle p) -
        8 / 5 * zy (planeToTriangle p) * (denFst p - denSnd p) +
        4 / 5 * zx (planeToTriangle p) * (denFst p + denSnd p) =
      64 / 25 * (3 / 8 * (p 0 * p 1) * (p 0 + p 1) +
        5 / 16 * ((1 - p 0 - p 1) * p 1) * (1 - p 0 - p 1 + p 1) +
        5 / 16 * ((1 - p 0 - p 1) * p 0) * (1 - p 0 - p 1 + p 0)) := by
  rw [den_planeToTriangle, zx_planeToTriangle, zy_planeToTriangle, denFst, denSnd]
  ring

/-- A combination with positive coefficients of the products `x j * x k * (x j + x k)` of the
barycentric coordinates is positive away from the vertices. -/
theorem weight_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1) :
    0 < 3 / 8 * (b * c) * (b + c) + 5 / 16 * (a * c) * (a + c) + 5 / 16 * (a * b) * (a + b) := by
  have t1 : 0 ≤ 3 / 8 * (b * c) * (b + c) := by positivity
  have t2 : 0 ≤ 5 / 16 * (a * c) * (a + c) := by positivity
  have t3 : 0 ≤ 5 / 16 * (a * b) * (a + b) := by positivity
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hb.lt_or_eq with hb' | hb'
    · have : 0 < 5 / 16 * (a * b) * (a + b) := by positivity
      linarith
    · have hc' : 0 < c := by
        refine lt_of_le_of_ne hc fun h0 => ha1 ?_
        linarith
      have : 0 < 5 / 16 * (a * c) * (a + c) := by positivity
      linarith
  · have hb' : 0 < b := by
      refine lt_of_le_of_ne hb fun h0 => hc1 ?_
      linarith
    have hc' : 0 < c := by
      refine lt_of_le_of_ne hc fun h0 => hb1 ?_
      linarith
    have : 0 < 3 / 8 * (b * c) * (b + c) := by positivity
    linarith

/-- The Jacobian determinant of the map from the triangle to the disc, read in the plane, is
positive at every point of the closed triangle other than the vertices: there the map is an
orientation preserving immersion, the sides of the triangle included. -/
theorem det_fderiv_planeMap_pos {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
      fderiv ℝ planeMap p (EuclideanSpace.single i 1) := by
  have hQ : 0 < den (planeToTriangle p) := den_pos hp.1
  obtain ⟨DX, hDX, hX0, hX1⟩ := exists_hasFDerivAt_planeMap_zero hQ
  obtain ⟨DY, hDY, hY0, hY1⟩ := exists_hasFDerivAt_planeMap_one hQ
  have h0 : 0 ≤ 1 - p 0 - p 1 := hp.1.1 0
  have h1 : 0 ≤ p 0 := hp.1.1 1
  have h2 : 0 ≤ p 1 := hp.1.1 2
  have hJ := weight_pos h0 h1 h2 (by ring) (hp.2 0) (hp.2 1) (hp.2 2)
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  rw [fderiv_planeMap_apply hQ 0 hDX, fderiv_planeMap_apply hQ 0 hDX,
    fderiv_planeMap_apply hQ 1 hDY, fderiv_planeMap_apply hQ 1 hDY, hX0, hX1, hY0, hY1,
    det_formula (Real.sqrt_pos.2 hQ) (Real.sq_sqrt hQ.le), jacobian_key]
  positivity

end Surface.DiscTriangle
