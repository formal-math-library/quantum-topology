/-
Choice of base points for blow-up arguments.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Point picking

Blow-up arguments for the curvature need base points near which the curvature is controlled by
its value at the point, on a ball that is large at the scale of that value.  Here `f` plays the
role of the scalar curvature; its values scale as inverse squares of distances.

* `PointPicking.exists_of_isCompact`: near a point with `f x > 0` there is `y` with `f x ≤ f y`
  and `f ≤ 4 f y` on the ball of radius `A / √(f y)` around `y`.
* `PointPicking.exists_of_bound_le_mul_sq`: if `f d(p, ·)²` is unbounded on a proper space there
  are such points whose ball is small against the distance to `p`, as small as desired.
-/

open Metric Set

namespace PointPicking

variable {X : Type*}

section Metric

variable [MetricSpace X]

/-- **Point picking.** If `f x > 0` and `f` is continuous on the compact closed ball of radius
`2 A / √(f x)` around `x`, some point `y` of that ball has `f x ≤ f y` and `f ≤ 4 f y` on the ball
of radius `A / √(f y)` around it; that ball lies in the first one. -/
theorem exists_of_isCompact {f : X → ℝ} {x : X} {A : ℝ} (hA : 0 < A) (hx : 0 < f x)
    (hK : IsCompact (closedBall x (2 * A / √(f x))))
    (hf : ContinuousOn f (closedBall x (2 * A / √(f x)))) :
    ∃ y, f x ≤ f y ∧ dist y x + A / √(f y) ≤ 2 * A / √(f x) ∧
      ∀ z, dist z y ≤ A / √(f y) → f z ≤ 4 * f y := by
  set ρ := 2 * A / √(f x) with hρ
  have hsx : 0 < √(f x) := Real.sqrt_pos.2 hx
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, mem_closedBall_self hρ0.le⟩
    (f := fun z => (ρ - dist z x) * √(f z))
    ((continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).mul
      (Real.continuous_sqrt.comp_continuousOn hf))
  have hval : 2 * A ≤ (ρ - dist y x) * √(f y) := by
    have h := hmax (mem_closedBall_self hρ0.le)
    simp only [mem_ofPred_eq, dist_self, sub_zero] at h
    rwa [hρ, div_mul_cancel₀ _ hsx.ne', ← hρ] at h
  have hsy : 0 < √(f y) := by
    by_contra h
    have : √(f y) = 0 := le_antisymm (not_lt.1 h) (Real.sqrt_nonneg _)
    rw [this, mul_zero] at hval
    linarith
  have hrad : 2 * (A / √(f y)) ≤ ρ - dist y x := by
    rw [← mul_div_assoc, div_le_iff₀ hsy]
    linarith
  have hxy : f x ≤ f y := by
    refine (Real.sqrt_le_sqrt_iff (Real.sqrt_pos.1 hsy).le).1 ?_
    have h1 : (ρ - dist y x) * √(f y) ≤ ρ * √(f y) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ dist_nonneg) hsy.le
    have h2 : ρ * √(f x) = 2 * A := div_mul_cancel₀ _ hsx.ne'
    exact le_of_mul_le_mul_left (by linarith) hρ0
  have hpos : 0 ≤ A / √(f y) := by positivity
  refine ⟨y, hxy, by linarith, fun z hz => ?_⟩
  have htri : dist z x ≤ dist z y + dist y x := dist_triangle z y x
  have hzK : z ∈ closedBall x ρ := by
    rw [mem_closedBall]
    linarith
  have hz' : (ρ - dist z x) * √(f z) ≤ (ρ - dist y x) * √(f y) := hmax hzK
  have h3 : (ρ - dist y x) / 2 * √(f z) ≤ (ρ - dist z x) * √(f z) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have h4 : √(f z) ≤ 2 * √(f y) := by
    have h5 : 0 < ρ - dist y x := by
      have : 0 < A / √(f y) := by positivity
      linarith
    refine le_of_mul_le_mul_left ?_ (half_pos h5)
    calc (ρ - dist y x) / 2 * √(f z) ≤ (ρ - dist y x) * √(f y) := h3.trans hz'
      _ = (ρ - dist y x) / 2 * (2 * √(f y)) := by ring
  calc f z ≤ √(f z) ^ 2 := by
        rcases le_total 0 (f z) with h | h
        · rw [Real.sq_sqrt h]
        · exact h.trans (sq_nonneg _)
    _ ≤ (2 * √(f y)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
    _ = 4 * f y := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_pos.1 hsy).le]; ring

/-- Points with large `f d(p, ·)²` in a proper space lie far from `p`: if that product is
unbounded, it is unbounded on the complement of every ball. -/
theorem exists_far_le_mul_sq [ProperSpace X] {f : X → ℝ} (hf : Continuous f) (p : X)
    (h : ∀ L : ℝ, ∃ x, L ≤ f x * dist x p ^ 2) (L : ℝ) :
    ∃ x, L ≤ dist x p ∧ L ≤ f x * dist x p ^ 2 := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall p L).bddAbove_image
    (f := fun x => f x * dist x p ^ 2) (by fun_prop)
  obtain ⟨x, hx⟩ := h (max L (C + 1))
  refine ⟨x, le_of_lt (not_le.1 fun hxp => ?_), (le_max_left _ _).trans hx⟩
  have h1 := hC ⟨x, mem_closedBall.2 hxp, rfl⟩
  have h2 := (le_max_right _ _).trans hx
  linarith

/-- **Point picking at infinity.** If `f d(p, ·)²` is unbounded on a proper space then for each
`A ≥ 1` there is a point `y` with `f y > 0` and `d(y, p) ≥ A`, near which `f ≤ 4 f y` on the ball
of radius `A / √(f y)`, a radius that is at most `d(y, p) / A`. -/
theorem exists_of_bound_le_mul_sq [ProperSpace X] {f : X → ℝ} (hf : Continuous f) (p : X)
    (h : ∀ L : ℝ, ∃ x, L ≤ f x * dist x p ^ 2) {A : ℝ} (hA : 1 ≤ A) :
    ∃ y, 0 < f y ∧ A ≤ dist y p ∧ A / √(f y) ≤ dist y p / A ∧
      ∀ z, dist z y ≤ A / √(f y) → f z ≤ 4 * f y := by
  have hA0 : 0 < A := one_pos.trans_le hA
  obtain ⟨x, hd, hx⟩ := exists_far_le_mul_sq hf p h (max (2 * A) ((4 * A ^ 2) ^ 2))
  set d := dist x p
  have hd' : 2 * A ≤ d := (le_max_left _ _).trans hd
  have hbig : (4 * A ^ 2) ^ 2 ≤ f x * d ^ 2 := (le_max_right _ _).trans hx
  have hd0 : 0 < d := by linarith
  have hx0 : 0 < f x := by
    have : 0 < f x * d ^ 2 := lt_of_lt_of_le (by positivity) hbig
    exact (mul_pos_iff_of_pos_right (by positivity)).1 this
  have hsx : 0 < √(f x) := Real.sqrt_pos.2 hx0
  obtain ⟨y, hxy, hdist, hball⟩ := exists_of_isCompact hA0 hx0 (isCompact_closedBall _ _)
    hf.continuousOn
  have hkey : A / √(f x) ≤ d / (4 * A) := by
    have h1 : 4 * A ^ 2 ≤ √(f x) * d := by
      rw [← Real.sqrt_sq (mul_nonneg hsx.le dist_nonneg)]
      refine (Real.le_sqrt (by positivity) (sq_nonneg _)).2 ?_
      rw [mul_pow √(f x) d 2, Real.sq_sqrt hx0.le]
      exact hbig
    rw [div_le_div_iff₀ hsx (by positivity)]
    linarith
  have hAy : A / √(f y) ≤ A / √(f x) :=
    div_le_div_of_nonneg_left hA0.le hsx (Real.sqrt_le_sqrt hxy)
  have htri : d ≤ dist y x + dist y p := dist_triangle_left x p y
  have hd2 : d / 2 ≤ dist y p := by
    have h1 : 2 * (A / √(f x)) ≤ d / 2 := by
      have : d / (4 * A) ≤ d / 4 :=
        div_le_div_of_nonneg_left dist_nonneg (by norm_num) (by linarith)
      linarith
    have h2 : 2 * A / √(f x) = 2 * (A / √(f x)) := mul_div_assoc 2 A _
    have h3 : 0 ≤ A / √(f y) := by positivity
    linarith
  refine ⟨y, hx0.trans_le hxy, by linarith, ?_, hball⟩
  calc A / √(f y) ≤ d / (4 * A) := hAy.trans hkey
    _ ≤ (2 * dist y p) / (4 * A) := by gcongr; linarith
    _ = dist y p / A / 2 := by field_simp; ring
    _ ≤ dist y p / A := half_le_self (by positivity)

end Metric

end PointPicking
