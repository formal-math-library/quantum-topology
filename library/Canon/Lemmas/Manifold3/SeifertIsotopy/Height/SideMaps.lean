/-
The saddle surface over the torus, pushed into its sides.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Sheet
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideModel

/-!
# Pushing the saddle surface into its sides

Over a point `(c, ζ)` of the torus the saddle surface has the two points `(c, s)` with `1 - s²` a
positive multiple `torusValue (c, ζ)` of `ζ`. A square root of `1 - k * torusValue (c, ζ)` with `k`
below or above one gives a point above or below the surface. The multiple is at least one where
`re c` is not negative and at most one where it is not positive.

## Main definitions

* `Manifold3.SeifertIsotopy.IsSaddleProfile.torusValue`

## Main results

* `Manifold3.SeifertIsotopy.IsSaddleProfile.mem_upperRegion_of_lt_one`,
  `Manifold3.SeifertIsotopy.IsSaddleProfile.mem_lowerRegion_of_one_lt`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

theorem continuousAt_halfPower_of_re_nonneg {u : ℂ} (hu : 0 ≤ u.re) :
    ContinuousAt halfPower u := by
  rcases eq_or_ne u 0 with rfl | h0
  · exact continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) (by norm_num)
  · refine continuousAt_cpow_const (mem_slitPlane_iff.2 ?_)
    rcases hu.eq_or_lt with he | hlt
    · exact Or.inr fun hi => h0 (Complex.ext he.symm hi)
    · exact Or.inl hlt

namespace IsSaddleProfile

variable {g : ℂ → ℝ} (hg : IsSaddleProfile g)
include hg

/-- The value of `1 - s²` on the saddle surface over a point of the torus. -/
def torusValue (q : Circle × Circle) : ℂ :=
  hg.value q.1 (arg (q.2 : ℂ))

/-- The radius of that value. -/
def torusRadius (q : Circle × Circle) : ℝ :=
  Real.exp (hg.radius q.1 (arg (q.2 : ℂ)))

theorem torusRadius_pos (q : Circle × Circle) : 0 < hg.torusRadius q :=
  Real.exp_pos _

theorem torusValue_eq (q : Circle × Circle) :
    hg.torusValue q = (hg.torusRadius q : ℂ) * (q.2 : ℂ) := by
  rw [torusValue, torusRadius, value, exp_add, ofReal_exp, ← Circle.coe_exp, Circle.exp_arg]

theorem norm_torusValue (q : Circle × Circle) : ‖hg.torusValue q‖ = hg.torusRadius q := by
  rw [hg.torusValue_eq, norm_mul, norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (hg.torusRadius_pos q).le]

theorem torusValue_ne_zero (q : Circle × Circle) : hg.torusValue q ≠ 0 :=
  exp_ne_zero _

theorem continuous_torusValue : Continuous hg.torusValue :=
  (continuous_periodic_comp_arg (Z := Circle)
    (f := fun p : ℝ × Circle => hg.value p.2 p.1)
    (hg.continuous_value.comp continuous_swap) fun θ θ' c h => by
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
      rw [hn, hg.value_add_int]).comp (f := Prod.swap) continuous_swap

theorem continuous_torusRadius : Continuous hg.torusRadius :=
  hg.continuous_torusValue.norm.congr hg.norm_torusValue

theorem torusRadius_le_two (q : Circle × Circle) : hg.torusRadius q ≤ 2 := by
  have h1 := Real.exp_le_exp.2 (hg.radius_spec q.1 (arg (q.2 : ℂ))).1.2
  have h2 := Real.exp_bound_div_one_sub_of_interval' (show (0 : ℝ) < 1 / 4 by norm_num)
    (by norm_num)
  rw [torusRadius]
  norm_num at h2
  linarith

theorem one_le_torusRadius {q : Circle × Circle} (h : 0 ≤ (q.1 : ℂ).re) :
    1 ≤ hg.torusRadius q := by
  rw [torusRadius, Real.one_le_exp_iff, (hg.radius_spec q.1 (arg (q.2 : ℂ))).2]
  exact mul_nonneg h (hg.nonneg _)

theorem torusRadius_le_one {q : Circle × Circle} (h : (q.1 : ℂ).re ≤ 0) :
    hg.torusRadius q ≤ 1 := by
  rw [torusRadius, Real.exp_le_one_iff, (hg.radius_spec q.1 (arg (q.2 : ℂ))).2]
  exact mul_nonpos_of_nonpos_of_nonneg h (hg.nonneg _)

/-- At `k = 1` the point is on the surface. -/
theorem mem_saddleSurface_of_eq {q : Circle × Circle} {s : ℂ}
    (hs : 1 - s ^ 2 = hg.torusValue q) : (q.1, s) ∈ saddleSurface g :=
  hg.mem_of_sq_eq (θ := arg (q.2 : ℂ)) (by
    show s ^ 2 = 1 - hg.torusValue q
    rw [← hs, sub_sub_cancel])

theorem gap_torusValue (q : Circle × Circle) :
    Real.log ‖hg.torusValue q‖ - g (1 - hg.torusValue q) * (q.1 : ℂ).re = 0 := by
  rw [hg.norm_torusValue, torusRadius, Real.log_exp, sub_eq_zero]
  exact ((hg.radius_spec q.1 (arg (q.2 : ℂ))).2).trans (mul_comm _ _)

/-- A smaller multiple gives a point above. -/
theorem mem_upperRegion_of_lt_one {q : Circle × Circle} {s : ℂ} {k : ℝ} (hk0 : 0 < k) (hk : k < 1)
    (hs : 1 - s ^ 2 = (k : ℂ) * hg.torusValue q) : (q.1, s) ∈ upperRegion g := by
  show ‖1 - s ^ 2‖ < Real.exp (g (s ^ 2) * (q.1 : ℂ).re)
  have hne : (k : ℂ) * hg.torusValue q ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hk0.ne') (hg.torusValue_ne_zero q)
  have hs2 : s ^ 2 = 1 - (k : ℂ) * hg.torusValue q := by rw [← hs, sub_sub_cancel]
  by_contra hle
  rw [not_lt, hs, hs2, ← Real.le_log_iff_exp_le (norm_pos_iff.2 hne)] at hle
  have h := hg.gap_pos q.1 hne ((one_lt_inv₀ hk0).2 hk) (sub_nonneg.2 hle)
  rw [← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hk0.ne', ofReal_one, one_mul,
    hg.gap_torusValue] at h
  exact lt_irrefl _ h

/-- A larger multiple gives a point below. -/
theorem mem_lowerRegion_of_one_lt {q : Circle × Circle} {s : ℂ} {k : ℝ} (hk : 1 < k)
    (hs : 1 - s ^ 2 = (k : ℂ) * hg.torusValue q) : (q.1, s) ∈ lowerRegion g := by
  show Real.exp (g (s ^ 2) * (q.1 : ℂ).re) < ‖1 - s ^ 2‖
  have hne : (k : ℂ) * hg.torusValue q ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 (by linarith)) (hg.torusValue_ne_zero q)
  have hs2 : s ^ 2 = 1 - (k : ℂ) * hg.torusValue q := by rw [← hs, sub_sub_cancel]
  rw [hs, hs2, ← Real.lt_log_iff_exp_lt (norm_pos_iff.2 hne)]
  exact sub_pos.1 (hg.gap_pos q.1 (hg.torusValue_ne_zero q) hk (hg.gap_torusValue q).ge)

end IsSaddleProfile

end Manifold3.SeifertIsotopy

end
