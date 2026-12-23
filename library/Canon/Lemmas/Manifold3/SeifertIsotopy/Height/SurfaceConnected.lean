/-
The saddle surface is path connected.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SaddleSurface
import Mathlib.Analysis.Convex.PathConnected

/-!
# The saddle surface is path connected

Off the circle `θ = 0` the surface consists of two sheets, each the continuous image of an
annulus. Every point of the surface is the end of an arc into one of them, and both arcs from a
point with `s = 0` leave it into the two different sheets.

## Main results

* `Manifold3.SeifertIsotopy.IsSaddleProfile.isPathConnected_saddleSurface`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.IsSaddleProfile

variable {g : ℂ → ℝ} (hg : IsSaddleProfile g)
include hg

/-- Off `θ = 0` the square root is on the principal sheets. -/
theorem one_sub_value_mem_slitPlane (c : Circle) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) :
    1 - hg.value c θ ∈ slitPlane := by
  obtain ⟨hre, him⟩ := hg.value_re_im c θ
  rcases eq_or_ne θ π with rfl | hπ
  · left
    rw [sub_re, one_re, hre, Real.cos_pi]
    linarith [Real.exp_pos (hg.radius c π)]
  · right
    rw [sub_im, one_im, him, zero_sub, neg_ne_zero]
    refine mul_ne_zero (Real.exp_pos _).ne' fun h => hπ ?_
    rw [← sub_eq_zero]
    refine (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1]) (by linarith [hθ.2])).1 ?_
    rw [Real.sin_sub_pi, h, neg_zero]

/-- The point of the sheet `b` over `(c, θ)`. -/
def sheetPoint (b : Bool) (q : Circle × ℝ) : Circle × ℂ :=
  (q.1, sheetSign b * halfPower (1 - hg.value q.1 q.2))

theorem sheetPoint_mem (b : Bool) (q : Circle × ℝ) : hg.sheetPoint b q ∈ saddleSurface g :=
  hg.mem_of_sq_eq (θ := q.2) (by rw [mul_pow, sheetSign_sq, one_mul, halfPower_sq])

theorem joinedIn_sheetPoint (b : Bool) {q q' : Circle × ℝ} (hq : q.2 ∈ Ioo 0 (2 * π))
    (hq' : q'.2 ∈ Ioo 0 (2 * π)) :
    JoinedIn (saddleSurface g) (hg.sheetPoint b q) (hg.sheetPoint b q') := by
  have hS : IsPathConnected ((univ : Set Circle) ×ˢ Ioo (0 : ℝ) (2 * π)) :=
    isPathConnected_univ.prod ((convex_Ioo _ _).isPathConnected ⟨q.2, hq⟩)
  refine ((hS.image' fun p hp => ?_).joinedIn _ (mem_image_of_mem _ ⟨mem_univ _, hq⟩) _
    (mem_image_of_mem _ ⟨mem_univ _, hq'⟩)).mono
      (image_subset_iff.2 fun p _ => hg.sheetPoint_mem b p)
  refine (continuousAt_fst.prodMk (continuousAt_const.mul ?_)).continuousWithinAt
  exact ContinuousAt.cpow (continuousAt_const.sub hg.continuous_value.continuousAt)
    continuousAt_const (hg.one_sub_value_mem_slitPlane p.1 hp.2)

/-- A point with `s = 0` is joined to both sheets. -/
theorem joinedIn_zero (b : Bool) {c : Circle} (hc : (c : ℂ).re = 0) :
    JoinedIn (saddleSurface g) (c, 0) (hg.sheetPoint b (c, π)) := by
  have hP : IsPathConnected ((fun θ : ℝ => hg.sheetPoint b (c, θ)) '' Icc 0 π) := by
    refine ((convex_Icc _ _).isPathConnected ⟨0, le_rfl, Real.pi_pos.le⟩).image' fun θ hθ => ?_
    refine (continuousAt_const.prodMk (continuousAt_const.mul ?_)).continuousWithinAt
    have hv : ContinuousAt (fun θ : ℝ => 1 - hg.value c θ) θ :=
      continuousAt_const.sub
        (hg.continuous_value.comp (continuous_const.prodMk continuous_id)).continuousAt
    refine ContinuousAt.comp (g := halfPower) ?_ hv
    rcases hθ.1.eq_or_lt with rfl | h
    · rw [(hg.value_eq_one_iff ⟨by linarith [Real.pi_pos], Real.pi_pos⟩).2 ⟨rfl, hc⟩, sub_self]
      exact continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) (by norm_num)
    · exact continuousAt_cpow_const
        (hg.one_sub_value_mem_slitPlane c ⟨h, by linarith [hθ.2, Real.pi_pos]⟩)
  have h0 : hg.sheetPoint b (c, 0) = (c, 0) := by
    simp [sheetPoint, halfPower,
      (hg.value_eq_one_iff ⟨by linarith [Real.pi_pos], Real.pi_pos⟩).2 ⟨rfl, hc⟩]
  exact h0 ▸ (hP.joinedIn _ (mem_image_of_mem _ ⟨le_rfl, Real.pi_pos.le⟩) _
    (mem_image_of_mem _ ⟨Real.pi_pos.le, le_rfl⟩)).mono
      (image_subset_iff.2 fun θ _ => hg.sheetPoint_mem b (c, θ))

/-- Every point of the surface is joined to one of the sheets. -/
theorem exists_joinedIn_sheetPoint {p : Circle × ℂ} (hp : p ∈ saddleSurface g) :
    ∃ b, ∃ q : Circle × ℝ, q.2 ∈ Ioo 0 (2 * π) ∧
      JoinedIn (saddleSurface g) p (hg.sheetPoint b q) := by
  obtain ⟨c, s⟩ := p
  obtain ⟨θ, hθ, hv⟩ : ∃ θ ∈ Ico (0 : ℝ) (2 * π), 1 - s ^ 2 = hg.value c θ := by
    rcases le_or_gt 0 (arg (1 - s ^ 2)) with h | h
    · exact ⟨_, ⟨h, by linarith [arg_le_pi (1 - s ^ 2), Real.pi_pos]⟩,
        hg.eq_value hp (norm_mul_exp_arg_mul_I _).symm⟩
    · refine ⟨arg (1 - s ^ 2) + 2 * π,
        ⟨by linarith [neg_pi_lt_arg (1 - s ^ 2), Real.pi_pos], by linarith⟩, hg.eq_value hp ?_⟩
      rw [ofReal_add, add_mul, exp_add, show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring,
        exp_two_pi_mul_I, mul_one, norm_mul_exp_arg_mul_I]
  have hmain : ∀ θ ∈ Ioo 0 (2 * π), ∀ s : ℂ, s ^ 2 = 1 - hg.value c θ →
      ∃ b, (c, s) = hg.sheetPoint b (c, θ) := fun θ hθ s hs =>
    ⟨_, Prod.ext rfl (eq_sheetSign_mul_halfPower (hg.one_sub_value_mem_slitPlane c hθ) hs).1⟩
  have hs : s ^ 2 = 1 - hg.value c θ := by rw [← hv, sub_sub_cancel]
  rcases hθ.1.eq_or_lt with rfl | h0
  swap
  · obtain ⟨b, hb⟩ := hmain θ ⟨h0, hθ.2⟩ s hs
    exact ⟨b, (c, θ), ⟨h0, hθ.2⟩, hb ▸ JoinedIn.refl hp⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · exact ⟨true, (c, π), ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩,
      hg.joinedIn_zero true ((hg.eq_zero_or_eq hp).1 rfl)⟩
  let Q : ℝ → ℂ := fun u => (1 - hg.value c u) / s ^ 2
  have hQc : Continuous Q := (continuous_const.sub
    (hg.continuous_value.comp (continuous_const.prodMk continuous_id))).div_const _
  have hQ0 : Q 0 = 1 := by simp only [Q, ← hs]; exact div_self (pow_ne_zero 2 hs0)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_slitPlane.preimage hQc) 0
    (show Q 0 ∈ slitPlane by rw [hQ0]; exact one_mem_slitPlane)
  set θ₁ := min (δ / 2) π with hθ₁
  have hθ₁0 : 0 < θ₁ := lt_min (by linarith) Real.pi_pos
  let f : ℝ → Circle × ℂ := fun u => (c, s * halfPower (Q u))
  have hf : ∀ u, f u ∈ saddleSurface g := fun u => hg.mem_of_sq_eq (θ := u) (by
    rw [mul_pow, halfPower_sq, mul_div_cancel₀ _ (pow_ne_zero 2 hs0)])
  have hP : IsPathConnected (f '' Icc 0 θ₁) := by
    refine ((convex_Icc _ _).isPathConnected ⟨0, le_rfl, hθ₁0.le⟩).image' fun u hu => ?_
    refine (continuousAt_const.prodMk (continuousAt_const.mul ?_)).continuousWithinAt
    refine ContinuousAt.cpow hQc.continuousAt continuousAt_const (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    linarith [hu.2, min_le_left (δ / 2) π]
  obtain ⟨b, hb⟩ := hmain θ₁ ⟨hθ₁0, by linarith [min_le_right (δ / 2) π, Real.pi_pos]⟩
    (s * halfPower (Q θ₁)) (by rw [mul_pow, halfPower_sq, mul_div_cancel₀ _ (pow_ne_zero 2 hs0)])
  refine ⟨b, (c, θ₁), ⟨hθ₁0, by linarith [min_le_right (δ / 2) π, Real.pi_pos]⟩, hb ▸ ?_⟩
  have hf0 : f 0 = (c, s) := by simp [f, hQ0, halfPower]
  exact hf0 ▸ (hP.joinedIn _ (mem_image_of_mem _ ⟨le_rfl, hθ₁0.le⟩) _
    (mem_image_of_mem _ ⟨hθ₁0.le, le_rfl⟩)).mono (image_subset_iff.2 fun u _ => hf u)

/-- **The saddle surface is path connected.** -/
theorem isPathConnected_saddleSurface : IsPathConnected (saddleSurface g) := by
  set c₀ : Circle := Circle.exp (π / 2) with hc₀
  have hc : (c₀ : ℂ).re = 0 := by rw [hc₀, Circle.coe_exp, exp_ofReal_mul_I_re, Real.cos_pi_div_two]
  have h0 : ((c₀, 0) : Circle × ℂ) ∈ saddleSurface g := (hg.joinedIn_zero true hc).source_mem
  refine ⟨(c₀, 0), h0, fun {p} hp => ?_⟩
  obtain ⟨b, q, hq, hj⟩ := hg.exists_joinedIn_sheetPoint hp
  exact (hg.joinedIn_zero b hc).trans ((hg.joinedIn_sheetPoint b (q := (c₀, π))
    ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hq).trans hj.symm)

end Manifold3.SeifertIsotopy.IsSaddleProfile
