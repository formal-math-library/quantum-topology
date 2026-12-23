/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card

/-!
# The walk of a cocore past a link: order and calculus

Two facts used when the cocore of the dent walks along a segment past a link in general
position, with no manifold in them.

## Main results

* `Skein.Dent.rel_zero_one_of_finite`: a transitive relation on the real numbers which holds
  across the intervals of `[0, 1]` free of a finite set, and from just before to just after each
  point of the set, holds from `0` to `1`.
* `Skein.Dent.exists_forall_mul_pos`: a line through a point of a strand of the plane, not
  parallel to the strand, changes the side of the strand there, in the picture in which the
  strand is straight.
-/

open Set Filter Topology

namespace Skein

namespace Dent

/-- A transitive relation on the real numbers which holds across every interval of `[0, 1]`
free of a finite set `Λ` of points of `(0, 1)`, and from just before to just after every point
of `Λ`, holds from `0` to `1`. -/
theorem rel_zero_one_of_finite {Λ : Set ℝ} (hΛ : Λ.Finite) (hΛ01 : Λ ⊆ Ioo (0 : ℝ) 1)
    {P : ℝ → ℝ → Prop} (htrans : ∀ x y z, P x y → P y z → P x z)
    (hfree : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → Disjoint (Icc x y) Λ → P x y)
    (hcross : ∀ μ ∈ Λ, ∃ ε > 0, ∀ x y, 0 ≤ x → μ - ε < x → x < μ → μ < y → y < μ + ε →
      y ≤ 1 → P x y) :
    P 0 1 := by
  -- induction on the number of points of `Λ` after `x`
  have key : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ∉ Λ → (Λ ∩ Ici x).ncard ≤ n → P x 1 := by
    intro n
    induction n with
    | zero =>
      intro x hx0 hx1 _ hcard
      have hempty : Λ ∩ Ici x = ∅ :=
        (Set.ncard_eq_zero (hΛ.subset inter_subset_left)).1 (Nat.le_zero.1 hcard)
      refine hfree x 1 hx0 hx1 le_rfl (disjoint_left.2 fun y hy hyΛ => ?_)
      have : y ∈ Λ ∩ Ici x := ⟨hyΛ, hy.1⟩
      rw [hempty] at this
      exact this
    | succ n ih =>
      intro x hx0 hx1 hxΛ hcard
      by_cases hempty : Λ ∩ Ici x = ∅
      · refine hfree x 1 hx0 hx1 le_rfl (disjoint_left.2 fun y hy hyΛ => ?_)
        have : y ∈ Λ ∩ Ici x := ⟨hyΛ, hy.1⟩
        rw [hempty] at this
        exact this
      · -- the first point of `Λ` after `x`
        obtain ⟨μ, hμ, hmin⟩ := Set.exists_min_image (Λ ∩ Ici x) id
          (hΛ.subset inter_subset_left) (nonempty_iff_ne_empty.2 hempty)
        have hμΛ : μ ∈ Λ := hμ.1
        have hxμ : x < μ := lt_of_le_of_ne hμ.2 fun h => hxΛ (h ▸ hμΛ)
        have hμ1 : μ < 1 := (hΛ01 hμΛ).2
        obtain ⟨ε, hε, hcr⟩ := hcross μ hμΛ
        -- a point just before `μ`
        set x' : ℝ := (max x (μ - ε) + μ) / 2 with hx'
        have hmaxlt : max x (μ - ε) < μ := max_lt hxμ (by linarith)
        have hx'1 : max x (μ - ε) < x' := by rw [hx']; linarith
        have hx'2 : x' < μ := by rw [hx']; linarith
        have hxx' : x ≤ x' := (le_max_left _ _).trans hx'1.le
        -- a point just after `μ`, not in `Λ`
        obtain ⟨y', ⟨hy'1, hy'2⟩, hy'Λ⟩ :=
          ((Ioo_infinite (lt_min (lt_add_of_pos_right μ hε) hμ1)).sdiff hΛ).nonempty
        have hy'ε : y' < μ + ε := hy'2.trans_le (min_le_left _ _)
        have hy'le : y' ≤ 1 := (hy'2.trans_le (min_le_right _ _)).le
        have h1 : P x x' := by
          refine hfree x x' hx0 hxx' (hx'2.le.trans hμ1.le) (disjoint_left.2 fun y hy hyΛ => ?_)
          have := hmin y ⟨hyΛ, hy.1⟩
          exact absurd (hy.2.trans_lt hx'2) (not_lt.2 this)
        have h2 : P x' y' :=
          hcr x' y' (hx0.trans hxx') ((le_max_right _ _).trans_lt hx'1) hx'2 hy'1 hy'ε hy'le
        have h3 : P y' 1 := by
          refine ih y' (hx0.trans (hxμ.le.trans hy'1.le)) hy'le hy'Λ ?_
          have hss : Λ ∩ Ici y' ⊂ Λ ∩ Ici x := by
            refine ⟨fun z hz => ⟨hz.1, hxμ.le.trans (hy'1.le.trans hz.2)⟩, fun hsub => ?_⟩
            exact absurd (hsub hμ).2 (not_le.2 hy'1)
          have := Set.ncard_lt_ncard hss (hΛ.subset inter_subset_left)
          omega
        exact htrans x x' 1 h1 (htrans x' y' 1 h2 h3)
  exact key _ 0 le_rfl zero_le_one (fun h => lt_irrefl _ (hΛ01 h).1) le_rfl

/-- **The side of the strand changes.**  Let `H` straighten `β` at `p₀`, let `M` be a right
inverse of the derivative of `β` at `p₀` and `d` a vector whose second coordinate `(M d).2` in
the straightened picture does not vanish.  Then along the line `x ↦ β p₀ + x • d` the second
coordinate of the straightened picture has the sign of `(M d).2 * x`, for small `x ≠ 0`. -/
theorem exists_forall_mul_pos {β : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {p₀ : ℝ × ℝ}
    (hβ : DifferentiableAt ℝ β p₀) (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)
    (hM : ∀ v, fderiv ℝ β p₀ (M v) = v)
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hH : DifferentiableAt ℝ H (β p₀)) {δ : ℝ} (hδ : 0 < δ)
    (hHβ : ∀ q : ℝ × ℝ, ‖q‖ ≤ δ → H (β (p₀ + q)) = β p₀ + fderiv ℝ β p₀ q)
    {d : EuclideanSpace ℝ (Fin 2)} (hd : (M d).2 ≠ 0) :
    ∃ ε > 0, ∀ x : ℝ, |x| < ε → x ≠ 0 →
      0 < (M (H (β p₀ + x • d) - β p₀)).2 * ((M d).2 * x) := by
  -- the derivative of `H` at `β p₀` is the identity
  have hcomp : HasFDerivAt (fun p => H (β p)) ((fderiv ℝ H (β p₀)).comp (fderiv ℝ β p₀)) p₀ :=
    hH.hasFDerivAt.comp p₀ hβ.hasFDerivAt
  have haff : HasFDerivAt (fun p : ℝ × ℝ => β p₀ + fderiv ℝ β p₀ (p - p₀)) (fderiv ℝ β p₀) p₀ :=
    ((fderiv ℝ β p₀).hasFDerivAt.comp p₀ ((hasFDerivAt_id p₀).sub_const p₀)).const_add (β p₀)
  have hev : (fun p => H (β p)) =ᶠ[𝓝 p₀] fun p : ℝ × ℝ => β p₀ + fderiv ℝ β p₀ (p - p₀) := by
    filter_upwards [Metric.ball_mem_nhds p₀ hδ] with p hp
    have h1 := hHβ (p - p₀) (by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hp).le)
    rwa [add_sub_cancel] at h1
  have hder : (fderiv ℝ H (β p₀)).comp (fderiv ℝ β p₀) = fderiv ℝ β p₀ :=
    hcomp.unique (haff.congr_of_eventuallyEq hev)
  have hid : ∀ v, fderiv ℝ H (β p₀) v = v := by
    intro v
    have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (M v)) hder
    simpa [hM] using h1
  have hH0 : H (β p₀) = β p₀ := by
    have h1 := hHβ 0 (by simpa using hδ.le)
    simpa using h1
  -- the second coordinate of the straightened picture along the line
  set g : ℝ → ℝ := fun x => (M (H (β p₀ + x • d) - β p₀)).2 with hg
  have hline : HasDerivAt (fun x : ℝ => β p₀ + x • d) d 0 := by
    have h1 : HasDerivAt (fun x : ℝ => x • d) ((1 : ℝ) • d) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const d
    rw [one_smul] at h1
    exact h1.const_add (β p₀)
  have hH' : HasFDerivAt H (fderiv ℝ H (β p₀)) (β p₀ + (0 : ℝ) • d) := by
    rw [zero_smul, add_zero]
    exact hH.hasFDerivAt
  have hHline : HasDerivAt (fun x : ℝ => H (β p₀ + x • d)) d 0 := by
    have h1 := hH'.comp_hasDerivAt (0 : ℝ) hline
    rwa [hid] at h1
  have hgder : HasDerivAt g (M d).2 0 := by
    have h1 : HasDerivAt (fun x : ℝ => M (H (β p₀ + x • d) - β p₀)) (M d) 0 :=
      M.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hHline.sub_const (β p₀))
    exact h1.snd
  have hg0 : g 0 = 0 := by
    change (M (H (β p₀ + (0 : ℝ) • d) - β p₀)).2 = 0
    rw [zero_smul, add_zero, hH0, sub_self, map_zero]
    rfl
  -- the slope at `0` has the sign of the derivative
  have hslope := hgder.tendsto_slope_zero
  have hpos : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < (x⁻¹ • (g (0 + x) - g 0)) * (M d).2 :=
    (hslope.mul_const (M d).2).eventually (lt_mem_nhds (mul_self_pos.2 hd))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hpos)
  refine ⟨ε, hε, fun x hx hx0 => ?_⟩
  have h1 := hball (by rw [Real.dist_eq, sub_zero]; exact hx) hx0
  rw [zero_add, hg0, sub_zero, smul_eq_mul] at h1
  have h2 : g x * ((M d).2 * x) = x⁻¹ * g x * (M d).2 * (x * x) := by
    field_simp
  change 0 < g x * ((M d).2 * x)
  rw [h2]
  exact mul_pos h1 (mul_self_pos.2 hx0)

end Dent

end Skein
