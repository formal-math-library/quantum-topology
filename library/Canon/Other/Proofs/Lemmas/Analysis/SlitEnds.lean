/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.Analysis.SlitPlane
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv

/-!
# The three ends of the plane with two slits in polar coordinates

Near each of the ends `-1`, `1` and `∞` the directions within an eighth of a turn of the direction
away from the slits are pulled back to the disc as arcs, which run monotonely into the circle near
`-1`, `1` and `I`. So a circle of radius close to one crosses each of them once, at a depth that
depends continuously on the direction, and the places of these crossings on the circle are
monotone in the direction and separate the three ends.

## Main declarations

* `slitEnd`: polar coordinates at the three ends;
* `exists_slitLevel`: the depth at which a direction meets a circle;
* `strictMonoOn_or_strictAntiOn_circlePlace`: order along the circle and in the direction agree.
-/

open Metric Set Filter
open scoped Real Topology

noncomputable section

namespace Complex

/-- Polar coordinates at the ends `-1`, `1` and `∞`, with the angle in turns and zero in the
direction away from the slits, upwards at `∞`. -/
def slitEnd (l : Fin 3) (r t : ℝ) : ℂ :=
  ![-1 + r * exp ((2 * π * t : ℝ) * I), 1 - r * exp ((2 * π * t : ℝ) * I),
    (r⁻¹ : ℝ) * exp ((2 * π * (t + 1 / 4) : ℝ) * I)] l

/-- The points of the circle into which the three ends run. -/
def slitPole : Fin 3 → ℂ := ![-1, 1, I]

/-- The place of a point on the edge of the half plane that a disc about the origin becomes when
its lowest point is sent to infinity. -/
def circlePlace (u : ℂ) : ℝ := u.re / (‖u‖ + u.im)

variable {l : Fin 3} {r t : ℝ}

private theorem fin_three (l : Fin 3) : l = 0 ∨ l = 1 ∨ l = 2 := by
  fin_cases l <;> simp

theorem slitEnd_add_int (l : Fin 3) (r t : ℝ) (m : ℤ) : slitEnd l r (t + m) = slitEnd l r t := by
  have h : ∀ s : ℝ, exp ((2 * π * (s + m) : ℝ) * I) = exp ((2 * π * s : ℝ) * I) := fun s => by
    rw [show ((2 * π * (s + m) : ℝ) : ℂ) * I = (2 * π * s : ℝ) * I + m * (2 * π * I) by
      push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rcases fin_three l with rfl | rfl | rfl <;> simp only [slitEnd, Matrix.cons_val] <;>
    simp [-ofReal_mul, h, add_right_comm t (m : ℝ)]

theorem continuousOn_slitEnd (l : Fin 3) :
    ContinuousOn (fun q : ℝ × ℝ => slitEnd l q.1 q.2) (Ioi 0 ×ˢ univ) := by
  rcases fin_three l with rfl | rfl | rfl <;> simp only [slitEnd, Matrix.cons_val]
  · exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.continuousOn (by fun_prop)
  · exact ((continuous_ofReal.comp_continuousOn
      (continuousOn_fst.inv₀ fun q hq => ne_of_gt hq.1))).mul
        (Continuous.continuousOn (by fun_prop))

theorem abs_two_pi_mul_le (ht : |t| ≤ 1 / 8) : |2 * π * t| ≤ π / 3 := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  nlinarith [Real.pi_pos]

private theorem im_infty_pos (ht : |t| ≤ 1 / 8) (hr : 0 < r) :
    0 < ((r⁻¹ : ℝ) * exp ((2 * π * (t + 1 / 4) : ℝ) * I) : ℂ).im := by
  rw [im_ofReal_mul, exp_ofReal_mul_I_im]
  refine mul_pos (inv_pos.2 hr) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) <;>
    nlinarith [abs_le.1 ht, Real.pi_pos]

theorem slitEnd_mem (l : Fin 3) (ht : |t| ≤ 1 / 8) (hr : 0 < r) (hr1 : r ≤ 1 / 200) :
    slitEnd l r t ∈ doubleSlitPlane := by
  have h := neg_one_add_ray_mem (abs_two_pi_mul_le ht) hr (by linarith)
  rcases fin_three l with rfl | rfl | rfl <;> simp only [slitEnd, Matrix.cons_val]
  · exact h
  · show (1 - r * exp ((2 * π * t : ℝ) * I) : ℂ) ∈ doubleSlitPlane
    rw [← neg_mem_doubleSlitPlane, show -(1 - r * exp ((2 * π * t : ℝ) * I) : ℂ) =
      -1 + r * exp ((2 * π * t : ℝ) * I) by ring]
    exact h
  · exact Or.inl (im_infty_pos ht hr).ne'

theorem continuousOn_slitMap_symm_slitEnd (l : Fin 3) :
    ContinuousOn (fun q : ℝ × ℝ => slitMap.symm (slitEnd l q.1 q.2))
      (Ioc 0 (1 / 200) ×ˢ Icc (-(1 / 8)) (1 / 8)) := by
  refine slitMap.symm.continuousOn.comp
    ((continuousOn_slitEnd l).mono (prod_mono Ioc_subset_Ioi_self (subset_univ _))) ?_
  exact fun q hq => slitEnd_mem l (abs_le.2 hq.2) hq.1.1 hq.1.2

theorem norm_slitMap_symm_slitEnd_sub_le (l : Fin 3) (ht : |t| ≤ 1 / 8) (hr : 0 < r)
    (hr1 : r ≤ 1 / 200) : ‖slitMap.symm (slitEnd l r t) - slitPole l‖ ≤ √(2 * r) := by
  rcases fin_three l with rfl | rfl | rfl <;> simp only [slitEnd, slitPole, Matrix.cons_val]
  · simpa [sub_neg_eq_add] using
      norm_slitMap_symm_add_one_le (abs_two_pi_mul_le ht) hr (by linarith)
  · exact norm_slitMap_symm_sub_one_le (abs_two_pi_mul_le ht) hr (by linarith)
  · refine (norm_slitMap_symm_sub_I_le (im_infty_pos ht hr)).trans ?_
    show 2 / ‖((r⁻¹ : ℝ) : ℂ) * exp ((2 * π * (t + 1 / 4) : ℝ) * I)‖ ≤ _
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity),
      div_inv_eq_mul, Real.le_sqrt (by positivity) (by positivity)]
    nlinarith

theorem norm_slitMap_symm_slitEnd_sub_le' (l : Fin 3) (ht : |t| ≤ 1 / 8) (hr : 0 < r)
    (hr1 : r ≤ 1 / 200) : ‖slitMap.symm (slitEnd l r t) - slitPole l‖ ≤ 1 / 10 := by
  refine (norm_slitMap_symm_slitEnd_sub_le l ht hr hr1).trans ?_
  rw [Real.sqrt_le_left (by norm_num)]
  linarith

/-- Along a direction of an end the modulus of the preimage decreases with the depth. -/
theorem exists_hasDerivAt_norm_slitEnd (l : Fin 3) (ht : |t| ≤ 1 / 8) (hr : 0 < r)
    (hr1 : r ≤ 1 / 200) :
    ∃ d < 0, HasDerivAt (fun x => ‖slitMap.symm (slitEnd l x t)‖) d r := by
  rcases fin_three l with rfl | rfl | rfl <;> simp only [slitEnd, Matrix.cons_val]
  · exact exists_hasDerivAt_norm_slitMap_symm (abs_two_pi_mul_le ht) hr hr1
  · exact exists_hasDerivAt_norm_slitMap_symm_one (abs_two_pi_mul_le ht) hr hr1
  · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_norm_slitMap_symm_ray (inv_pos.2 hr)
      (Or.inl (im_infty_pos ht hr).ne')
    exact ⟨_, mul_neg_of_pos_of_neg hd (neg_neg_of_pos (by positivity)),
      h.comp r (hasDerivAt_inv hr.ne')⟩

theorem strictAntiOn_norm_slitEnd (l : Fin 3) (ht : |t| ≤ 1 / 8) :
    StrictAntiOn (fun x => ‖slitMap.symm (slitEnd l x t)‖) (Ioc 0 (1 / 200)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨d, -, h⟩ := exists_hasDerivAt_norm_slitEnd l ht hx.1 hx.2
    exact h.continuousAt.continuousWithinAt
  · rw [interior_Ioc] at hx
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_norm_slitEnd l ht hx.1 hx.2.le
    exact h.deriv.symm ▸ hd

/-- The coordinates at the three ends do not overlap. -/
theorem eq_of_slitEnd_eq {l' : Fin 3} {r' t' : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 200) (hr' : 0 < r')
    (hr1' : r' ≤ 1 / 200) (h : slitEnd l r t = slitEnd l' r' t') :
    l = l' ∧ r = r' ∧ ∃ m : ℤ, t' = t + m := by
  have key : ∀ (k : Fin 3) {x s : ℝ}, 0 < x → x ≤ 1 / 200 →
      ‖slitEnd k x s - ![-1, 1, 0] k‖ = (![x, x, x⁻¹] k : ℝ) ∧
      (k ≠ 2 → ‖slitEnd k x s‖ ≤ 2) := fun k x s hx hx1 => by
    have e1 : ∀ a : ℝ, ‖(x : ℂ) * exp ((a : ℂ) * I)‖ = x := fun a => by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hx.le]
    rcases fin_three k with rfl | rfl | rfl <;> simp only [slitEnd, Matrix.cons_val] <;>
      refine ⟨?_, fun hk => ?_⟩
    · simpa [sub_neg_eq_add, -ofReal_mul] using e1 (2 * π * s)
    · exact (norm_add_le _ _).trans (by rw [norm_neg, norm_one, e1]; linarith)
    · simpa [-ofReal_mul] using e1 (2 * π * s)
    · exact (norm_sub_le _ _).trans (by rw [norm_one, e1]; linarith)
    · simp [-ofReal_mul, norm_exp_ofReal_mul_I, abs_of_pos hx]
    · exact absurd rfl hk
  have hsep : l = l' := by
    have h1 := key l (s := t) hr hr1
    have h2 := key l' (s := t') hr' hr1'
    rw [← h] at h2
    have big : ∀ {x : ℝ}, 0 < x → x ≤ 1 / 200 → 200 ≤ x⁻¹ := fun hx hx1 => by
      rw [le_inv_comm₀ (by norm_num) hx]
      simpa using hx1
    have := big hr hr1
    have := big hr' hr1'
    have htri := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) (slitEnd l r t) (-1)
    rw [show (1 : ℂ) - -1 = 2 by norm_num, RCLike.norm_ofNat,
      norm_sub_rev (1 : ℂ) (slitEnd l r t)] at htri
    rcases fin_three l with rfl | rfl | rfl <;> rcases fin_three l' with rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp at h1 h2 htri; linarith)
  subst hsep
  have hr2 : r = r' := by
    have e := (key l (s := t) hr hr1).1.symm.trans (h ▸ (key l (s := t') hr' hr1').1)
    rcases fin_three l with rfl | rfl | rfl <;> simp at e <;> exact e
  subst hr2
  refine ⟨rfl, rfl, ?_⟩
  have hexp : exp ((2 * π * t' : ℝ) * I) = exp ((2 * π * t : ℝ) * I) := by
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    rcases fin_three l with rfl | rfl | rfl <;> simp only [slitEnd, Matrix.cons_val] at h
    · exact (mul_left_cancel₀ hr0 (add_left_cancel h)).symm
    · exact (mul_left_cancel₀ hr0 (sub_right_inj.1 h)).symm
    · have h' := mul_left_cancel₀ (ofReal_ne_zero.2 (inv_ne_zero hr.ne')) h
      simp only [show ∀ s : ℝ,
        ((2 * π * (s + 1 / 4) : ℝ) : ℂ) * I = (2 * π * s : ℝ) * I + π / 2 * I from
        fun s => by push_cast; ring, exp_add] at h'
      exact (mul_right_cancel₀ (exp_ne_zero _) h').symm
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 hexp
  refine ⟨m, ?_⟩
  have := congrArg im hm
  simp at this
  nlinarith [Real.pi_pos]

/-- A circle of radius close to one meets each direction of an end once, continuously in the
direction, and it is outside the circle exactly nearer to the end. -/
theorem exists_slitLevel (l : Fin 3) {ρ c : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 200)
    (hc : ∀ t ∈ Icc (-(1 / 8) : ℝ) (1 / 8), ‖slitMap.symm (slitEnd l ρ t)‖ < c) (hc1 : c < 1) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (-(1 / 8)) (1 / 8)) ∧
      ∀ t ∈ Icc (-(1 / 8) : ℝ) (1 / 8), g t ∈ Ioo 0 ρ ∧ ‖slitMap.symm (slitEnd l (g t) t)‖ = c ∧
        ∀ x ∈ Ioc 0 ρ, (c ≤ ‖slitMap.symm (slitEnd l x t)‖ ↔ x ≤ g t) := by
  set f : ℝ → ℝ → ℝ := fun t x => ‖slitMap.symm (slitEnd l x t)‖
  have hanti : ∀ t ∈ Icc (-(1 / 8) : ℝ) (1 / 8), StrictAntiOn (f t) (Ioc 0 ρ) := fun t ht =>
    (strictAntiOn_norm_slitEnd l (abs_le.2 ht)).mono (Ioc_subset_Ioc_right hρ1)
  have hcont : ContinuousOn (fun q : ℝ × ℝ => f q.2 q.1) (Ioc 0 ρ ×ˢ Icc (-(1 / 8)) (1 / 8)) :=
    ((continuousOn_slitMap_symm_slitEnd l).mono
      (prod_mono (Ioc_subset_Ioc_right hρ1) subset_rfl)).norm
  have hex : ∀ t : ℝ, ∃ x, t ∈ Icc (-(1 / 8) : ℝ) (1 / 8) → x ∈ Ioo 0 ρ ∧ f t x = c := fun t => by
    by_cases ht : t ∈ Icc (-(1 / 8) : ℝ) (1 / 8)
    · obtain ⟨x₀, hx₀, hx₀ρ, hfx₀⟩ : ∃ x₀, 0 < x₀ ∧ x₀ < ρ ∧ c < f t x₀ := by
        have h0 : 0 < 1 - c := sub_pos.2 hc1
        refine ⟨min (ρ / 2) ((1 - c) ^ 2 / 4), lt_min (half_pos hρ) (by positivity),
          (min_le_left _ _).trans_lt (half_lt_self hρ), ?_⟩
        set x := min (ρ / 2) ((1 - c) ^ 2 / 4)
        have hx : 0 < x := lt_min (half_pos hρ) (by positivity)
        have h1 := norm_slitMap_symm_slitEnd_sub_le l (abs_le.2 ht) hx
          (by linarith [min_le_left (ρ / 2) ((1 - c) ^ 2 / 4)])
        have h2 : √(2 * x) < 1 - c := by
          rw [Real.sqrt_lt' h0]
          nlinarith [min_le_right (ρ / 2) ((1 - c) ^ 2 / 4), pow_pos h0 2]
        have h3 : ‖slitPole l‖ = 1 := by rcases fin_three l with rfl | rfl | rfl <;> simp [slitPole]
        have h4 := norm_sub_norm_le (slitPole l) (slitMap.symm (slitEnd l x t))
        rw [norm_sub_rev] at h4
        show c < ‖slitMap.symm (slitEnd l x t)‖
        linarith
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hx₀ρ.le
        (hcont.comp (f := fun x => (x, t)) (Continuous.continuousOn (by fun_prop))
          fun x hx => ⟨⟨hx₀.trans_le hx.1, hx.2⟩, ht⟩) ⟨(hc t ht).le, hfx₀.le⟩
      refine ⟨x, fun _ => ⟨⟨hx₀.trans_le hx.1, hx.2.lt_of_ne ?_⟩, hfx⟩⟩
      rintro rfl
      exact (hc t ht).ne hfx
    · exact ⟨0, fun h => absurd h ht⟩
  choose g hg using hex
  refine ⟨g, fun t ht => Metric.continuousWithinAt_iff'.2 fun ε hε => ?_, fun t ht =>
    ⟨(hg t ht).1, (hg t ht).2, fun x hx => ?_⟩⟩
  · obtain ⟨⟨hg0, hgρ⟩, hgc⟩ := hg t ht
    set η := min (ε / 2) (min (g t / 2) ((ρ - g t) / 2)) with hη
    have hη0 : 0 < η := lt_min (half_pos hε) (lt_min (half_pos hg0) (half_pos (sub_pos.2 hgρ)))
    have hη1 : η ≤ g t / 2 ∧ η ≤ (ρ - g t) / 2 ∧ η ≤ ε / 2 :=
      ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
        min_le_left _ _⟩
    have hlo : g t - η ∈ Ioc 0 ρ := ⟨by linarith, by linarith⟩
    have hhi : g t + η ∈ Ioc 0 ρ := ⟨by linarith, by linarith⟩
    have hev : ∀ {x : ℝ}, x ∈ Ioc 0 ρ →
        Tendsto (fun s => f s x) (𝓝[Icc (-(1 / 8) : ℝ) (1 / 8)] t) (𝓝 (f t x)) := fun hx =>
      (hcont.comp (f := fun s : ℝ => (_, s)) (Continuous.continuousOn (by fun_prop))
        fun s hs => ⟨hx, hs⟩).continuousWithinAt ht
    filter_upwards [(hev hlo).eventually (lt_mem_nhds (show c < f t (g t - η) from
        hgc ▸ hanti t ht hlo ⟨hg0, hgρ.le⟩ (by linarith))),
      (hev hhi).eventually (gt_mem_nhds (show f t (g t + η) < c from
        hgc ▸ hanti t ht ⟨hg0, hgρ.le⟩ hhi (by linarith))), self_mem_nhdsWithin] with s h1 h2 hs
    obtain ⟨⟨hs0, hsρ⟩, hsc⟩ := hg s hs
    rw [← hsc, (hanti s hs).lt_iff_gt ⟨hs0, hsρ.le⟩ hlo] at h1
    rw [← hsc, (hanti s hs).lt_iff_gt hhi ⟨hs0, hsρ.le⟩] at h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · obtain ⟨⟨hg0, hgρ⟩, hgc⟩ := hg t ht
    rw [← hgc]
    exact (hanti t ht).le_iff_ge ⟨hg0, hgρ.le⟩ hx

/-- The depth of a point at an end. -/
def slitDepth (l : Fin 3) (z : ℂ) : ℝ := ![‖z + 1‖, ‖z - 1‖, ‖z‖⁻¹] l

theorem slitDepth_slitEnd (l : Fin 3) (hr : 0 < r) (t : ℝ) : slitDepth l (slitEnd l r t) = r := by
  have e : ∀ a : ℝ, ‖(r : ℂ) * exp ((a : ℂ) * I)‖ = r := fun a => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
  rcases fin_three l with rfl | rfl | rfl <;> simp only [slitDepth, slitEnd, Matrix.cons_val]
  · simpa [add_comm, -ofReal_mul] using e (2 * π * t)
  · simpa [-ofReal_mul] using e (2 * π * t)
  · simp [-ofReal_mul, norm_exp_ofReal_mul_I, abs_of_pos hr]

/-- Polar coordinates at an end avoid the two finite ends. -/
theorem slitEnd_mem_compl (l : Fin 3) (hr : 0 < r) (hr1 : r < 1) (t : ℝ) :
    slitEnd l r t ∈ ({-1, 1}ᶜ : Set ℂ) := by
  have hw : ‖(r : ℂ) * exp ((2 * π * t : ℝ) * I)‖ = r := by
    rw [norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg hr.le,
      mul_one]
  have hi : 1 < r⁻¹ := (one_lt_inv₀ hr).2 hr1
  have h0 : (r : ℂ) * exp ((2 * π * t : ℝ) * I) ≠ 0 := fun h => by
    rw [h, norm_zero] at hw
    exact hr.ne hw
  have h2 : (r : ℂ) * exp ((2 * π * t : ℝ) * I) ≠ 2 := fun h => by
    rw [h, Complex.norm_two] at hw
    linarith
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  fin_cases l
  · show ¬(-1 + _ : ℂ) = -1 ∧ ¬(-1 + _ : ℂ) = 1
    exact ⟨fun h => h0 (by linear_combination h), fun h => h2 (by linear_combination h)⟩
  · show ¬(1 - _ : ℂ) = -1 ∧ ¬(1 - _ : ℂ) = 1
    exact ⟨fun h => h2 (by linear_combination -h), fun h => h0 (by linear_combination -h)⟩
  · have h3 : ‖slitEnd 2 r t‖ = r⁻¹ := by
      show ‖(r⁻¹ : ℝ) * exp ((2 * π * (t + 1 / 4) : ℝ) * I)‖ = r⁻¹
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one,
        norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    constructor <;> intro h <;> simp [show slitEnd 2 r t = _ from h] at h3 <;> linarith

theorem slitDepth_pos (l : Fin 3) {z : ℂ} (h1 : z ≠ -1) (h2 : z ≠ 1) (h0 : z ≠ 0) :
    0 < slitDepth l z := by
  rcases fin_three l with rfl | rfl | rfl <;> simp only [slitDepth, Matrix.cons_val]
  · exact norm_pos_iff.2 fun e => h1 (eq_neg_of_add_eq_zero_left e)
  · exact norm_pos_iff.2 (sub_ne_zero.2 h2)
  · exact inv_pos.2 (norm_pos_iff.2 h0)

theorem differentiableAt_slitDepth (l : Fin 3) {z : ℂ} (h1 : z ≠ -1) (h2 : z ≠ 1) (h0 : z ≠ 0) :
    DifferentiableAt ℝ (slitDepth l) z := by
  rcases fin_three l with rfl | rfl | rfl <;> unfold slitDepth <;> simp only [Matrix.cons_val]
  · exact (differentiableAt_id.add_const 1).norm ℂ fun e => h1 (eq_neg_of_add_eq_zero_left e)
  · exact (differentiableAt_id.sub_const 1).norm ℂ (sub_ne_zero.2 h2)
  · exact ((differentiableAt_id (𝕜 := ℝ)).norm ℂ h0).inv (norm_ne_zero_iff.2 h0)

theorem differentiableAt_slitEnd (l : Fin 3) (hr : r ≠ 0) (t : ℝ) :
    DifferentiableAt ℝ (fun x => slitEnd l x t) r := by
  rcases fin_three l with rfl | rfl | rfl <;> simp only [slitEnd, Matrix.cons_val]
  · exact (differentiableAt_const _).add (ofRealCLM.differentiableAt.mul_const _)
  · exact (differentiableAt_const _).sub (ofRealCLM.differentiableAt.mul_const _)
  · exact (ofRealCLM.differentiableAt.comp r (differentiableAt_inv hr)).mul_const _

/-- The block of a point of a circle near one of the three ends. -/
theorem circlePlace_of_sub_slitPole {u : ℂ} (l : Fin 3) (h : ‖u - slitPole l‖ ≤ 1 / 10) :
    0 < ‖u‖ + u.im ∧ (![circlePlace u < -(1 / 2), 1 / 2 < circlePlace u,
      |circlePlace u| < 1 / 2] l) := by
  have h3 : ‖slitPole l‖ = 1 := by rcases fin_three l with rfl | rfl | rfl <;> simp [slitPole]
  have hn : 9 / 10 ≤ ‖u‖ := by
    have := norm_sub_norm_le (slitPole l) u
    rw [norm_sub_rev] at this
    linarith
  have hn' : ‖u‖ ≤ 11 / 10 := by linarith [norm_sub_norm_le u (slitPole l)]
  obtain ⟨hre, hre'⟩ := abs_le.1 ((abs_re_le_norm _).trans h)
  obtain ⟨him, him'⟩ := abs_le.1 ((abs_im_le_norm _).trans h)
  rcases fin_three l with rfl | rfl | rfl <;> simp [slitPole] at hre hre' him him' ⊢ <;>
    refine ⟨by linarith, ?_⟩
  · rw [circlePlace, div_lt_iff₀ (by linarith)]; linarith
  · rw [circlePlace, lt_div_iff₀ (by linarith)]; linarith
  · rw [circlePlace, abs_div, abs_of_pos (show 0 < ‖u‖ + u.im by linarith),
      div_lt_iff₀ (by linarith)]
    rw [abs_lt]
    constructor <;> linarith

/-- Two points of a circle about the origin with the same place are equal. -/
theorem eq_of_circlePlace_eq {u v : ℂ} (hn : ‖u‖ = ‖v‖) (hu : 0 < ‖u‖ + u.im)
    (hv : 0 < ‖v‖ + v.im) (h : circlePlace u = circlePlace v) : u = v := by
  have key : ∀ {w : ℂ}, 0 < ‖w‖ + w.im →
      (circlePlace w ^ 2 + 1) * (‖w‖ + w.im) = 2 * ‖w‖ := fun {w} hw => by
    have hsq : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
      rw [← normSq_eq_norm_sq, normSq_apply]
    rw [circlePlace, div_pow, div_add_one (pow_ne_zero 2 hw.ne'), div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero 2 hw.ne')]
    linear_combination (-(‖w‖ + w.im)) * hsq
  have e : ‖u‖ + u.im = ‖v‖ + v.im := by
    refine mul_left_cancel₀ (by positivity : (circlePlace u ^ 2 + 1) ≠ 0) ?_
    rw [key hu, h, key hv, hn]
  refine Complex.ext ?_ (by linarith)
  rw [circlePlace, circlePlace, e, div_eq_div_iff hv.ne' hv.ne'] at h
  exact mul_right_cancel₀ hv.ne' h

/-- **Order at an end.** Where the directions of an end meet a circle, their places on it are
monotone in the direction. -/
theorem strictMonoOn_or_strictAntiOn_circlePlace (l : Fin 3) {ρ c : ℝ} (hρ1 : ρ ≤ 1 / 200)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-(1 / 8)) (1 / 8)))
    (hgc : ∀ t ∈ Icc (-(1 / 8) : ℝ) (1 / 8),
      g t ∈ Ioc 0 ρ ∧ ‖slitMap.symm (slitEnd l (g t) t)‖ = c) :
    StrictMonoOn (fun t => circlePlace (slitMap.symm (slitEnd l (g t) t)))
        (Icc (-(1 / 8)) (1 / 8)) ∨
      StrictAntiOn (fun t => circlePlace (slitMap.symm (slitEnd l (g t) t)))
        (Icc (-(1 / 8)) (1 / 8)) := by
  have hU : ContinuousOn (fun t => slitMap.symm (slitEnd l (g t) t)) (Icc (-(1 / 8)) (1 / 8)) :=
    (continuousOn_slitMap_symm_slitEnd l).comp (f := fun t => (g t, t))
      (hg.prodMk continuousOn_id) fun t ht => ⟨⟨(hgc t ht).1.1, (hgc t ht).1.2.trans hρ1⟩, ht⟩
  have hpos : ∀ t ∈ Icc (-(1 / 8) : ℝ) (1 / 8),
      0 < ‖slitMap.symm (slitEnd l (g t) t)‖ + (slitMap.symm (slitEnd l (g t) t)).im := fun t ht =>
    (circlePlace_of_sub_slitPole l (norm_slitMap_symm_slitEnd_sub_le' l (abs_le.2 ht) (hgc t ht).1.1
      ((hgc t ht).1.2.trans hρ1))).1
  refine ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) ?_ fun s hs t ht h => ?_
  · exact (continuous_re.comp_continuousOn hU).div
      (hU.norm.add (continuous_im.comp_continuousOn hU)) fun t ht => (hpos t ht).ne'
  · have hu := eq_of_circlePlace_eq ((hgc s hs).2.trans (hgc t ht).2.symm) (hpos s hs) (hpos t ht) h
    have hms := slitEnd_mem l (abs_le.2 hs) (hgc s hs).1.1 ((hgc s hs).1.2.trans hρ1)
    have hmt := slitEnd_mem l (abs_le.2 ht) (hgc t ht).1.1 ((hgc t ht).1.2.trans hρ1)
    obtain ⟨-, -, m, hm⟩ := eq_of_slitEnd_eq (hgc s hs).1.1 ((hgc s hs).1.2.trans hρ1)
      (hgc t ht).1.1 ((hgc t ht).1.2.trans hρ1)
      ((slitMap.right_inv hms).symm.trans ((congrArg slitMap hu).trans (slitMap.right_inv hmt)))
    have hm1 : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm1)
    simpa using hm.symm

end Complex
