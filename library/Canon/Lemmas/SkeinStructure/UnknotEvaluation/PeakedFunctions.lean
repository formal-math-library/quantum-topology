/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.Spanning.WindingHeight
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Order.Compact

/-!
# Functions which separate the parameters of one winding height

Of two parameters with one winding height, one is near an integer and the other is on the same
side of it and further away.  So a periodic function with a strict nondegenerate maximum on the
integers separates them, and so does every convex combination of two such functions.

## Main definitions and results

* `SkeinStructure.UnknotEvaluation.IsPeaked`: the functions separating them.
* `SkeinStructure.UnknotEvaluation.exists_isPeaked`: a strict nondegenerate maximum is peaked.
* `SkeinStructure.UnknotEvaluation.IsPeaked.exists_int_of_eq`: the separation.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace SkeinStructure.UnknotEvaluation

open Spanning (windingHeight windingHeight_periodic windingHeight_den_pos abs_cos_two_pi_mul_lt_one
  deriv_windingHeight_eq_zero windingHeight_eq_windingHeight)

/-- The function `X` is larger at a parameter within `η` of `0` than at every parameter of
`[-1/2, 1/2]` on the same side further away, and moves towards its value at `0` there. -/
structure IsPeaked (η : ℝ) (X : ℝ → ℝ) : Prop where
  /-- Parameters further away have smaller values. -/
  lt : ∀ a b, 0 ≤ a * b → |a| ≤ η → |a| < |b| → |b| ≤ 1 / 2 → X b < X a
  /-- Near `0` the function is strictly monotone to either side. -/
  mul_deriv_neg : ∀ a, a ≠ 0 → |a| ≤ η → a * deriv X a < 0

/-- A convex combination of peaked functions is peaked. -/
theorem IsPeaked.convexCombination {η : ℝ} {X Y : ℝ → ℝ} (hX : IsPeaked η X) (hY : IsPeaked η Y)
    (hdX : Differentiable ℝ X) (hdY : Differentiable ℝ Y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsPeaked η fun s => (1 - u) * X s + u * Y s := by
  have h1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have key : ∀ {x y x' y' : ℝ}, x < x' → y < y' →
      (1 - u) * x + u * y < (1 - u) * x' + u * y' := fun {x y x' y'} hx hy => by
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using hx
    · nlinarith [mul_le_mul_of_nonneg_left hx.le h1, mul_lt_mul_of_pos_left hy h0]
  refine ⟨fun a b hs ha hab hb => key (hX.lt a b hs ha hab hb) (hY.lt a b hs ha hab hb),
    fun a ha0 ha => ?_⟩
  have hd : HasDerivAt (fun s => (1 - u) * X s + u * Y s)
      ((1 - u) * deriv X a + u * deriv Y a) a :=
    ((hdX a).hasDerivAt.const_mul _).add ((hdY a).hasDerivAt.const_mul _)
  rw [hd.deriv]
  have := key (hX.mul_deriv_neg a ha0 ha) (hY.mul_deriv_neg a ha0 ha)
  linarith [show a * ((1 - u) * deriv X a + u * deriv Y a) =
    (1 - u) * (a * deriv X a) + u * (a * deriv Y a) by ring]

/-- The horizontal coordinate of a circle is peaked. -/
theorem isPeaked_cos {η : ℝ} (hη : η < 1 / 2) {c : ℝ} (hc : 0 < c) :
    IsPeaked η fun s => c * cos (2 * π * s) := by
  refine ⟨fun a b _ _ hab hb => mul_lt_mul_of_pos_left ?_ hc, fun a ha0 ha => ?_⟩
  · rw [← cos_abs (2 * π * a), ← cos_abs (2 * π * b)]
    simp only [abs_mul, abs_two, abs_of_pos pi_pos]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      (mul_lt_mul_of_pos_left hab (by positivity))
  · have hd : HasDerivAt (fun s => c * cos (2 * π * s)) (c * (-sin (2 * π * a) * (2 * π))) a := by
      simpa using (((hasDerivAt_id a).const_mul (2 * π)).cos).const_mul c
    rw [hd.deriv]
    have hlt := abs_lt.1 (ha.trans_lt hη)
    have hpos : 0 < a * sin (2 * π * a) := by
      rcases lt_or_gt_of_ne ha0 with h0 | h0
      · exact mul_pos_of_neg_of_neg h0
          (sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos]))
      · exact mul_pos h0
          (sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos]))
    nlinarith [mul_pos (mul_pos hc hpos) pi_pos]

/-- **A strict nondegenerate maximum is peaked.** -/
theorem exists_isPeaked {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hmax : ∀ s, |s| ≤ 1 / 2 → s ≠ 0 → X s < X 0) (h2 : deriv (deriv X) 0 < 0) :
    ∃ η, 0 < η ∧ η < 4⁻¹ ∧ IsPeaked η X := by
  have hX' : ContDiff ℝ ∞ (deriv X) := (contDiff_infty_iff_deriv.1 hX).2
  have hX'' : ContDiff ℝ ∞ (deriv (deriv X)) := (contDiff_infty_iff_deriv.1 hX').2
  obtain ⟨δ₀, hδ₀, hneg⟩ := Metric.eventually_nhds_iff.1
    ((hX''.continuous.tendsto 0).eventually (eventually_lt_nhds h2))
  set δ := min (δ₀ / 2) (1 / 8) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ4 : δ ≤ 1 / 8 := min_le_right _ _
  have hneg' : ∀ x ∈ Icc (-δ) δ, deriv (deriv X) x < 0 := fun x hx => hneg <| by
    rw [Real.dist_eq, sub_zero]
    have : δ ≤ δ₀ / 2 := min_le_left _ _
    have := abs_le.2 hx
    linarith
  have hanti : StrictAntiOn (deriv X) (Icc (-δ) δ) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hX'.continuous.continuousOn
      fun x hx => hneg' x (interior_subset hx)
  have h0 : deriv X 0 = 0 := by
    refine IsLocalMax.deriv_eq_zero ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact le_rfl
    · exact (hmax x (by simpa using (mem_ball_zero_iff.1 hx).le) hx0).le
  have hpos : ∀ x ∈ Ico (-δ) 0, 0 < deriv X x := fun x hx => by
    have := hanti ⟨hx.1, by linarith [hx.2]⟩ ⟨by linarith, hδ.le⟩ hx.2
    linarith
  have hneg1 : ∀ x ∈ Ioc 0 δ, deriv X x < 0 := fun x hx => by
    have := hanti ⟨by linarith, hδ.le⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1
    linarith
  have hup : StrictMonoOn X (Icc (-δ) 0) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hX.continuous.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      exact hpos x ⟨hx.1.le, hx.2⟩
  have hdown : StrictAntiOn X (Icc 0 δ) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hX.continuous.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      exact hneg1 x ⟨hx.1, hx.2.le⟩
  set K : Set ℝ := Icc (-(1 / 2)) (-δ) ∪ Icc δ (1 / 2) with hK
  obtain ⟨m, hmK, hm⟩ := (isCompact_Icc.union isCompact_Icc).exists_isMaxOn
    (show K.Nonempty from ⟨δ, Or.inr ⟨le_rfl, by linarith⟩⟩) hX.continuous.continuousOn
  have hmlt : X m < X 0 := by
    rcases hmK with hm1 | hm1 <;> refine hmax m (abs_le.2 ⟨?_, ?_⟩) ?_
    all_goals linarith [hm1.1, hm1.2]
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.1
    ((hX.continuous.tendsto 0).eventually (eventually_gt_nhds hmlt))
  refine ⟨min (ε / 2) δ, lt_min (by positivity) hδ, (min_le_right _ _).trans_lt (by linarith),
    fun a b hs ha hab hb => ?_, fun a ha0 ha => ?_⟩
  · have haδ := abs_le.1 (ha.trans (min_le_right _ _))
    rcases le_or_gt |b| δ with hbδ | hbδ
    · have hbδ' := abs_le.1 hbδ
      rcases lt_or_gt_of_ne (abs_pos.1 ((abs_nonneg a).trans_lt hab)) with hb0 | hb0
      · have ha0 : a ≤ 0 := nonpos_of_mul_nonneg_left hs hb0
        rw [abs_of_nonpos ha0, abs_of_neg hb0] at hab
        exact hup ⟨hbδ'.1, hb0.le⟩ ⟨haδ.1, ha0⟩ (by linarith)
      · have ha0 : 0 ≤ a := nonneg_of_mul_nonneg_left hs hb0
        rw [abs_of_nonneg ha0, abs_of_pos hb0] at hab
        exact hdown ⟨ha0, haδ.2⟩ ⟨hb0.le, hbδ'.2⟩ hab
    · have hbK : b ∈ K := by
        rcases lt_abs.1 hbδ with h | h
        · exact Or.inr ⟨h.le, (abs_le.1 hb).2⟩
        · exact Or.inl ⟨(abs_le.1 hb).1, by linarith⟩
      refine (hm hbK).trans_lt (hnear ?_)
      rw [Real.dist_eq, sub_zero]
      linarith [ha.trans (min_le_left _ _)]
  · have haδ := abs_le.1 (ha.trans (min_le_right _ _))
    rcases lt_or_gt_of_ne ha0 with h | h
    · exact mul_neg_of_neg_of_pos h (hpos a ⟨haδ.1, h⟩)
    · exact mul_neg_of_pos_of_neg h (hneg1 a ⟨h, haδ.2⟩)

/-- A peaked function of period one separates two parameters of one winding height: they differ
by an integer. -/
theorem IsPeaked.exists_int_of_eq {η : ℝ} {X : ℝ → ℝ} (hX : IsPeaked η X) (hη : 0 < η)
    (hη' : η < 4⁻¹) (hper : Function.Periodic X 1) {p q : ℝ}
    (hh : windingHeight (cos (2 * π * η)) p = windingHeight (cos (2 * π * η)) q) (he : X p = X q) :
    ∃ k : ℤ, q = p + k := by
  have hr := abs_cos_two_pi_mul_lt_one hη hη'
  set r := cos (2 * π * η)
  have key : ∀ p q a b : ℝ, windingHeight r p = windingHeight r q → X p = X q → a ∈ Icc (-η) η →
      b ∈ Icc η (1 - η) → (∃ m : ℤ, a = p + m) → (∃ m : ℤ, b = q + m) → ∃ k : ℤ, q = p + k := by
    rintro p q a b hh he ha hb ⟨m, hm⟩ ⟨m', hm'⟩
    -- bring the second parameter to `[-1/2, 1/2]`
    obtain ⟨j, hj, hj'⟩ : ∃ j : ℤ, |b - j| ≤ 1 / 2 ∧ η ≤ |b - j| := by
      rcases le_or_gt b (1 / 2) with h | h
      · refine ⟨0, ?_, ?_⟩ <;> rw [Int.cast_zero, sub_zero, abs_of_pos (hη.trans_le hb.1)]
        exacts [h, hb.1]
      · refine ⟨1, ?_, ?_⟩ <;> rw [Int.cast_one, abs_of_neg (by linarith [hb.2])] <;>
          linarith [hb.2]
    set c := b - j with hc
    have red : ∀ {f : ℝ → ℝ}, Function.Periodic f 1 → f a = f p ∧ f c = f q := fun {f} hf => by
      refine ⟨by rw [hm]; simpa using hf.int_mul m p, ?_⟩
      rw [hc, hm', add_sub_assoc, ← Int.cast_sub]
      simpa using hf.int_mul (m' - j) q
    have hw : windingHeight r a = windingHeight r c := by
      rw [(red (windingHeight_periodic r)).1, (red (windingHeight_periodic r)).2, hh]
    have hXe : X a = X c := by rw [(red hper).1, (red hper).2, he]
    suffices a = c from ⟨m - m' + j, by push_cast; linarith⟩
    have hA := abs_le.2 ha
    have hside : 0 ≤ a * c := by
      by_contra hneg
      rw [not_le, mul_neg_iff] at hneg
      rw [windingHeight, windingHeight,
        div_eq_div_iff (windingHeight_den_pos hr a).ne' (windingHeight_den_pos hr c).ne'] at hw
      have hD := windingHeight_den_pos hr a
      have hD' := windingHeight_den_pos hr c
      have hA' := abs_le.1 hA
      have hC := abs_le.1 hj
      rcases hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have s1 : 0 < sin (2 * π * a) :=
          sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
        have s2 : sin (2 * π * c) ≤ 0 :=
          sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
        nlinarith [mul_pos s1 hD', mul_nonpos_of_nonpos_of_nonneg s2 hD.le]
      · have s1 : sin (2 * π * a) < 0 :=
          sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
        have s2 : 0 ≤ sin (2 * π * c) :=
          sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
        nlinarith [mul_neg_of_neg_of_pos s1 hD', mul_nonneg s2 hD.le]
    rcases (hA.trans hj').eq_or_lt with h | h
    · rcases abs_eq_abs.1 h with h' | h'
      · exact h'
      · have : c = 0 := by nlinarith [sq_nonneg c]
        rw [h', this, neg_zero]
    · exact absurd hXe.symm (hX.lt a c hside hA h hj).ne
  rcases windingHeight_eq_windingHeight hη hη' hh with h | ⟨a, b, ha, hb, hab⟩
  · exact h
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key p q a b hh he ha hb h1 h2
  · obtain ⟨k, hk⟩ := key q p a b hh.symm he.symm ha hb h1 h2
    exact ⟨-k, by push_cast; linarith⟩

/-- At a stationary winding height a peaked function of period one is not stationary. -/
theorem IsPeaked.deriv_ne_zero {η : ℝ} {X : ℝ → ℝ} (hX : IsPeaked η X) (hη : 0 < η)
    (hη' : η < 4⁻¹) (hper : Function.Periodic X 1) {t : ℝ}
    (hh : deriv (windingHeight (cos (2 * π * η))) t = 0) : deriv X t ≠ 0 := by
  have hc := (deriv_windingHeight_eq_zero (abs_cos_two_pi_mul_lt_one hη hη')).1 hh
  obtain ⟨a, ha, m, rfl⟩ : ∃ a : ℝ, |a| = η ∧ ∃ m : ℤ, t = a + m := by
    obtain ⟨k, hk | hk⟩ := cos_eq_cos_iff.1 hc
    · exact ⟨η, abs_of_pos hη, -k, mul_left_cancel₀ two_pi_pos.ne' (by push_cast; linarith)⟩
    · exact ⟨-η, by rw [abs_neg, abs_of_pos hη], k,
        mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩
  rw [← deriv_comp_add_const, show (fun x => X (x + (m : ℝ))) = X from
    funext fun x => by simpa using hper.int_mul m x]
  exact fun h0 => (hX.mul_deriv_neg a (fun h => hη.ne' (by rw [← ha, h, abs_zero])) ha.le).ne
    (by rw [h0, mul_zero])

end SkeinStructure.UnknotEvaluation
