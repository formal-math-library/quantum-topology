/-
Discs with a round hole glued to a disc.
-/
import Canon.Models.FurtherNotions.CircleDisc
import Canon.Models.FurtherNotions.RoundHoles

/-!
# A disc glued to an annulus

If the outer circle of a disc with one round hole is filled with a disc, the result is a disc.

## Main results

* `FurtherNotions.OpenClosedModuli.RoundHoles.isComposite_disc`
-/

open Set Filter Topology TopologicalSpace Manifold Function StatementNotions.OpenModuli
open StatementNotions.OpenModuli.ThinAnnulus (fullAnnulus)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli.RoundHoles

open CircleDisc (disc)

variable (E : RoundHoles 1)

/-- The annulus as a part of the sphere without the hole, which is a disc. -/
def invert (w : ℂ) : ℂ := E.factor 0 / (w - E.point 0)

/-- The disc, where `v` is the position `1 / v`, as a part of the sphere without the hole. -/
def fill (v : ℂ) : ℂ := E.factor 0 * v / (1 - E.point 0 * v)

theorem norm_point_lt : ‖E.point 0‖ < 1 := by
  linarith [E.norm_add_norm_le 0, E.norm_factor_pos 0]

theorem sub_ne_zero (x : E.region) : centred x.1 - E.point 0 ≠ 0 :=
  norm_pos_iff.1 ((E.norm_factor_pos 0).trans ((E.mem_region.1 x.2).2 0))

theorem norm_invert_lt (x : E.region) : ‖E.invert (centred x.1)‖ < 1 := by
  rw [invert, norm_div, div_lt_one (norm_pos_iff.2 (E.sub_ne_zero x))]
  exact (E.mem_region.1 x.2).2 0

section Fill

variable {v : ℂ} (hv : ‖v‖ < 1)

include hv

theorem norm_mul_lt : ‖E.factor 0 * v‖ < ‖1 - E.point 0 * v‖ := by
  have h1 := norm_sub_norm_le 1 (E.point 0 * v)
  have h2 := mul_le_mul_of_nonneg_right (E.norm_add_norm_le 0) (norm_nonneg v)
  rw [norm_one, norm_mul] at h1
  rw [norm_mul]
  linarith

theorem one_sub_ne_zero : 1 - E.point 0 * v ≠ 0 :=
  norm_pos_iff.1 ((norm_nonneg _).trans_lt (E.norm_mul_lt hv))

theorem norm_fill_lt : ‖E.fill v‖ < 1 := by
  rw [fill, norm_div, div_lt_one (norm_pos_iff.2 (E.one_sub_ne_zero hv))]
  exact E.norm_mul_lt hv

theorem analyticAt_fill : AnalyticAt ℂ E.fill v :=
  (analyticAt_const.mul analyticAt_id).div (analyticAt_const.sub (analyticAt_const.mul
    analyticAt_id)) (E.one_sub_ne_zero hv)

theorem deriv_fill : deriv E.fill v ≠ 0 := by
  have h : HasDerivAt E.fill ((E.factor 0 * 1 * (1 - E.point 0 * v) -
      E.factor 0 * v * -(E.point 0 * 1)) / (1 - E.point 0 * v) ^ 2) v :=
    ((hasDerivAt_id v).const_mul (E.factor 0)).fun_div
      (((hasDerivAt_id v).const_mul (E.point 0)).const_sub 1) (E.one_sub_ne_zero hv)
  rw [h.deriv]
  refine div_ne_zero ?_ (pow_ne_zero 2 (E.one_sub_ne_zero hv))
  convert E.factor_ne_zero 0 using 1
  ring

end Fill

/-- The annulus as a part of the disc. -/
def outside (x : E.region) : disc := CircleDisc.point (E.invert (centred x.1)) (E.norm_invert_lt x)

/-- The disc that fills the outer circle as a part of the disc. -/
def inside (x : disc) : disc :=
  CircleDisc.point (E.fill (centred x.1)) (E.norm_fill_lt (CircleDisc.norm_centred_lt_one x))

theorem centred_outside (x : E.region) : centred (E.outside x).1 = E.invert (centred x.1) :=
  CircleDisc.centred_point _

theorem centred_inside (x : disc) : centred (E.inside x).1 = E.fill (centred x.1) :=
  CircleDisc.centred_point _

theorem analyticAt_invert (x : E.region) : AnalyticAt ℂ E.invert (centred x.1) :=
  analyticAt_const.div (analyticAt_id.sub analyticAt_const) (E.sub_ne_zero x)

theorem deriv_invert (x : E.region) : deriv E.invert (centred x.1) ≠ 0 := by
  have h : HasDerivAt E.invert ((0 * (centred x.1 - E.point 0) - E.factor 0 * 1) /
      (centred x.1 - E.point 0) ^ 2) (centred x.1) :=
    (hasDerivAt_const _ (E.factor 0)).fun_div ((hasDerivAt_id _).sub_const (E.point 0))
      (E.sub_ne_zero x)
  rw [h.deriv, zero_mul, zero_sub, mul_one]
  exact div_ne_zero (neg_ne_zero.2 (E.factor_ne_zero 0)) (pow_ne_zero 2 (E.sub_ne_zero x))

theorem outside_injective : Injective E.outside := fun x y h => by
  have h1 := (E.centred_outside x).symm.trans ((congrArg (fun x : disc => centred x.1) h).trans
    (E.centred_outside y))
  rw [invert, invert, div_eq_div_iff (E.sub_ne_zero x) (E.sub_ne_zero y)] at h1
  exact Subtype.ext (centred_injective (mul_left_cancel₀ (E.factor_ne_zero 0)
    (by linear_combination -h1)))

theorem inside_injective : Injective E.inside := fun x y h => by
  have h1 := (E.centred_inside x).symm.trans ((congrArg (fun x : disc => centred x.1) h).trans
    (E.centred_inside y))
  rw [fill, fill, div_eq_div_iff (E.one_sub_ne_zero (CircleDisc.norm_centred_lt_one x))
    (E.one_sub_ne_zero (CircleDisc.norm_centred_lt_one y))] at h1
  exact Subtype.ext (centred_injective (mul_left_cancel₀ (E.factor_ne_zero 0)
    (by linear_combination h1)))

theorem outside_outgoing (z : fullAnnulus) :
    E.outside (E.outgoing z) = E.inside (CircleDisc.incoming z) := by
  have h' := CircleDisc.centred_ne_zero z
  refine Subtype.ext (centred_injective ?_)
  rw [centred_outside, centred_inside, CircleDisc.centred_incoming, invert, fill,
    ← div_eq_mul_inv, ← div_eq_mul_inv, one_sub_div h', div_div_div_cancel_right₀ h']
  rfl

theorem outside_incoming (z : fullAnnulus) :
    E.outside (E.incoming 0 z) = CircleDisc.incoming z := by
  refine Subtype.ext (centred_injective ?_)
  rw [centred_outside, centred_incoming, CircleDisc.centred_incoming, invert, place,
    add_sub_cancel_left, div_mul_cancel_left₀ (E.factor_ne_zero 0)]

/-- The outer circle of a disc with one hole is filled with a disc. -/
theorem isComposite_disc (L : Type u) (n : ℕ) : (E.family L n).IsComposite
    (CircleDisc.family L n) (CircleDisc.family L n) (fun _ => E.outside) fun _ => E.inside where
  left := by
    have h := isEmbeddingFamily_of_analyticAt E.isEmpty_boundary E.centred_outside
      E.analyticAt_invert E.deriv_invert E.outside_injective n
    exact isEmbedding_of_isEmpty h.1 E.isEmpty_boundary fun _ => h.2
  right := by
    have h := isEmbeddingFamily_of_analyticAt CircleDisc.isEmpty_boundary_disc E.centred_inside
      (fun x => E.analyticAt_fill (CircleDisc.norm_centred_lt_one x))
      (fun x => E.deriv_fill (CircleDisc.norm_centred_lt_one x)) E.inside_injective n
    exact isEmbedding_of_isEmpty h.1 CircleDisc.isEmpty_boundary_disc fun _ => h.2
  mem_range _ z := by
    obtain h0 | h0 := eq_or_ne (centred z.1) 0
    · refine .inr ⟨CircleDisc.point 0 (by simp), Subtype.ext (centred_injective ?_)⟩
      rw [centred_inside, CircleDisc.centred_point, h0, fill, mul_zero, zero_div]
    let x : ℂ := E.point 0 + E.factor 0 / centred z.1
    have hx : x - E.point 0 = E.factor 0 / centred z.1 := add_sub_cancel_left _ _
    by_cases h : ‖x‖ < 8
    · have hc : centred (ofCentred x) = x := centred_ofCentred (h.le.trans (by norm_num))
      refine .inl ⟨⟨ofCentred x, E.mem_region.2 ?_⟩, Subtype.ext (centred_injective ?_)⟩
      · rw [hc]
        refine ⟨h, fun i => ?_⟩
        rw [Subsingleton.elim i 0, hx, norm_div]
        exact (lt_div_iff₀ (norm_pos_iff.2 h0)).2 (mul_lt_of_lt_one_right (E.norm_factor_pos 0)
          (CircleDisc.norm_centred_lt_one z))
      · rw [centred_outside, hc, invert, hx, div_div_cancel₀ (E.factor_ne_zero 0)]
    · have h8 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) (not_lt.1 h)
      have hv : ‖x⁻¹‖ < 1 := (norm_inv x).trans_lt (inv_lt_one_of_one_lt₀
        (lt_of_lt_of_le (by norm_num) (not_lt.1 h)))
      refine .inr ⟨CircleDisc.point x⁻¹ hv, Subtype.ext (centred_injective ?_)⟩
      have hx0 : x ≠ 0 := norm_pos_iff.1 h8
      have hu : centred z.1 * (x - E.point 0) = E.factor 0 := by rw [hx, mul_div_cancel₀ _ h0]
      rw [centred_inside, CircleDisc.centred_point, fill, div_eq_iff (E.one_sub_ne_zero hv), ← hu,
        mul_assoc, sub_mul, mul_inv_cancel₀ hx0]
  eq_iff _ x y := by
    refine ⟨fun h => ?_, ?_⟩
    · have h1 := (E.centred_outside x).symm.trans ((congrArg (fun x : disc => centred x.1) h).trans
        (E.centred_inside y))
      rw [invert, fill, div_eq_div_iff (E.sub_ne_zero x)
        (E.one_sub_ne_zero (CircleDisc.norm_centred_lt_one y))] at h1
      have h2 : centred x.1 * centred y.1 = 1 :=
        mul_left_cancel₀ (E.factor_ne_zero 0) (by linear_combination -h1)
      have h3 : 1 < ‖centred x.1‖ := by
        by_contra! h
        have h3 := mul_le_of_le_one_left (norm_nonneg (centred y.1)) h
        rw [← norm_mul, h2, norm_one] at h3
        exact h3.not_gt (CircleDisc.norm_centred_lt_one y)
      have h8 := (E.mem_region.1 x.2).1
      rw [norm_centred] at h3 h8
      exact ⟨.inl (0 : Fin 1), ⟨x.1, h3, h8⟩, rfl, Subtype.ext (centred_injective
        ((CircleDisc.centred_incoming _).trans (inv_eq_of_mul_eq_one_right h2)))⟩
    · rintro ⟨k | k, z, rfl, rfl⟩
      · exact E.outside_outgoing z
      · exact k.elim0
  incoming k _ z := by
    obtain k | k := k
    · obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (E.outside_incoming z).symm
    · exact k.elim0
  outgoing k _ z := by
    obtain k | k := k <;> exact k.elim0

end FurtherNotions.OpenClosedModuli.RoundHoles

end
