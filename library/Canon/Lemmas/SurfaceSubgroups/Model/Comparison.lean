import Canon.Lemmas.SurfaceSubgroups.Model.Group

/-!
# Single steps of the model compared with glued pants

A step of the model seen from the positions where a segment crosses the two lines is, up to sign,
a conjugated seam followed by a short translation; the same holds for the frames of good glued
pants, and the two differ by little.

## Main results

* `SurfaceSubgroups.GluedPants.toPSL_wordComplex`: the frame changes of a word as matrices.
* `SurfaceSubgroups.GluedPants.norm_step_sub_le`: the difference at one step.
-/

open scoped MatrixGroups Matrix.Norms.Frobenius
open Matrix Hyperbolic.GoodPants

noncomputable section

namespace SurfaceSubgroups

open NearlyFuchsian (complexify realTranslation size)

/-- Complexified translations along the normal. -/
theorem complexify_normalMove (t : ℝ) : complexify (normalMove t) = seamShift t := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [NearlyFuchsian.complexify_apply]
  fin_cases i <;> fin_cases j <;> simp [coe_seamShift]

/-- The complexified half turn. -/
theorem complexify_turn : complexify turn = Hyperbolic.GoodPants.flip := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [NearlyFuchsian.complexify_apply]
  fin_cases i <;> fin_cases j <;> simp [coe_flip]

/-- The norm is at most the sum over the entries. -/
theorem norm_le_sum_entries (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖M‖ ≤ ‖M 0 0‖ + ‖M 0 1‖ + ‖M 1 0‖ + ‖M 1 1‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [NearlyFuchsian.norm_sq_eq]
  nlinarith [mul_nonneg (norm_nonneg (M 0 0)) (norm_nonneg (M 0 1)),
    mul_nonneg (norm_nonneg (M 0 0)) (norm_nonneg (M 1 0)),
    mul_nonneg (norm_nonneg (M 0 0)) (norm_nonneg (M 1 1)),
    mul_nonneg (norm_nonneg (M 0 1)) (norm_nonneg (M 1 0)),
    mul_nonneg (norm_nonneg (M 0 1)) (norm_nonneg (M 1 1)),
    mul_nonneg (norm_nonneg (M 1 0)) (norm_nonneg (M 1 1))]

/-- Nearby lengths give nearby translations. -/
theorem norm_axisShift_sub_le {z w : ℂ} (h : ‖z - w‖ ≤ 1) :
    ‖(axisShift z : Matrix (Fin 2) (Fin 2) ℂ) - axisShift w‖ ≤
      2 * Real.exp |w.re| * ‖z - w‖ := by
  have h1 : ∀ a b : ℂ, ‖a - b‖ ≤ 1 → |b.re| ≤ |w.re| →
      ‖Complex.exp (a / 2) - Complex.exp (b / 2)‖ ≤ Real.exp |w.re| * ‖a - b‖ := fun a b hab hb => by
    have e : Complex.exp (a / 2) - Complex.exp (b / 2) =
        Complex.exp (b / 2) * (Complex.exp ((a - b) / 2) - 1) := by
      rw [mul_sub, ← Complex.exp_add]; ring_nf
    rw [e, norm_mul]
    have h2 : ‖(a - b) / 2‖ = ‖a - b‖ / 2 := by simp
    refine mul_le_mul ?_ ((Complex.norm_exp_sub_one_le (by rw [h2]; linarith)).trans ?_)
      (norm_nonneg _) (Real.exp_pos _).le
    · rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 (le_trans ?_ hb)
      simp only [Complex.div_ofNat_re]
      linarith [le_abs_self b.re, neg_abs_le b.re]
    · rw [h2]; linarith
  refine (norm_le_sum_entries _).trans ?_
  have e1 := h1 z w h le_rfl
  have e2 := h1 (-z) (-w) (by rwa [neg_sub_neg, norm_sub_rev]) (by simp)
  rw [neg_sub_neg, norm_sub_rev w z, neg_div, neg_div] at e2
  simp [coe_axisShift]
  linarith

/-- A conjugated seam as a matrix. -/
theorem coe_conj_seamShift (u w : ℂ) :
    ((axisShift (-u) * seamShift w * axisShift u : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.cosh (w / 2), Complex.exp (-u) * Complex.sinh (w / 2);
        Complex.exp u * Complex.sinh (w / 2), Complex.cosh (w / 2)] := by
  have e1 : Complex.exp (u / 2) * Complex.exp (u / 2) = Complex.exp u := by
    rw [← Complex.exp_add]; ring_nf
  have e2 : Complex.exp (-(u / 2)) * Complex.exp (-(u / 2)) = Complex.exp (-u) := by
    rw [← Complex.exp_add]; ring_nf
  have e3 : Complex.exp (u / 2) * Complex.exp (-(u / 2)) = 1 := by rw [← Complex.exp_add]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_axisShift, coe_seamShift, neg_div] <;>
    grobner

/-- Conjugated seams of nearby lengths are nearby. -/
theorem norm_conj_seamShift_sub_le (u : ℝ) {w w' : ℂ} {b : ℝ}
    (hc : ‖Complex.cosh (w / 2) - Complex.cosh (w' / 2)‖ ≤ b)
    (hs : ‖Complex.sinh (w / 2) - Complex.sinh (w' / 2)‖ ≤ b) :
    ‖((axisShift (-u) * seamShift w * axisShift u : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) -
      (axisShift (-u) * seamShift w' * axisShift u : SL(2, ℂ))‖ ≤ 4 * Real.cosh u * b := by
  refine (norm_le_sum_entries _).trans ?_
  rw [coe_conj_seamShift, coe_conj_seamShift]
  simp only [Matrix.sub_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
    ← mul_sub, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  have hb : 0 ≤ b := (norm_nonneg _).trans hc
  have := mul_le_mul_of_nonneg_left hs (Real.exp_pos u).le
  have := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-u)).le
  have := mul_le_mul_of_nonneg_right (Real.one_le_cosh u) hb
  have hch : Real.cosh u * b = (Real.exp u * b + Real.exp (-u) * b) / 2 := by
    rw [Real.cosh_eq]; ring
  linarith

namespace GluedPants

variable {Γ : Subgroup SL(2, ℂ)} (S : GluedPants Γ) (R : ℝ)

/-- The frame change of a side. -/
def sideChange (x : S.Foot) : Bool → SL(2, ℂ)
  | true => S.pairChange x
  | false => 1

/-- The frame change of a step. -/
def stepChange (x : S.Foot) (p : ℤ × Bool) : SL(2, ℂ) :=
  S.seamChange x * (axisShift (p.1 * S.halfLength (S.seamPerm x).1) *
    S.sideChange (S.seamPerm x) p.2)

/-- The element of a step. -/
def stepElement (p : ℤ × Bool) : Moves S.Foot :=
  S.across R * (S.half R ^ p.1 * S.sidePart p.2)

/-- The frame change of a word. -/
def wordComplex : S.Foot → List (ℤ × Bool) → SL(2, ℂ)
  | _, [] => 1
  | x, p :: l => S.stepChange x p * wordComplex ((S.stepElement R p).next x) l

/-- Powers of the half cuff stay on the cuff and translate along it. -/
theorem half_zpow (n : ℤ) : ∀ x : S.Foot, ((S.half R ^ n).next x).1 = x.1 ∧
    (S.half R ^ n).change x = toPSL (axisShift (n * S.halfLength x.1)) := by
  induction n with
  | zero => intro x; simp [axisShift_zero]
  | succ i ih =>
    intro x
    rw [zpow_add_one, Moves.next_mul, Moves.change_mul, half_next, half_change, (ih x).1,
      (ih x).2, ← QuotientGroup.mk_mul, ← axisShift_add]
    exact ⟨rfl, by push_cast; ring_nf⟩
  | pred i ih =>
    intro x
    set y := (S.half R ^ (-(i : ℤ) - 1)).next x with hy
    have h1 : S.half R ^ (-(i : ℤ) - 1) * S.half R = S.half R ^ (-(i : ℤ)) := by
      rw [← zpow_add_one]; ring_nf
    obtain ⟨hn, hc⟩ := ih x
    rw [← h1, Moves.next_mul, half_next] at hn
    simp only at hn
    refine ⟨hn, ?_⟩
    rw [← h1, Moves.change_mul, half_change, hn, ← eq_mul_inv_iff_mul_eq] at hc
    rw [hc, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      show (axisShift (S.halfLength x.1))⁻¹ = axisShift (-S.halfLength x.1) from
        (eq_inv_of_mul_eq_one_left
          (by rw [← axisShift_add, neg_add_cancel, axisShift_zero])).symm,
      ← axisShift_add]
    push_cast; ring_nf

/-- The side changes frames by its matrix. -/
theorem sidePart_change (a : Bool) (x : S.Foot) :
    (S.sidePart a).change x = toPSL (S.sideChange x a) := by
  cases a <;> rfl

/-- The side changes depend only on the slot. -/
theorem sideChange_congr {x y : S.Foot} (h : x.1 = y.1) (a : Bool) :
    S.sideChange x a = S.sideChange y a := by
  cases a <;> simp [sideChange, pairChange, h]

/-- The frame change of a step. -/
theorem toPSL_stepChange (p : ℤ × Bool) (x : S.Foot) :
    (S.stepElement R p).change x = toPSL (S.stepChange x p) := by
  obtain ⟨hn, hc⟩ := S.half_zpow R p.1 (S.seamPerm x)
  rw [stepElement, Moves.change_mul, Moves.change_mul, sidePart_change, across_change]
  rw [show (S.across R).next x = S.seamPerm x from rfl, hc, sideChange_congr S hn]
  rfl

/-- The frame changes of a word. -/
theorem toPSL_wordComplex : ∀ (l : List (ℤ × Bool)) (x : S.Foot),
    (S.wordElement R l).change x = toPSL (S.wordComplex R x l)
  | [], x => rfl
  | p :: l, x => by
    show (S.stepElement R p * S.wordElement R l).change x = _
    rw [Moves.change_mul, toPSL_stepChange, toPSL_wordComplex l]
    rfl

/-- Powers of the half cuff in the plane. -/
theorem half_zpow_fst (n : ℤ) : (S.half R ^ n).1 = toPSL (realTranslation (n * R)) := by
  induction n with
  | zero => simp [NearlyFuchsian.realTranslation_zero]
  | succ i ih =>
    rw [zpow_add_one, Prod.fst_mul, ih]
    show toPSL _ * toPSL _ = _
    rw [← QuotientGroup.mk_mul, ← NearlyFuchsian.realTranslation_add]
    push_cast; ring_nf
  | pred i ih =>
    rw [zpow_sub_one, Prod.fst_mul, Prod.fst_inv, ih]
    show toPSL _ * (toPSL _)⁻¹ = _
    rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← NearlyFuchsian.realTranslation_neg,
      ← NearlyFuchsian.realTranslation_add]
    push_cast; ring_nf

/-- The matrix of the plane of a word. -/
theorem wordElement_fst : ∀ l : List (ℤ × Bool),
    (S.wordElement R l).1 = toPSL (wordMove R l)
  | [] => rfl
  | (n, a) :: l => by
    show toPSL (seamMove R) * ((S.half R ^ n).1 * (S.sidePart a).1) * (S.wordElement R l).1 = _
    rw [half_zpow_fst, wordElement_fst l]
    cases a <;> rfl

/-- A step seen from two positions: a conjugated seam and a translation, and a flip if the step
stays on its side. -/
theorem conj_stepChange (x : S.Foot) (n : ℤ) (a : Bool) (u u' : ℂ) :
    axisShift (-u) * S.stepChange x (n, a) * axisShift u' =
      axisShift (-u) * seamShift (seam
          (S.halfLength (if x.2 then S.rot.symm x.1 else x.1))
          (S.halfLength (S.rot (if x.2 then S.rot.symm x.1 else x.1)))
          (S.halfLength (S.rot (S.rot (if x.2 then S.rot.symm x.1 else x.1))))) * axisShift u *
        axisShift (if a then u' - u - n * S.halfLength (S.seamPerm x).1 - S.shear (S.seamPerm x).1
          else -u - n * S.halfLength (S.seamPerm x).1 - u') *
        (if a then -1 else Hyperbolic.GoodPants.flip) := by
  set D := seamShift (seam
    (S.halfLength (if x.2 then S.rot.symm x.1 else x.1))
    (S.halfLength (S.rot (if x.2 then S.rot.symm x.1 else x.1)))
    (S.halfLength (S.rot (S.rot (if x.2 then S.rot.symm x.1 else x.1)))))
  set F := Hyperbolic.GoodPants.flip
  set z := (n : ℂ) * S.halfLength (S.seamPerm x).1
  have hF : ∀ w, F * axisShift w = axisShift (-w) * F := flip_mul_axisShift
  have hFF : F * F = -1 := flip_mul_flip
  cases a with
  | true =>
    simp only [stepChange, sideChange, pairChange, if_true]
    show axisShift (-u) * (D * F * (axisShift z * (axisShift (S.shear _) * F))) * axisShift u' = _
    rw [show axisShift (u' - u - z - S.shear (S.seamPerm x).1) =
      axisShift (-u) * (axisShift (-(z + S.shear (S.seamPerm x).1)) * axisShift u') by
        rw [← axisShift_add, ← axisShift_add]; congr 1; ring]
    rw [show axisShift (-u) * D * axisShift u * (axisShift (-u) *
        (axisShift (-(z + S.shear (S.seamPerm x).1)) * axisShift u')) =
      axisShift (-u) * D * (axisShift u * axisShift (-u)) *
        (axisShift (-(z + S.shear (S.seamPerm x).1)) * axisShift u') by group,
      ← axisShift_add u, add_neg_cancel, axisShift_zero, mul_one,
      ← mul_assoc (axisShift z), ← axisShift_add,
      mul_assoc D F, ← mul_assoc F, hF, mul_assoc (axisShift _) F F, hFF]
    simp only [mul_neg, neg_mul, mul_one, mul_assoc]
  | false =>
    simp only [stepChange, sideChange, Bool.false_eq_true, if_false]
    show axisShift (-u) * (D * F * (axisShift z * 1)) * axisShift u' = _
    rw [mul_one, show axisShift (-u) * (D * F * axisShift z) * axisShift u' =
      axisShift (-u) * D * (F * (axisShift z * axisShift u')) by group, ← axisShift_add, hF,
      show axisShift (-u - z - u') = axisShift (-u) * axisShift (-(z + u')) by
        rw [← axisShift_add]; congr 1; ring,
      show axisShift (-u) * D * axisShift u * (axisShift (-u) * axisShift (-(z + u'))) * F =
        axisShift (-u) * D * (axisShift u * axisShift (-u)) * (axisShift (-(z + u')) * F) by group,
      ← axisShift_add u, add_neg_cancel, axisShift_zero, mul_one]

/-- The same for the model. -/
theorem conj_stepMove (n : ℤ) (a : Bool) (u u' : ℝ) :
    complexify (realTranslation (-u) * stepMove R (n, a) * realTranslation u') =
      axisShift (-u) * seamShift ((2 * halfSeam R : ℝ) : ℂ) * axisShift u *
        axisShift ((if a then u' - u - n * R - 1 else -u - n * R - u' : ℝ) : ℂ) *
        (if a then -1 else Hyperbolic.GoodPants.flip) := by
  set D := normalMove (2 * halfSeam R)
  have hc : ∀ t : ℝ, axisShift (t : ℂ) = complexify (realTranslation t) := fun t =>
    (NearlyFuchsian.complexify_realTranslation t).symm
  have hFF : turn * turn = -1 := turn_mul_turn
  rw [show -(u : ℂ) = ((-u : ℝ) : ℂ) by push_cast; rfl, hc, hc, ← complexify_normalMove,
    ← complexify_turn, hc]
  cases a with
  | true =>
    simp only [if_true]
    rw [show (-1 : SL(2, ℂ)) = complexify (-1) by
      rw [NearlyFuchsian.complexify_neg, map_one]]
    simp only [← map_mul]
    congr 1
    show realTranslation (-u) * (D * turn * (realTranslation (n * R) * gluingMove)) *
      realTranslation u' = _
    rw [gluingMove, show u' - u - n * R - 1 = -u + (-(n * R + 1) + u') by ring,
      NearlyFuchsian.realTranslation_add (-u), NearlyFuchsian.realTranslation_add (-(n * R + 1)),
      ← mul_assoc (realTranslation (n * R)), ← NearlyFuchsian.realTranslation_add,
      mul_assoc D turn, ← mul_assoc turn, turn_mul_realTranslation,
      mul_assoc (realTranslation _) turn turn, hFF,
      show realTranslation (-u) * D * realTranslation u * (realTranslation (-u) *
        (realTranslation (-(n * R + 1)) * realTranslation u')) =
        realTranslation (-u) * D * (realTranslation u * realTranslation (-u)) *
          (realTranslation (-(n * R + 1)) * realTranslation u') by group,
      ← NearlyFuchsian.realTranslation_add u, add_neg_cancel,
      NearlyFuchsian.realTranslation_zero, mul_one]
    simp only [mul_neg, neg_mul, mul_one, mul_assoc]
  | false =>
    simp only [Bool.false_eq_true, if_false, ← map_mul]
    congr 1
    show realTranslation (-u) * (D * turn * (realTranslation (n * R) * 1)) *
      realTranslation u' = _
    rw [mul_one, show realTranslation (-u) * (D * turn * realTranslation (n * R)) *
        realTranslation u' =
      realTranslation (-u) * D * (turn * (realTranslation (n * R) * realTranslation u')) by group,
      ← NearlyFuchsian.realTranslation_add, turn_mul_realTranslation,
      show -u - n * R - u' = -u + -(n * R + u') by ring, NearlyFuchsian.realTranslation_add (-u),
      show realTranslation (-u) * D * realTranslation u *
        (realTranslation (-u) * realTranslation (-(n * R + u'))) * turn =
        realTranslation (-u) * D * (realTranslation u * realTranslation (-u)) *
          (realTranslation (-(n * R + u')) * turn) by group,
      ← NearlyFuchsian.realTranslation_add u, add_neg_cancel,
      NearlyFuchsian.realTranslation_zero, mul_one]

/-- The seams are within `b` of the seam of the model. -/
def SeamsWithin (b : ℝ) : Prop :=
  ∀ s, ‖Complex.sinh (seam (S.halfLength s) (S.halfLength (S.rot s))
        (S.halfLength (S.rot (S.rot s))) / 2) - Real.sinh (halfSeam R)‖ ≤ b ∧
    ‖Complex.cosh (seam (S.halfLength s) (S.halfLength (S.rot s))
        (S.halfLength (S.rot (S.rot s))) / 2) - Real.cosh (halfSeam R)‖ ≤ b

/-- A conjugated model seam is near the identity where it looks short. -/
theorem norm_conj_seam_sub_one_le {R : ℝ} (hR : 2 ≤ R) (u : ℝ) :
    ‖((axisShift (-u) * seamShift ((2 * halfSeam R : ℝ) : ℂ) * axisShift u : SL(2, ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 4 * (Real.sinh (halfSeam R) * Real.cosh u) := by
  have h := norm_conj_seamShift_sub_le u (w := ((2 * halfSeam R : ℝ) : ℂ)) (w' := 0)
    (b := Real.sinh (halfSeam R)) ?_ ?_
  · have e : axisShift (-(u : ℂ)) * seamShift 0 * axisShift u = 1 := by
      rw [show seamShift 0 = 1 from Subtype.ext (by simp [coe_seamShift, one_fin_two]), mul_one,
        ← axisShift_add, neg_add_cancel, axisShift_zero]
    rw [e, SpecialLinearGroup.coe_one] at h
    linarith
  all_goals
    rw [show ((2 * halfSeam R : ℝ) : ℂ) / 2 = ((halfSeam R : ℝ) : ℂ) by push_cast; ring,
      zero_div]
    have hs := sinh_halfSeam_pos (by linarith : 0 < R)
    have hs2 := sinh_halfSeam_le hR
  · rw [Complex.cosh_zero, ← Complex.ofReal_cosh, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.one_le_cosh (halfSeam R)])]
    nlinarith [Real.cosh_sq_sub_sinh_sq (halfSeam R), Real.one_le_cosh (halfSeam R)]
  · rw [Complex.sinh_zero, sub_zero, ← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]

/-- The difference at one step, and the size of the step of the model. -/
theorem norm_step_sub_le {R ε C₀ L : ℝ} (hR : 2 ≤ R) (hε : 0 ≤ ε) (hC₀ : 0 ≤ C₀)
    (hgood : S.IsGood R ε) (hseam : S.SeamsWithin R (C₀ * ε * Real.sinh (halfSeam R)))
    (x : S.Foot) (n : ℤ) (a : Bool) {u u' : ℝ}
    (he : |if a then u' - u - n * R - 1 else -u - n * R - u'| ≤ L)
    (hu : Real.sinh (halfSeam R) * Real.cosh u ≤ L * Real.exp L)
    (hsmall : |(n : ℝ)| * ε + ε / R ≤ 1) :
    ‖((axisShift (-(u : ℂ)) * S.stepChange x (n, a) * axisShift u' : SL(2, ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) -
      complexify (realTranslation (-u) * stepMove R (n, a) * realTranslation u')‖ ≤
      32 * (1 + C₀) * (1 + L) * Real.exp L ^ 2 * ε *
        (Real.sinh (halfSeam R) * Real.cosh u + |(n : ℝ)| + 1 / R) := by
  rw [conj_stepChange, conj_stepMove]
  set t := if x.2 then S.rot.symm x.1 else x.1
  set P' : SL(2, ℂ) := axisShift (-(u : ℂ)) * seamShift (seam (S.halfLength t)
    (S.halfLength (S.rot t)) (S.halfLength (S.rot (S.rot t)))) * axisShift u with hP'
  set P : SL(2, ℂ) := axisShift (-(u : ℂ)) * seamShift ((2 * halfSeam R : ℝ) : ℂ) * axisShift u
  set e : ℝ := if a then u' - u - n * R - 1 else -u - n * R - u' with hedef
  set e' : ℂ := if a then (u' : ℂ) - u - n * S.halfLength (S.seamPerm x).1 -
    S.shear (S.seamPerm x).1 else -(u : ℂ) - n * S.halfLength (S.seamPerm x).1 - u'
  set W : SL(2, ℂ) := if a then -1 else Hyperbolic.GoodPants.flip
  have hW : ‖(W : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 := by
    show size W ≤ 2
    have h2 : size W ^ 2 = 2 := by
      simp only [W]
      cases a <;> simp [NearlyFuchsian.size_sq, coe_flip] <;> norm_num
    nlinarith [NearlyFuchsian.size_nonneg W]
  have hL : 0 ≤ L := (abs_nonneg _).trans he
  have hdiff : ‖e' - (e : ℂ)‖ ≤ |(n : ℝ)| * ε + ε / R := by
    have h1 := hgood.norm_halfLength_sub_le (S.seamPerm x).1
    have h2 := hgood.norm_shear_sub_one_le (S.seamPerm x).1
    have hn : ‖(n : ℂ) * ((R : ℂ) - S.halfLength (S.seamPerm x).1)‖ ≤ |(n : ℝ)| * ε := by
      rw [norm_mul, norm_sub_rev, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    simp only [e', e]
    cases a
    · simp only [Bool.false_eq_true, if_false]
      refine le_trans (le_of_eq ?_) (le_add_of_le_of_nonneg hn (by positivity))
      congr 1; push_cast; ring
    · simp only [if_true]
      refine le_trans (le_of_eq_of_le ?_ (norm_add_le _ _)) (add_le_add hn
        (le_of_eq_of_le (norm_sub_rev _ _) h2))
      congr 1; push_cast; ring
  have hA : ‖(axisShift e' : Matrix (Fin 2) (Fin 2) ℂ) - axisShift (e : ℂ)‖ ≤
      2 * Real.exp L * (|(n : ℝ)| * ε + ε / R) := by
    refine (norm_axisShift_sub_le (hdiff.trans hsmall)).trans ?_
    rw [Complex.ofReal_re]
    gcongr
  have hAn : ‖(axisShift (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 * Real.exp L := by
    refine (norm_le_sum_entries _).trans ?_
    simp only [coe_axisShift, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      norm_zero, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
    have h1 : Real.exp (e / 2) ≤ Real.exp L := Real.exp_le_exp.2 (by linarith [le_abs_self e])
    have h2 : Real.exp (-(e / 2)) ≤ Real.exp L := Real.exp_le_exp.2 (by linarith [neg_abs_le e])
    linarith
  have hPd : ‖(P' : Matrix (Fin 2) (Fin 2) ℂ) - P‖ ≤
      4 * Real.cosh u * (C₀ * ε * Real.sinh (halfSeam R)) := by
    refine norm_conj_seamShift_sub_le u ?_ ?_ <;>
      rw [show ((2 * halfSeam R : ℝ) : ℂ) / 2 = ((halfSeam R : ℝ) : ℂ) by push_cast; ring]
    · rw [← Complex.ofReal_cosh]; exact (hseam t).2
    · rw [← Complex.ofReal_sinh]; exact (hseam t).1
  set s := Real.sinh (halfSeam R) * Real.cosh u
  have hs0 : 0 ≤ s := mul_nonneg (sinh_halfSeam_pos (by linarith : 0 < R)).le (Real.cosh_pos u).le
  have hPn : ‖(P : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 + 4 * (L * Real.exp L) := by
    have h1 := norm_conj_seam_sub_one_le hR u
    have h2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 := by
      refine le_trans ?_ ((NearlyFuchsian.size_one_le (𝕜 := ℂ)).trans (by norm_num))
      simp [NearlyFuchsian.size]
    have := norm_le_norm_add_norm_sub' (P : Matrix (Fin 2) (Fin 2) ℂ) 1
    linarith
  rw [SpecialLinearGroup.coe_mul (P' * axisShift e') W, SpecialLinearGroup.coe_mul P' (axisShift e'),
    SpecialLinearGroup.coe_mul (P * axisShift (e : ℂ)) W,
    SpecialLinearGroup.coe_mul P (axisShift (e : ℂ)), ← sub_mul]
  refine (norm_mul_le _ _).trans ?_
  have key : ‖(P' : Matrix (Fin 2) (Fin 2) ℂ) * (axisShift e' : Matrix (Fin 2) (Fin 2) ℂ) -
      (P : Matrix (Fin 2) (Fin 2) ℂ) * (axisShift (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
      4 * (C₀ * ε * s) * (2 * Real.exp L + 2 * Real.exp L * 1) +
        (2 + 4 * (L * Real.exp L)) * (2 * Real.exp L * (|(n : ℝ)| * ε + ε / R)) := by
    have e1 : (P' : Matrix (Fin 2) (Fin 2) ℂ) * (axisShift e' : Matrix (Fin 2) (Fin 2) ℂ) -
        (P : Matrix (Fin 2) (Fin 2) ℂ) * (axisShift (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((P' : Matrix (Fin 2) (Fin 2) ℂ) - P) * (axisShift e' : Matrix (Fin 2) (Fin 2) ℂ) +
          (P : Matrix (Fin 2) (Fin 2) ℂ) *
            ((axisShift e' : Matrix (Fin 2) (Fin 2) ℂ) - axisShift (e : ℂ)) := by
      rw [sub_mul, mul_sub]; abel
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      · exact hPd.trans (le_of_eq (by ring))
      · refine (norm_le_norm_add_norm_sub' _ (axisShift (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).trans
          (add_le_add hAn (hA.trans ?_))
        exact mul_le_mul_of_nonneg_left hsmall (by positivity)
    · exact (norm_mul_le _ _).trans (mul_le_mul hPn hA (norm_nonneg _) (by positivity))
  refine (mul_le_mul key hW (norm_nonneg _) (by positivity)).trans ?_
  have hE := Real.one_le_exp hL
  have hd : ε / R = ε * (1 / R) := by ring
  rw [hd]
  have k1 : 1 ≤ Real.exp L ^ 2 := one_le_pow₀ hE
  have k2 : Real.exp L ≤ Real.exp L ^ 2 := by nlinarith
  have hn : 0 ≤ |(n : ℝ)| + 1 / R := by positivity
  have m1 : 32 * (C₀ * ε * s) * Real.exp L ≤
      16 * 2 * ((1 + C₀) * (1 + L) * Real.exp L ^ 2 * ε * s) := by
    have : C₀ * Real.exp L ≤ (1 + C₀) * (1 + L) * Real.exp L ^ 2 := by
      calc C₀ * Real.exp L ≤ (1 + C₀) * Real.exp L ^ 2 := by gcongr; linarith
        _ ≤ _ := by gcongr; exact le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ ε * s)]
  have m2 : (1 + 2 * (L * Real.exp L)) * Real.exp L ≤
      2 * ((1 + C₀) * (1 + L) * Real.exp L ^ 2) := by
    have : (1 + L) * Real.exp L ^ 2 ≤ (1 + C₀) * (1 + L) * Real.exp L ^ 2 := by
      gcongr; exact le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith
  calc (4 * (C₀ * ε * s) * (2 * Real.exp L + 2 * Real.exp L * 1) +
        (2 + 4 * (L * Real.exp L)) * (2 * Real.exp L * (|(n : ℝ)| * ε + ε * (1 / R)))) * 2
      = 32 * (C₀ * ε * s) * Real.exp L +
          8 * ((1 + 2 * (L * Real.exp L)) * Real.exp L * (ε * (|(n : ℝ)| + 1 / R))) := by ring
    _ ≤ 16 * 2 * ((1 + C₀) * (1 + L) * Real.exp L ^ 2 * ε * s) +
          8 * (2 * ((1 + C₀) * (1 + L) * Real.exp L ^ 2) * (ε * (|(n : ℝ)| + 1 / R))) := by
        gcongr
    _ ≤ _ := by
        have : 0 ≤ (1 + C₀) * (1 + L) * Real.exp L ^ 2 * (ε * (|(n : ℝ)| + 1 / R)) := by positivity
        linarith

end GluedPants

end SurfaceSubgroups
