import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.Knot.Closure.PlatRealisation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The knots `5₂` and `6₁` as plats

Two plat curves whose double points have rational sines, and their alternating codes with five
and six crossings.
-/

noncomputable section

open scoped Real
open Set

namespace Canon

/-- The parameter of sine `q` in the first quarter of the turn. -/
def sineParam (q : ℝ) : ℝ := Real.arcsin q / (2 * π)

lemma two_pi_mul_sineParam (q : ℝ) : 2 * π * sineParam q = Real.arcsin q := by
  unfold sineParam
  field_simp

lemma sineParam_mem {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) : sineParam q ∈ Ioo (0 : ℝ) (1 / 4) := by
  have hu := Real.arcsin_lt_pi_div_two.2 h₁
  have hπ := Real.pi_pos
  refine ⟨div_pos (Real.arcsin_pos.2 h₀) (by positivity), ?_⟩
  rw [sineParam, div_lt_iff₀ (by positivity)]
  linarith

lemma sineParam_lt {p q : ℝ} (hp : -1 ≤ p) (hq : q ≤ 1) (h : p < q) :
    sineParam p < sineParam q :=
  (div_lt_div_iff_of_pos_right (by positivity)).2 (Real.arcsin_lt_arcsin hp h hq)

/-- The parameters used below: the one of sine `q` in the first quarter, or those of sine `-q`
in the third and in the fourth. -/
def quarterParam (k : Fin 3) (q : ℝ) : ℝ :=
  ![sineParam q, 1 / 2 + sineParam q, 1 - sineParam q] k

lemma quarterParam_mem (k : Fin 3) {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) :
    quarterParam k q ∈ Ico (0 : ℝ) 1 := by
  have := sineParam_mem h₀ h₁
  fin_cases k <;> simp [quarterParam] <;> constructor <;> linarith [this.1, this.2]

lemma sin_quarterParam (k : Fin 3) {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) :
    Real.sin (2 * π * quarterParam k q) = if k = 0 then q else -q := by
  fin_cases k <;> simp [quarterParam, mul_add, mul_sub, two_pi_mul_sineParam,
    Real.sin_arcsin (by linarith : -1 ≤ q) h₁.le]
  rw [show 2 * π * 2⁻¹ + Real.arcsin q = Real.arcsin q + π by ring, Real.sin_add_pi,
    Real.sin_arcsin (by linarith) h₁.le]

lemma cos_quarterParam (k : Fin 3) (q : ℝ) :
    Real.cos (2 * π * quarterParam k q) = (if k = 1 then -1 else 1) * √(1 - q ^ 2) := by
  fin_cases k <;> simp [quarterParam, mul_add, mul_sub, two_pi_mul_sineParam, Real.cos_arcsin]
  rw [show 2 * π * 2⁻¹ + Real.arcsin q = Real.arcsin q + π by ring, Real.cos_add_pi,
    Real.cos_arcsin]

lemma eq_quarterParam {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (k : Fin 3) {q : ℝ} (h₀ : 0 < q)
    (h₁ : q < 1) (hs : Real.sin (2 * π * u) = if k = 0 then q else -q)
    (hc : 0 < (if k = 1 then -1 else 1) * Real.cos (2 * π * u)) : u = quarterParam k q := by
  refine eq_of_sin_eq_of_cos_mul_pos hu (quarterParam_mem k h₀ h₁)
    (hs.trans (sin_quarterParam k h₀ h₁).symm) ?_
  rw [cos_quarterParam k q, ← mul_assoc, mul_comm (Real.cos _)]
  exact mul_pos hc (Real.sqrt_pos.2 (by nlinarith))

namespace PlatCurve

variable (C : PlatCurve)

/-- The curve at a listed parameter. -/
lemma shadow_quarterParam (k : Fin 3) {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) :
    C.shadow (quarterParam k q) = (1 - 2 * q ^ 2,
      C.ordinate (if k = 0 then q else -q) ((if k = 1 then -1 else 1) * √(1 - q ^ 2))) := by
  refine Prod.ext ?_ ?_
  · simp only [shadow, Real.cos_two_mul, cos_quarterParam k q, mul_pow]
    rw [Real.sq_sqrt (by nlinarith)]
    split_ifs <;> ring
  · simp only [shadow, sin_quarterParam k h₀ h₁, cos_quarterParam k q]

/-- The velocity at a listed parameter. -/
lemma deriv_shadow_quarterParam (k : Fin 3) {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) :
    deriv C.shadow (quarterParam k q) = (2 * π) •
      C.velocity (if k = 0 then q else -q) ((if k = 1 then -1 else 1) * √(1 - q ^ 2)) := by
  rw [deriv_shadow, sin_quarterParam k h₀ h₁, cos_quarterParam k q]

/-- A crossing of the third and fourth quarters. -/
lemma shadow_third_eq_fourth {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1) (h : C.P q - q * C.R q = 0) :
    C.shadow (quarterParam 1 q) = C.shadow (quarterParam 2 q) := by
  rw [C.shadow_quarterParam _ h₀ h₁, C.shadow_quarterParam _ h₀ h₁]
  simp only [ordinate, P, Q, R, Prod.mk.injEq, true_and, Fin.reduceEq, if_false, if_true] at h ⊢
  linear_combination -2 * √(1 - q ^ 2) * h

/-- A crossing of the first and fourth quarters. -/
lemma shadow_first_eq_fourth {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1)
    (h : C.Q q + √(1 - q ^ 2) * C.R q = 0) :
    C.shadow (quarterParam 0 q) = C.shadow (quarterParam 2 q) := by
  rw [C.shadow_quarterParam _ h₀ h₁, C.shadow_quarterParam _ h₀ h₁]
  simp only [ordinate, P, Q, R, Prod.mk.injEq, true_and, Fin.reduceEq, if_false, if_true] at h ⊢
  linear_combination 2 * q * h

/-- A crossing of the first and third quarters. -/
lemma shadow_first_eq_third {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1)
    (h : √(1 - q ^ 2) * C.P q + q * C.Q q = 0) :
    C.shadow (quarterParam 0 q) = C.shadow (quarterParam 1 q) := by
  rw [C.shadow_quarterParam _ h₀ h₁, C.shadow_quarterParam _ h₀ h₁]
  simp only [ordinate, P, Q, R, Prod.mk.injEq, true_and, Fin.reduceEq, if_false, if_true] at h ⊢
  linear_combination 2 * h

end PlatCurve

namespace LinkDiagram

/-- The slots that the edges of `fiveTwo` join to those of each crossing. -/
def fiveTwoEdge (x : Fin 5 × Fin 4) : Fin 5 × Fin 4 :=
  ![![(1, 1), (1, 0), (3, 3), (4, 2)], ![(0, 1), (0, 0), (2, 3), (2, 2)],
    ![(4, 1), (3, 0), (1, 3), (1, 2)], ![(2, 1), (4, 0), (4, 3), (0, 2)],
    ![(3, 1), (2, 0), (0, 3), (3, 2)]] x.1 x.2

/-- The positive alternating code of the knot `5₂`. -/
def fiveTwo : LinkDiagram where
  numCrossings := 5
  numFreeCircles := 0
  edge := ⟨fiveTwoEdge, fiveTwoEdge, by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩
  edge_edge := by decide
  edge_ne := by decide
  isPositive := fun _ => true
  edge_outgoing := by decide

/-- The slots that the edges of `sixOne` join to those of each crossing. -/
def sixOneEdge (x : Fin 6 × Fin 4) : Fin 6 × Fin 4 :=
  ![![(5, 3), (4, 0), (1, 3), (1, 2)], ![(2, 1), (2, 0), (0, 3), (0, 2)],
    ![(1, 1), (1, 0), (3, 3), (3, 2)], ![(4, 3), (5, 0), (2, 3), (2, 2)],
    ![(0, 1), (5, 2), (5, 1), (3, 0)], ![(3, 1), (4, 2), (4, 1), (0, 0)]] x.1 x.2

/-- An alternating code of the stevedore knot `6₁`. -/
def sixOne : LinkDiagram where
  numCrossings := 6
  numFreeCircles := 0
  edge := ⟨sixOneEdge, sixOneEdge, by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩
  edge_edge := by decide
  edge_ne := by decide
  isPositive := ![true, true, true, true, false, false]
  edge_outgoing := by decide

end LinkDiagram

namespace KnotExample

/-- The coefficients of the plat curve of `5₂`. -/
def fiveTwoPlat : PlatCurve := ⟨-3, -300, 0, 49, 275, -55, -500⟩

/-- The visit of a crossing of `fiveTwo`, counted along the curve. -/
def fiveTwoVisit : Fin 5 × Bool ≃ Fin 10 where
  toFun x := if x.2 then ![2, 8, 4, 0, 6] x.1 else ![9, 3, 7, 5, 1] x.1
  invFun := ![(3, true), (4, false), (0, true), (1, false), (2, true), (3, false), (4, true),
    (2, false), (1, true), (0, false)]
  left_inv := by decide
  right_inv := by decide

/-- The parameters of the double points of the plat curve of `5₂`, in increasing order. -/
def fiveTwoParam : Fin 10 → ℝ :=
  ![quarterParam 0 (3 / 5), quarterParam 0 (4 / 5), quarterParam 1 (1 / 10),
    quarterParam 1 (2 / 10), quarterParam 1 (3 / 10), quarterParam 1 (3 / 5),
    quarterParam 2 (4 / 5), quarterParam 2 (3 / 10), quarterParam 2 (2 / 10),
    quarterParam 2 (1 / 10)]

lemma fiveTwoParam_strictMono : StrictMono fiveTwoParam := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  have a := sineParam_lt (p := 1 / 10) (q := 2 / 10) (by norm_num) (by norm_num) (by norm_num)
  have b := sineParam_lt (p := 2 / 10) (q := 3 / 10) (by norm_num) (by norm_num) (by norm_num)
  have c := sineParam_lt (p := 3 / 10) (q := 3 / 5) (by norm_num) (by norm_num) (by norm_num)
  have d := sineParam_lt (p := 3 / 5) (q := 4 / 5) (by norm_num) (by norm_num) (by norm_num)
  have e := (sineParam_mem (q := 4 / 5) (by norm_num) (by norm_num)).2
  have f := (sineParam_mem (q := 1 / 10) (by norm_num) (by norm_num)).1
  fin_cases i <;> simp [fiveTwoParam, quarterParam] <;>
    norm_num at a b c d e f ⊢ <;> linarith

lemma fiveTwoParam_mem (k : Fin 10) : fiveTwoParam k ∈ Ico (0 : ℝ) 1 := by
  fin_cases k <;> simp [fiveTwoParam, -mem_Ico] <;> refine quarterParam_mem _ ?_ ?_ <;> norm_num

lemma fiveTwoPlat_immersed (t : ℝ) : deriv fiveTwoPlat.shadow t ≠ 0 := by
  refine fiveTwoPlat.deriv_shadow_ne_zero (fun c hc => ?_) (fun s hs => ?_) t
  · simp only [PlatCurve.Q, PlatCurve.R, fiveTwoPlat]
    rcases sq_eq_one_iff.1 hc with rfl | rfl <;> norm_num
  · simp only [PlatCurve.P, PlatCurve.R, fiveTwoPlat]
    rcases sq_eq_one_iff.1 hs with rfl | rfl <;> norm_num

lemma fiveTwoPlat_meet : ∀ c : Fin 5, fiveTwoPlat.shadow (fiveTwoParam (fiveTwoVisit (c, true))) =
    fiveTwoPlat.shadow (fiveTwoParam (fiveTwoVisit (c, false))) := by
  intro c
  fin_cases c
  · change fiveTwoPlat.shadow (quarterParam 1 (1 / 10)) = fiveTwoPlat.shadow (quarterParam 2 (1 / 10))
    refine fiveTwoPlat.shadow_third_eq_fourth (q := 1 / 10) (by norm_num) (by norm_num) ?_
    norm_num [PlatCurve.P, PlatCurve.R, fiveTwoPlat]
  · change fiveTwoPlat.shadow (quarterParam 2 (2 / 10)) = fiveTwoPlat.shadow (quarterParam 1 (2 / 10))
    refine (fiveTwoPlat.shadow_third_eq_fourth (q := 2 / 10) (by norm_num) (by norm_num) ?_).symm
    norm_num [PlatCurve.P, PlatCurve.R, fiveTwoPlat]
  · change fiveTwoPlat.shadow (quarterParam 1 (3 / 10)) = fiveTwoPlat.shadow (quarterParam 2 (3 / 10))
    refine fiveTwoPlat.shadow_third_eq_fourth (q := 3 / 10) (by norm_num) (by norm_num) ?_
    norm_num [PlatCurve.P, PlatCurve.R, fiveTwoPlat]
  · change fiveTwoPlat.shadow (quarterParam 0 (3 / 5)) = fiveTwoPlat.shadow (quarterParam 1 (3 / 5))
    refine fiveTwoPlat.shadow_first_eq_third (q := 3 / 5) (by norm_num) (by norm_num) ?_
    rw [show √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    norm_num [PlatCurve.P, PlatCurve.Q, fiveTwoPlat]
  · change fiveTwoPlat.shadow (quarterParam 2 (4 / 5)) = fiveTwoPlat.shadow (quarterParam 0 (4 / 5))
    refine (fiveTwoPlat.shadow_first_eq_fourth (q := 4 / 5) (by norm_num) (by norm_num) ?_).symm
    rw [show √(1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    norm_num [PlatCurve.Q, PlatCurve.R, fiveTwoPlat]

lemma fiveTwoPlat_cross : ∀ c : Fin 5, 0 < Link.planeCross
    (deriv fiveTwoPlat.shadow (fiveTwoParam (fiveTwoVisit (c, true))))
    (deriv fiveTwoPlat.shadow (fiveTwoParam (fiveTwoVisit (c, false)))) := by
  intro c
  fin_cases c
  · change 0 < Link.planeCross (deriv fiveTwoPlat.shadow (quarterParam 1 (1 / 10)))
      (deriv fiveTwoPlat.shadow (quarterParam 2 (1 / 10)))
    rw [fiveTwoPlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      fiveTwoPlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num)]
    simp only [Fin.reduceEq, if_false, if_true, neg_one_mul, one_mul]
    have hc : 0 < √(1 - (1 / 10 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
    have he : √(1 - (1 / 10 : ℝ) ^ 2) ^ 2 = 99 / 100 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    generalize √(1 - (1 / 10 : ℝ) ^ 2) = x at hc he
    norm_num [PlatCurve.velocity, PlatCurve.P, PlatCurve.R, fiveTwoPlat, Link.planeCross, he]
    nlinarith [mul_pos (pow_pos Real.pi_pos 2) hc]
  · change 0 < Link.planeCross (deriv fiveTwoPlat.shadow (quarterParam 2 (2 / 10)))
      (deriv fiveTwoPlat.shadow (quarterParam 1 (2 / 10)))
    rw [fiveTwoPlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      fiveTwoPlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num)]
    simp only [Fin.reduceEq, if_false, if_true, neg_one_mul, one_mul]
    have hc : 0 < √(1 - (2 / 10 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
    have he : √(1 - (2 / 10 : ℝ) ^ 2) ^ 2 = 96 / 100 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    generalize √(1 - (2 / 10 : ℝ) ^ 2) = x at hc he
    norm_num [PlatCurve.velocity, PlatCurve.P, PlatCurve.R, fiveTwoPlat, Link.planeCross, he]
    nlinarith [mul_pos (pow_pos Real.pi_pos 2) hc]
  · change 0 < Link.planeCross (deriv fiveTwoPlat.shadow (quarterParam 1 (3 / 10)))
      (deriv fiveTwoPlat.shadow (quarterParam 2 (3 / 10)))
    rw [fiveTwoPlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      fiveTwoPlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num)]
    simp only [Fin.reduceEq, if_false, if_true, neg_one_mul, one_mul]
    have hc : 0 < √(1 - (3 / 10 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
    have he : √(1 - (3 / 10 : ℝ) ^ 2) ^ 2 = 91 / 100 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    generalize √(1 - (3 / 10 : ℝ) ^ 2) = x at hc he
    norm_num [PlatCurve.velocity, PlatCurve.P, PlatCurve.R, fiveTwoPlat, Link.planeCross, he]
    nlinarith [mul_pos (pow_pos Real.pi_pos 2) hc]
  · change 0 < Link.planeCross (deriv fiveTwoPlat.shadow (quarterParam 0 (3 / 5)))
      (deriv fiveTwoPlat.shadow (quarterParam 1 (3 / 5)))
    rw [fiveTwoPlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      fiveTwoPlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      show √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    simp only [Fin.reduceEq, if_false, if_true, neg_one_mul, one_mul]
    norm_num [PlatCurve.velocity, PlatCurve.P, PlatCurve.R, fiveTwoPlat, Link.planeCross]
    nlinarith [pow_pos Real.pi_pos 2]
  · change 0 < Link.planeCross (deriv fiveTwoPlat.shadow (quarterParam 2 (4 / 5)))
      (deriv fiveTwoPlat.shadow (quarterParam 0 (4 / 5)))
    rw [fiveTwoPlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      fiveTwoPlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      show √(1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    simp only [Fin.reduceEq, if_false, if_true, one_mul]
    norm_num [PlatCurve.velocity, PlatCurve.P, PlatCurve.R, fiveTwoPlat, Link.planeCross]
    nlinarith [pow_pos Real.pi_pos 2]

lemma fiveTwoPlat_only : ∀ u ∈ Ico (0 : ℝ) 1, ∀ v ∈ Ico (0 : ℝ) 1,
    fiveTwoPlat.shadow u = fiveTwoPlat.shadow v → u = v ∨ ∃ c b,
      u = fiveTwoParam (fiveTwoVisit (c, b)) ∧ v = fiveTwoParam (fiveTwoVisit (c, !b)) := by
  have h10 : (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 := by norm_num
  have h20 : (0 : ℝ) < 2 / 10 ∧ (2 / 10 : ℝ) < 1 := by norm_num
  have h30 : (0 : ℝ) < 3 / 10 ∧ (3 / 10 : ℝ) < 1 := by norm_num
  have h35 : (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 := by norm_num
  have h45 : (0 : ℝ) < 4 / 5 ∧ (4 / 5 : ℝ) < 1 := by norm_num
  intro u hu v hv h
  have e1 := Real.sin_sq_add_cos_sq (2 * π * u)
  rcases fiveTwoPlat.shadow_eq_imp h with
    ⟨hs, hc⟩ | ⟨hs, hc, h0⟩ | ⟨hs, hc, h0⟩ | ⟨hs, hc, h0⟩
  · exact Or.inl (eq_of_cos_sin_eq hu hv hc.symm hs.symm)
  all_goals generalize hS : Real.sin (2 * π * u) = s at e1 h0 hs
  all_goals generalize hC : Real.cos (2 * π * u) = c at e1 h0 hc
  all_goals simp only [PlatCurve.P, PlatCurve.Q, PlatCurve.R, fiveTwoPlat] at h0
  all_goals right
  · obtain rfl : c = 3 / 5 := by
      have hb := (abs_le.1 ((sq_le_one_iff_abs_le_one c).1 (by linarith [sq_nonneg s]))).2
      rcases mul_eq_zero.1 (show (5 * c - 3) * (100 * c ^ 2 + 5 * c - 108) = 0 by
        linear_combination h0 + (500 * c - 275) * e1) with h | h
      · linarith
      · linarith [sq_nonneg s]
    obtain rfl | rfl : s = 4 / 5 ∨ s = -(4 / 5) :=
      sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
    · refine ⟨(4 : Fin 5), false, ?_, ?_⟩
      · exact eq_quarterParam hu 0 h45.1 h45.2 (by simp [hS]) (by simp [hC])
      · exact eq_quarterParam hv 2 h45.1 h45.2 (by simp [hs]) (by simp [hc])
    · refine ⟨(4 : Fin 5), true, ?_, ?_⟩
      · exact eq_quarterParam hu 2 h45.1 h45.2 (by simp [hS]) (by simp [hC])
      · exact eq_quarterParam hv 0 h45.1 h45.2 (by simp [hs]) (by simp [hc])
  · have hroot : (10 * s + 1) * (10 * s + 2) * (10 * s + 3) = 0 := by
      linear_combination -2 * h0
    simp only [mul_eq_zero] at hroot
    have hs' : s = -(1 / 10) ∨ s = -(2 / 10) ∨ s = -(3 / 10) := by
      rcases hroot with (h | h) | h
      exacts [Or.inl (by linarith), Or.inr (Or.inl (by linarith)), Or.inr (Or.inr (by linarith))]
    have hc0 : c ≠ 0 := by
      rintro rfl
      rcases hs' with rfl | rfl | rfl <;> norm_num at e1
    rcases lt_or_gt_of_ne hc0 with hc1 | hc1 <;> rcases hs' with rfl | rfl | rfl
    · exact ⟨(0 : Fin 5), true, eq_quarterParam hu 1 h10.1 h10.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 2 h10.1 h10.2 (by simp [hs]) (by simpa [hc])⟩
    · exact ⟨(1 : Fin 5), false, eq_quarterParam hu 1 h20.1 h20.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 2 h20.1 h20.2 (by simp [hs]) (by simpa [hc])⟩
    · exact ⟨(2 : Fin 5), true, eq_quarterParam hu 1 h30.1 h30.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 2 h30.1 h30.2 (by simp [hs]) (by simpa [hc])⟩
    · exact ⟨(0 : Fin 5), false, eq_quarterParam hu 2 h10.1 h10.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 1 h10.1 h10.2 (by simp [hs]) (by simpa [hc])⟩
    · exact ⟨(1 : Fin 5), true, eq_quarterParam hu 2 h20.1 h20.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 1 h20.1 h20.2 (by simp [hs]) (by simpa [hc])⟩
    · exact ⟨(2 : Fin 5), false, eq_quarterParam hu 2 h30.1 h30.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 1 h30.1 h30.2 (by simp [hs]) (by simpa [hc])⟩
  · have hlin : 4 * s - 3 * c = 0 := by
      refine (mul_eq_zero.1 (show (4 * s - 3 * c) * (81 * s ^ 2 - 15 * s * c + c ^ 2) = 0 by
        linear_combination h0 + (49 * s - 3 * c) * e1)).resolve_right fun h => ?_
      nlinarith [sq_nonneg (2 * c - 15 * s), sq_nonneg s]
    obtain rfl | rfl : s = 3 / 5 ∨ s = -(3 / 5) := sq_eq_sq_iff_eq_or_eq_neg.1 (by
      have hc4 : c = 4 / 3 * s := by linarith
      rw [hc4] at e1; linarith)
    · obtain rfl : c = 4 / 5 := by linarith
      exact ⟨(3 : Fin 5), true, eq_quarterParam hu 0 h35.1 h35.2 (by simp [hS]) (by simp [hC]),
        eq_quarterParam hv 1 h35.1 h35.2 (by simp [hs]) (by simp [hc])⟩
    · obtain rfl : c = -(4 / 5) := by linarith
      exact ⟨(3 : Fin 5), false, eq_quarterParam hu 1 h35.1 h35.2 (by simp [hS])
          (by simp [hC]),
        eq_quarterParam hv 0 h35.1 h35.2 (by simp [hs]) (by simp [hc])⟩

theorem exists_fiveTwo_isProjectionOf : ∃ K : Knot, LinkDiagram.fiveTwo.IsProjectionOf K.1 := by
  refine LinkDiagram.exists_knot_isProjectionOf (D := LinkDiagram.fiveTwo) rfl
    fiveTwoPlat.contDiff_shadow fiveTwoPlat.shadow_periodic fiveTwoPlat_immersed fiveTwoParam
    fiveTwoParam_strictMono fiveTwoParam_mem fiveTwoVisit ?_ fiveTwoPlat_meet fiveTwoPlat_only
    fun c => ?_
  · rintro ⟨c, b⟩
    revert c b
    show ∀ (c : Fin 5) (b : Bool), _
    decide +kernel
  · simp only [LinkDiagram.fiveTwo, if_true, one_mul]
    exact fiveTwoPlat_cross c

/-- The coefficients of the plat curve of `6₁`. -/
def sixOnePlat : PlatCurve := ⟨3, 1400, 10000, -10, -6650, 115, 6500⟩

/-- The visit of a crossing of `sixOne`, counted along the curve. -/
def sixOneVisit : Fin 6 × Bool ≃ Fin 12 where
  toFun x := if x.2 then ![11, 3, 9, 5, 7, 1] x.1 else ![2, 10, 4, 8, 0, 6] x.1
  invFun := ![(4, false), (5, true), (0, false), (1, true), (2, false), (3, true), (5, false),
    (4, true), (3, false), (2, true), (1, false), (0, true)]
  left_inv := by decide
  right_inv := by decide

/-- The parameters of the double points of the plat curve of `6₁`, in increasing order. -/
def sixOneParam : Fin 12 → ℝ :=
  ![quarterParam 0 (5 / 13), quarterParam 0 (3 / 5), quarterParam 1 (1 / 20),
    quarterParam 1 (1 / 10), quarterParam 1 (1 / 5), quarterParam 1 (3 / 10),
    quarterParam 1 (3 / 5), quarterParam 2 (5 / 13), quarterParam 2 (3 / 10),
    quarterParam 2 (1 / 5), quarterParam 2 (1 / 10), quarterParam 2 (1 / 20)]

lemma sixOneParam_strictMono : StrictMono sixOneParam := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  have a := sineParam_lt (p := 1 / 20) (q := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  have b := sineParam_lt (p := 1 / 10) (q := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
  have c := sineParam_lt (p := 1 / 5) (q := 3 / 10) (by norm_num) (by norm_num) (by norm_num)
  have d := sineParam_lt (p := 3 / 10) (q := 5 / 13) (by norm_num) (by norm_num) (by norm_num)
  have d' := sineParam_lt (p := 5 / 13) (q := 3 / 5) (by norm_num) (by norm_num) (by norm_num)
  have e := (sineParam_mem (q := 3 / 5) (by norm_num) (by norm_num)).2
  have f := (sineParam_mem (q := 1 / 20) (by norm_num) (by norm_num)).1
  fin_cases i <;> simp [sixOneParam, quarterParam] <;>
    norm_num at a b c d d' e f ⊢ <;> linarith

lemma sixOneParam_mem (k : Fin 12) : sixOneParam k ∈ Ico (0 : ℝ) 1 := by
  fin_cases k <;> simp [sixOneParam, -mem_Ico] <;> refine quarterParam_mem _ ?_ ?_ <;> norm_num

lemma sixOnePlat_immersed (t : ℝ) : deriv sixOnePlat.shadow t ≠ 0 := by
  refine sixOnePlat.deriv_shadow_ne_zero (fun c hc => ?_) (fun s hs => ?_) t
  · simp only [PlatCurve.Q, PlatCurve.R, sixOnePlat]
    rcases sq_eq_one_iff.1 hc with rfl | rfl <;> norm_num
  · simp only [PlatCurve.P, PlatCurve.R, sixOnePlat]
    rcases sq_eq_one_iff.1 hs with rfl | rfl <;> norm_num

lemma sixOnePlat_meet : ∀ c : Fin 6, sixOnePlat.shadow (sixOneParam (sixOneVisit (c, true))) =
    sixOnePlat.shadow (sixOneParam (sixOneVisit (c, false))) := by
  intro c
  fin_cases c
  · change sixOnePlat.shadow (quarterParam 2 (1 / 20)) = sixOnePlat.shadow (quarterParam 1 (1 / 20))
    refine (sixOnePlat.shadow_third_eq_fourth (q := 1 / 20) (by norm_num) (by norm_num) ?_).symm
    norm_num [PlatCurve.P, PlatCurve.Q, PlatCurve.R, sixOnePlat]
  · change sixOnePlat.shadow (quarterParam 1 (1 / 10)) = sixOnePlat.shadow (quarterParam 2 (1 / 10))
    refine sixOnePlat.shadow_third_eq_fourth (q := 1 / 10) (by norm_num) (by norm_num) ?_
    norm_num [PlatCurve.P, PlatCurve.Q, PlatCurve.R, sixOnePlat]
  · change sixOnePlat.shadow (quarterParam 2 (1 / 5)) = sixOnePlat.shadow (quarterParam 1 (1 / 5))
    refine (sixOnePlat.shadow_third_eq_fourth (q := 1 / 5) (by norm_num) (by norm_num) ?_).symm
    norm_num [PlatCurve.P, PlatCurve.Q, PlatCurve.R, sixOnePlat]
  · change sixOnePlat.shadow (quarterParam 1 (3 / 10)) = sixOnePlat.shadow (quarterParam 2 (3 / 10))
    refine sixOnePlat.shadow_third_eq_fourth (q := 3 / 10) (by norm_num) (by norm_num) ?_
    norm_num [PlatCurve.P, PlatCurve.Q, PlatCurve.R, sixOnePlat]
  · change sixOnePlat.shadow (quarterParam 2 (5 / 13)) = sixOnePlat.shadow (quarterParam 0 (5 / 13))
    refine (sixOnePlat.shadow_first_eq_fourth (q := 5 / 13) (by norm_num) (by norm_num) ?_).symm
    rw [show √(1 - (5 / 13 : ℝ) ^ 2) = 12 / 13 by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    norm_num [PlatCurve.P, PlatCurve.Q, PlatCurve.R, sixOnePlat]
  · change sixOnePlat.shadow (quarterParam 0 (3 / 5)) = sixOnePlat.shadow (quarterParam 1 (3 / 5))
    refine sixOnePlat.shadow_first_eq_third (q := 3 / 5) (by norm_num) (by norm_num) ?_
    rw [show √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    norm_num [PlatCurve.P, PlatCurve.Q, PlatCurve.R, sixOnePlat]

lemma sixOnePlat_cross : ∀ c : Fin 6,
    0 < (if LinkDiagram.sixOne.isPositive c then (1 : ℝ) else -1) * Link.planeCross
      (deriv sixOnePlat.shadow (sixOneParam (sixOneVisit (c, true))))
      (deriv sixOnePlat.shadow (sixOneParam (sixOneVisit (c, false)))) := by
  intro c
  fin_cases c <;>
    simp only [LinkDiagram.sixOne, Matrix.cons_val, Fin.reduceFinMk, if_true, if_false,
      Bool.false_eq_true, one_mul, neg_one_mul]
  · change 0 < Link.planeCross (deriv sixOnePlat.shadow (quarterParam 2 (1 / 20)))
      (deriv sixOnePlat.shadow (quarterParam 1 (1 / 20)))
    rw [sixOnePlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      sixOnePlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num)]
    simp only [Fin.reduceEq, if_false, if_true, neg_one_mul, one_mul]
    have hc : 0 < √(1 - (1 / 20 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
    have he : √(1 - (1 / 20 : ℝ) ^ 2) ^ 2 = 399 / 400 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    generalize √(1 - (1 / 20 : ℝ) ^ 2) = x at hc he
    norm_num [PlatCurve.velocity, PlatCurve.P, PlatCurve.R, sixOnePlat, Link.planeCross, he]
    nlinarith [mul_pos (pow_pos Real.pi_pos 2) hc]
  · change 0 < Link.planeCross (deriv sixOnePlat.shadow (quarterParam 1 (1 / 10)))
      (deriv sixOnePlat.shadow (quarterParam 2 (1 / 10)))
    rw [sixOnePlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      sixOnePlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num)]
    simp only [Fin.reduceEq, if_false, if_true, neg_one_mul, one_mul]
    have hc : 0 < √(1 - (1 / 10 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
    have he : √(1 - (1 / 10 : ℝ) ^ 2) ^ 2 = 99 / 100 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    generalize √(1 - (1 / 10 : ℝ) ^ 2) = x at hc he
    norm_num [PlatCurve.velocity, PlatCurve.P, PlatCurve.R, sixOnePlat, Link.planeCross, he]
    nlinarith [mul_pos (pow_pos Real.pi_pos 2) hc]
  · change 0 < Link.planeCross (deriv sixOnePlat.shadow (quarterParam 2 (1 / 5)))
      (deriv sixOnePlat.shadow (quarterParam 1 (1 / 5)))
    rw [sixOnePlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      sixOnePlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num)]
    simp only [Fin.reduceEq, if_false, if_true, neg_one_mul, one_mul]
    have hc : 0 < √(1 - (1 / 5 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
    have he : √(1 - (1 / 5 : ℝ) ^ 2) ^ 2 = 24 / 25 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    generalize √(1 - (1 / 5 : ℝ) ^ 2) = x at hc he
    norm_num [PlatCurve.velocity, PlatCurve.P, PlatCurve.R, sixOnePlat, Link.planeCross, he]
    nlinarith [mul_pos (pow_pos Real.pi_pos 2) hc]
  · change 0 < Link.planeCross (deriv sixOnePlat.shadow (quarterParam 1 (3 / 10)))
      (deriv sixOnePlat.shadow (quarterParam 2 (3 / 10)))
    rw [sixOnePlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      sixOnePlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num)]
    simp only [Fin.reduceEq, if_false, if_true, neg_one_mul, one_mul]
    have hc : 0 < √(1 - (3 / 10 : ℝ) ^ 2) := Real.sqrt_pos.2 (by norm_num)
    have he : √(1 - (3 / 10 : ℝ) ^ 2) ^ 2 = 91 / 100 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    generalize √(1 - (3 / 10 : ℝ) ^ 2) = x at hc he
    norm_num [PlatCurve.velocity, PlatCurve.P, PlatCurve.R, sixOnePlat, Link.planeCross, he]
    nlinarith [mul_pos (pow_pos Real.pi_pos 2) hc]
  · change 0 < -Link.planeCross (deriv sixOnePlat.shadow (quarterParam 2 (5 / 13)))
      (deriv sixOnePlat.shadow (quarterParam 0 (5 / 13)))
    rw [sixOnePlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      sixOnePlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      show √(1 - (5 / 13 : ℝ) ^ 2) = 12 / 13 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    simp only [Fin.reduceEq, if_false, if_true, one_mul]
    norm_num [PlatCurve.velocity, PlatCurve.P, PlatCurve.R, sixOnePlat, Link.planeCross]
    nlinarith [pow_pos Real.pi_pos 2]
  · change 0 < -Link.planeCross (deriv sixOnePlat.shadow (quarterParam 0 (3 / 5)))
      (deriv sixOnePlat.shadow (quarterParam 1 (3 / 5)))
    rw [sixOnePlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      sixOnePlat.deriv_shadow_quarterParam _ (by norm_num) (by norm_num),
      show √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    simp only [Fin.reduceEq, if_false, if_true, neg_one_mul, one_mul]
    norm_num [PlatCurve.velocity, PlatCurve.P, PlatCurve.R, sixOnePlat, Link.planeCross]
    nlinarith [pow_pos Real.pi_pos 2]

lemma sixOnePlat_only : ∀ u ∈ Ico (0 : ℝ) 1, ∀ v ∈ Ico (0 : ℝ) 1,
    sixOnePlat.shadow u = sixOnePlat.shadow v → u = v ∨ ∃ c b,
      u = sixOneParam (sixOneVisit (c, b)) ∧ v = sixOneParam (sixOneVisit (c, !b)) := by
  have h120 : (0 : ℝ) < 1 / 20 ∧ (1 / 20 : ℝ) < 1 := by norm_num
  have h110 : (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) < 1 := by norm_num
  have h15 : (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 1 := by norm_num
  have h30 : (0 : ℝ) < 3 / 10 ∧ (3 / 10 : ℝ) < 1 := by norm_num
  have h35 : (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 := by norm_num
  have h513 : (0 : ℝ) < 5 / 13 ∧ (5 / 13 : ℝ) < 1 := by norm_num
  intro u hu v hv h
  have e1 := Real.sin_sq_add_cos_sq (2 * π * u)
  rcases sixOnePlat.shadow_eq_imp h with
    ⟨hs, hc⟩ | ⟨hs, hc, h0⟩ | ⟨hs, hc, h0⟩ | ⟨hs, hc, h0⟩
  · exact Or.inl (eq_of_cos_sin_eq hu hv hc.symm hs.symm)
  all_goals generalize hS : Real.sin (2 * π * u) = s at e1 h0 hs
  all_goals generalize hC : Real.cos (2 * π * u) = c at e1 h0 hc
  all_goals simp only [PlatCurve.P, PlatCurve.Q, PlatCurve.R, sixOnePlat] at h0
  all_goals right
  · obtain rfl : c = 12 / 13 := by
      have hb := abs_le.1 ((sq_le_one_iff_abs_le_one c).1 (by linarith [sq_nonneg s]))
      rcases mul_eq_zero.1 (show (13 * c - 12) * (-500 * c ^ 2 + 50 * c + 555) = 0 by
        linear_combination h0 + (6650 - 6500 * c) * e1) with h | h
      · linarith
      · linarith [sq_nonneg s, hb.1]
    obtain rfl | rfl : s = 5 / 13 ∨ s = -(5 / 13) :=
      sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
    · exact ⟨(4 : Fin 6), false, eq_quarterParam hu 0 h513.1 h513.2 (by simp [hS]) (by simp [hC]),
        eq_quarterParam hv 2 h513.1 h513.2 (by simp [hs]) (by simp [hc])⟩
    · exact ⟨(4 : Fin 6), true, eq_quarterParam hu 2 h513.1 h513.2 (by simp [hS]) (by simp [hC]),
        eq_quarterParam hv 0 h513.1 h513.2 (by simp [hs]) (by simp [hc])⟩
  · have hroot : (20 * s + 1) * (10 * s + 1) * (5 * s + 1) * (10 * s + 3) = 0 := by
      linear_combination h0
    simp only [mul_eq_zero] at hroot
    have hs' : s = -(1 / 20) ∨ s = -(1 / 10) ∨ s = -(1 / 5) ∨ s = -(3 / 10) := by
      rcases hroot with ((h | h) | h) | h
      exacts [Or.inl (by linarith), Or.inr (Or.inl (by linarith)),
        Or.inr (Or.inr (Or.inl (by linarith))), Or.inr (Or.inr (Or.inr (by linarith)))]
    have hc0 : c ≠ 0 := by
      rintro rfl
      rcases hs' with rfl | rfl | rfl | rfl <;> norm_num at e1
    rcases lt_or_gt_of_ne hc0 with hc1 | hc1 <;> rcases hs' with rfl | rfl | rfl | rfl
    · exact ⟨(0 : Fin 6), false, eq_quarterParam hu 1 h120.1 h120.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 2 h120.1 h120.2 (by simp [hs]) (by simpa [hc])⟩
    · exact ⟨(1 : Fin 6), true, eq_quarterParam hu 1 h110.1 h110.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 2 h110.1 h110.2 (by simp [hs]) (by simpa [hc])⟩
    · exact ⟨(2 : Fin 6), false, eq_quarterParam hu 1 h15.1 h15.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 2 h15.1 h15.2 (by simp [hs]) (by simpa [hc])⟩
    · exact ⟨(3 : Fin 6), true, eq_quarterParam hu 1 h30.1 h30.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 2 h30.1 h30.2 (by simp [hs]) (by simpa [hc])⟩
    · exact ⟨(0 : Fin 6), true, eq_quarterParam hu 2 h120.1 h120.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 1 h120.1 h120.2 (by simp [hs]) (by simpa [hc])⟩
    · exact ⟨(1 : Fin 6), false, eq_quarterParam hu 2 h110.1 h110.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 1 h110.1 h110.2 (by simp [hs]) (by simpa [hc])⟩
    · exact ⟨(2 : Fin 6), true, eq_quarterParam hu 2 h15.1 h15.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 1 h15.1 h15.2 (by simp [hs]) (by simpa [hc])⟩
    · exact ⟨(3 : Fin 6), false, eq_quarterParam hu 2 h30.1 h30.2 (by simp [hS]) (by simpa [hC]),
        eq_quarterParam hv 1 h30.1 h30.2 (by simp [hs]) (by simpa [hc])⟩
  · have hlin : 4 * s - 3 * c = 0 := by
      refine (mul_eq_zero.1 (show (4 * s - 3 * c) * (-1665 * s ^ 4 + 1602 * s ^ 3 * c -
          466 * s ^ 2 * c ^ 2 + 2 * s * c ^ 3 - c ^ 4) = 0 by
        linear_combination h0 + (1400 * c * s ^ 2 - 6650 * s ^ 3 +
          (3 * c - 10 * s) * (s ^ 2 + c ^ 2 + 1)) * e1)).resolve_right fun h => ?_
      have h2 : s ^ 2 * c ^ 2 = 0 := by
        nlinarith [sq_nonneg (s * (1665 * s - 801 * c)), sq_nonneg (c * (s - c)),
          sq_nonneg (s * c)]
      rcases mul_eq_zero.1 h2 with h3 | h3 <;> simp only [sq_eq_zero_iff] at h3 <;> subst h3 <;>
        norm_num at h e1 <;> rcases e1 with e | e <;> linarith
    obtain rfl | rfl : s = 3 / 5 ∨ s = -(3 / 5) := sq_eq_sq_iff_eq_or_eq_neg.1 (by
      have hc4 : c = 4 / 3 * s := by linarith
      rw [hc4] at e1; linarith)
    · obtain rfl : c = 4 / 5 := by linarith
      exact ⟨(5 : Fin 6), true, eq_quarterParam hu 0 h35.1 h35.2 (by simp [hS]) (by simp [hC]),
        eq_quarterParam hv 1 h35.1 h35.2 (by simp [hs]) (by simp [hc])⟩
    · obtain rfl : c = -(4 / 5) := by linarith
      exact ⟨(5 : Fin 6), false, eq_quarterParam hu 1 h35.1 h35.2 (by simp [hS]) (by simp [hC]),
        eq_quarterParam hv 0 h35.1 h35.2 (by simp [hs]) (by simp [hc])⟩

theorem exists_sixOne_isProjectionOf : ∃ K : Knot, LinkDiagram.sixOne.IsProjectionOf K.1 := by
  refine LinkDiagram.exists_knot_isProjectionOf (D := LinkDiagram.sixOne) rfl
    sixOnePlat.contDiff_shadow sixOnePlat.shadow_periodic sixOnePlat_immersed sixOneParam
    sixOneParam_strictMono sixOneParam_mem sixOneVisit ?_ sixOnePlat_meet sixOnePlat_only
    sixOnePlat_cross
  rintro ⟨c, b⟩
  revert c b
  show ∀ (c : Fin 6) (b : Bool), _
  decide +kernel

end KnotExample

end Canon

end
