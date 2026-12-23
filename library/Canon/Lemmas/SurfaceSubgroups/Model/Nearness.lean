import Canon.Lemmas.SurfaceSubgroups.Model.Comparison
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Good glued pants follow the plane model

Along a segment of bounded length the frames of good glued pants differ from those of the plane
model by a multiple of `ε`: each crossing costs its length times `ε` and `ε / R`, the positions
drift by one at each crossing and wrap only where the segment is long.

## Main results

* `SurfaceSubgroups.GluedPants.IsComparable.norm_word_sub_le`: the comparison along a word.
* `SurfaceSubgroups.GluedPants.signNear_of_dist_le`: the local comparison.
-/

open scoped MatrixGroups Matrix.Norms.Frobenius
open Matrix Hyperbolic.GoodPants

noncomputable section

namespace SurfaceSubgroups

open NearlyFuchsian (complexify realTranslation size SignNear)

/-- A matrix read between two points of the axis is as large as their distance makes it. -/
theorem size_conj_le {g : SL(2, ℝ)} {u b L : ℝ}
    (h : dist (axisPoint u) (g • axisPoint b) ≤ L) :
    size (realTranslation (-u) * g * realTranslation b) ≤ 2 * Real.exp L := by
  have hL : 0 ≤ L := dist_nonneg.trans h
  have h1 := size_sq_eq_cosh_dist (realTranslation (-u) * g * realTranslation b)
  rw [mul_smul, mul_smul, realTranslation_smul_axisPoint, add_zero,
    ← dist_smul (realTranslation u), realTranslation_smul_axisPoint, add_zero, ← mul_smul,
    ← NearlyFuchsian.realTranslation_add, add_neg_cancel, NearlyFuchsian.realTranslation_zero,
    one_smul] at h1
  have h2 : Real.cosh (dist (axisPoint u) (g • axisPoint b)) ≤ Real.exp L := by
    refine le_trans ?_ (Real.exp_le_exp.2 h)
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.2 (neg_le_self (dist_nonneg (x := axisPoint u)
      (y := g • axisPoint b)))]
  have := Real.one_le_exp hL
  nlinarith [NearlyFuchsian.size_nonneg (realTranslation (-u) * g * realTranslation b)]

/-- The seam is at least `exp (- R / 2)`. -/
theorem one_le_sinh_halfSeam_mul_exp {R : ℝ} (hR : 0 < R) :
    1 ≤ Real.sinh (halfSeam R) * Real.exp (R / 2) := by
  rw [sinh_halfSeam, one_div_mul_eq_div,
    le_div_iff₀ (by linarith [Real.sinh_pos_iff.2 (half_pos hR)]), Real.sinh_eq]
  linarith [Real.exp_pos (-(R / 2))]

/-- A position where the seam looks short is near the middle half of the cuff. -/
theorem abs_le_of_sinh_mul_cosh_le {R L u : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (h : Real.sinh (halfSeam R) * Real.cosh u ≤ L * Real.exp L) :
    |u| ≤ R / 2 + 2 * L + 1 := by
  have h1 : Real.exp |u| ≤ 2 * Real.cosh u := by
    rw [← Real.cosh_abs u, Real.cosh_eq]; linarith [Real.exp_pos (-|u|)]
  have h2 : Real.cosh u ≤ L * Real.exp L * Real.exp (R / 2) := by
    have := mul_le_mul_of_nonneg_right h (Real.exp_pos (R / 2)).le
    have := mul_le_mul_of_nonneg_left (one_le_sinh_halfSeam_mul_exp hR) (Real.cosh_pos u).le
    nlinarith
  have h3 : 2 * L ≤ Real.exp (L + 1) := by
    rw [Real.exp_add]
    have := Real.add_one_le_exp L
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith [Real.exp_pos L]
  rw [← Real.exp_le_exp]
  calc Real.exp |u| ≤ 2 * L * (Real.exp L * Real.exp (R / 2)) := by linarith
    _ ≤ Real.exp (L + 1) * (Real.exp L * Real.exp (R / 2)) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Two positions far apart: at one of them the seam looks long. -/
theorem one_le_mul_sinh_mul_cosh_add {R v w : ℝ} (hR : 0 < R) (h : R - 1 ≤ |v| + |w|) :
    1 ≤ 10 * (Real.sinh (halfSeam R) * Real.cosh v + Real.sinh (halfSeam R) * Real.cosh w) := by
  have hs := sinh_halfSeam_pos hR
  have key : ∀ t, (R - 1) / 2 ≤ |t| → 1 ≤ 10 * (Real.sinh (halfSeam R) * Real.cosh t) := by
    intro t ht
    have h1 : Real.exp ((R - 1) / 2) ≤ 2 * Real.cosh t := by
      refine (Real.exp_le_exp.2 ht).trans ?_
      rw [← Real.cosh_abs t, Real.cosh_eq]; linarith [Real.exp_pos (-|t|)]
    have h2 : Real.exp ((R - 1) / 2) * Real.exp (1 / 2) = Real.exp (R / 2) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (1 / 2) ≤ 3 := by
      have := Real.exp_one_lt_three
      have := Real.exp_le_exp.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      linarith
    have := one_le_sinh_halfSeam_mul_exp hR
    have := mul_le_mul_of_nonneg_left h1 hs.le
    have := mul_le_mul_of_nonneg_left h3
      (mul_nonneg hs.le (Real.exp_pos ((R - 1) / 2)).le)
    rw [← h2] at *
    nlinarith
  have := mul_nonneg hs.le (Real.cosh_pos v).le
  have := mul_nonneg hs.le (Real.cosh_pos w).le
  rcases le_or_gt ((R - 1) / 2) |v| with hv | hv
  · linarith [key v hv]
  · linarith [key w (by linarith)]

/-- A short translation is near the identity. -/
theorem norm_axisShift_sub_one_le {e L : ℝ} (he : |e| ≤ L) :
    ‖(axisShift (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ |e| * Real.exp L := by
  have key : ∀ x : ℝ, |x| ≤ L → |Real.exp x - 1| ≤ |x| * Real.exp L := by
    intro x hx
    rw [abs_le]
    constructor
    · have := Real.add_one_le_exp x
      nlinarith [Real.one_le_exp (abs_nonneg x |>.trans hx), abs_nonneg x, neg_abs_le x]
    · have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
        rw [← Real.exp_add] at this; simp at this; linarith
      refine h1.trans ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos x)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((le_abs_self x).trans hx)) (abs_nonneg x)
  refine (norm_le_sum_entries _).trans ?_
  have h1 := key (e / 2) (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg e])
  have h2 := key (-(e / 2)) (by
    rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg e])
  rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  have e1 : Complex.exp ((e : ℂ) / 2) - 1 = ((Real.exp (e / 2) - 1 : ℝ) : ℂ) := by push_cast; rfl
  have e2 : Complex.exp (-((e : ℂ) / 2)) - 1 = ((Real.exp (-(e / 2)) - 1 : ℝ) : ℂ) := by
    push_cast; rfl
  simp only [Matrix.sub_apply, coe_axisShift, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one, one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_iff, one_apply_ne,
    sub_zero, norm_zero, e1, e2, Complex.norm_real, Real.norm_eq_abs]
  linarith

namespace GluedPants

variable {Γ : Subgroup SL(2, ℂ)} (S : GluedPants Γ)

/-- The constant of a single step. -/
def stepConst (C₀ L : ℝ) : ℝ :=
  32 * (1 + C₀) * (1 + L) * Real.exp L ^ 2

/-- The constant of a word. -/
def wordConst (C₀ L : ℝ) : ℝ :=
  Real.exp (9 * Real.exp L ^ 2 * L) *
    ((2 * Real.exp L + 1) * stepConst C₀ L * ((41 * Real.exp L + 1) * L + 11))

/-- The hypotheses of the comparison. -/
structure IsComparable (S : GluedPants Γ) (R ε C₀ L : ℝ) : Prop where
  le_R : 20 + 16 * L ≤ R
  nonneg_ε : 0 ≤ ε
  nonneg_C₀ : 0 ≤ C₀
  nonneg_L : 0 ≤ L
  isGood : S.IsGood R ε
  seamsWithin : S.SeamsWithin R (C₀ * ε * Real.sinh (halfSeam R))
  small : (wordConst C₀ L + 5) * ε ≤ 1

variable {S} {R ε C₀ L : ℝ}

theorem IsComparable.R_pos (h : S.IsComparable R ε C₀ L) : 0 < R := by
  linarith [h.le_R, h.nonneg_L]

/-- Short segments are short for the ping-pong. -/
theorem IsComparable.four_mul_cosh_lt (h : S.IsComparable R ε C₀ L) {d : ℝ} (hd0 : 0 ≤ d)
    (hd : d ≤ L) : 4 * Real.cosh d < Real.exp (R / 2) := by
  have h1 : Real.cosh d ≤ Real.exp L := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.2 hd, Real.exp_le_exp.2 (show -d ≤ L by linarith)]
  have h2 : Real.exp 10 * Real.exp L ≤ Real.exp (R / 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [h.le_R, h.nonneg_L])
  have h3 : 10 + 1 ≤ Real.exp (10 : ℝ) := Real.add_one_le_exp _
  nlinarith [Real.exp_pos L]

theorem one_le_stepConst {C₀ L : ℝ} (hC : 0 ≤ C₀) (hL : 0 ≤ L) : 1 ≤ stepConst C₀ L := by
  have h1 : 1 ≤ Real.exp L ^ 2 := one_le_pow₀ (Real.one_le_exp hL)
  have h2 : 1 ≤ (1 + C₀) * (1 + L) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have h3 := one_le_mul_of_one_le_of_one_le h2 h1
  unfold stepConst
  linarith

theorem wordConst_pos {C₀ L : ℝ} (hC : 0 ≤ C₀) (hL : 0 ≤ L) : 0 < wordConst C₀ L := by
  have := one_le_stepConst hC hL
  unfold wordConst
  positivity

/-- At one crossing: the seam looks short at both positions. -/
theorem crossing_bounds {R L u v : ℝ}
    (hd : dist (axisPoint u) (seamMove R • axisPoint v) ≤ L) :
    Real.sinh (halfSeam R) * Real.cosh u ≤
        dist (axisPoint u) (seamMove R • axisPoint v) * Real.exp L ∧
      Real.sinh (halfSeam R) * Real.cosh v ≤
        dist (axisPoint u) (seamMove R • axisPoint v) * Real.exp L := by
  have hsymm : dist (axisPoint v) (seamMove R • axisPoint u) =
      dist (axisPoint u) (seamMove R • axisPoint v) := by
    rw [← dist_smul (seamMove R), ← mul_smul, seamMove_mul_seamMove, neg_smul_eq, one_smul,
      dist_comm]
  constructor
  · exact (sinh_mul_cosh_le R u v).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hd) dist_nonneg)
  · have := (sinh_mul_cosh_le R v u).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hsymm.le.trans hd)) dist_nonneg)
    rwa [hsymm] at this

/-- The bracket of the error along a word. -/
def budget (R L d u : ℝ) : ℝ :=
  (41 * Real.exp L + 1) * d - u / R + 10 - 20 * (Real.sinh (halfSeam R) * Real.cosh u)

/-- Errors of two factors add along a product when the first stretches by little. -/
theorem norm_mul_sub_mul_le {T' T Y' Y : Matrix (Fin 2) (Fin 2) ℂ} {a b k G X B Bt : ℝ}
    (key : ‖T' - T‖ ≤ G * X) (hY : ‖Y'‖ ≤ k)
    (hT : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, ‖T * M‖ ≤ Real.exp a * ‖M‖)
    (hrest : ‖Y' - Y‖ ≤ Real.exp b * (k * G * B)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hG : 0 ≤ G)
    (hX0 : 0 ≤ X) (hbud : X + B ≤ Bt) :
    ‖T' * Y' - T * Y‖ ≤ Real.exp (a + b) * (k * G * Bt) := by
  have hk : 0 ≤ k := (norm_nonneg _).trans hY
  have h1 := (norm_mul_le (T' - T) Y').trans (mul_le_mul key hY (norm_nonneg _) (by positivity))
  have h2 := (hT (Y' - Y)).trans (mul_le_mul_of_nonneg_left hrest (Real.exp_pos a).le)
  have h3 := le_mul_of_one_le_left (by positivity : 0 ≤ k * G * X)
    (Real.one_le_exp (add_nonneg ha hb))
  have h4 : Real.exp (a + b) * (k * G * (X + B)) ≤ Real.exp (a + b) * (k * G * Bt) := by gcongr
  rw [show T' * Y' - T * Y = (T' - T) * Y' + T * (Y' - Y) by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  rw [← mul_assoc (Real.exp a), ← Real.exp_add] at h2
  linarith

/-- The step of the model across a short segment stretches by little. -/
theorem norm_stepModel_mul_le {R L u u' d : ℝ} {n : ℤ} (hR : 2 ≤ R) (hdL : d ≤ L)
    (he : |u' - u - n * R - 1| ≤ d)
    (hu : Real.sinh (halfSeam R) * Real.cosh u ≤ d * Real.exp L) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖(complexify (realTranslation (-u) * stepMove R (n, true) * realTranslation u') :
        Matrix (Fin 2) (Fin 2) ℂ) * M‖ ≤ Real.exp (9 * Real.exp L ^ 2 * d) * ‖M‖ := by
  have hd : 0 ≤ d := (abs_nonneg _).trans he
  have hEL := Real.exp_pos L
  set e : ℝ := u' - u - n * R - 1 with hedef
  set P : Matrix (Fin 2) (Fin 2) ℂ := ((axisShift (-(u : ℂ)) *
    seamShift ((2 * halfSeam R : ℝ) : ℂ) * axisShift u : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
    with hP
  set A : Matrix (Fin 2) (Fin 2) ℂ := ((axisShift (e : ℂ) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
    with hA
  have hTe : (complexify (realTranslation (-u) * stepMove R (n, true) * realTranslation u') :
      Matrix (Fin 2) (Fin 2) ℂ) * M = -(P * A * M) := by
    rw [conj_stepMove, hP, hA]
    simp only [if_true, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg,
      mul_neg, mul_one, neg_mul, hedef]
  have h1 : ‖P - 1‖ ≤ 4 * (Real.sinh (halfSeam R) * Real.cosh u) :=
    norm_conj_seam_sub_one_le hR u
  have h2 : ‖A - 1‖ ≤ |e| * Real.exp L := norm_axisShift_sub_one_le (he.trans hdL)
  have hA' : ‖A‖ ≤ 2 * Real.exp L := by
    have := size_conj_le (g := realTranslation e) (u := 0) (b := 0) (L := L) (by
      rw [realTranslation_smul_axisPoint, add_zero, dist_axisPoint, zero_sub, abs_neg]
      exact he.trans hdL)
    rwa [neg_zero, NearlyFuchsian.realTranslation_zero, one_mul, mul_one,
      ← NearlyFuchsian.size_complexify, NearlyFuchsian.complexify_realTranslation] at this
  have h4 : ‖(P - 1) * A + (A - 1)‖ ≤ 9 * Real.exp L ^ 2 * d := by
    refine (norm_add_le _ _).trans ?_
    have h5 := (norm_mul_le _ _).trans (mul_le_mul h1 hA' (norm_nonneg _)
      (le_trans (norm_nonneg _) h1))
    have h6 := h2.trans (mul_le_mul_of_nonneg_right he hEL.le)
    have h8 := mul_le_mul_of_nonneg_right hu hEL.le
    have h9 : d * Real.exp L ≤ d * Real.exp L * Real.exp L :=
      le_mul_of_one_le_right (mul_nonneg hd hEL.le) (Real.one_le_exp (hd.trans hdL))
    linarith [add_le_add h5 h6]
  rw [hTe, norm_neg, show P * A * M = M + ((P - 1) * A + (A - 1)) * M by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  have h3 := (norm_mul_le ((P - 1) * A + (A - 1)) M).trans
    (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
  have h7 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (9 * Real.exp L ^ 2 * d))
    (norm_nonneg M)
  linarith

/-- The bookkeeping at the first crossing of a short segment. -/
theorem IsComparable.exists_crossing_data (h : S.IsComparable R ε C₀ L) {n : ℤ} {q : ℤ × Bool}
    {t : List (ℤ × Bool)} (hl : IsReducedWord ((n, true) :: q :: t)) {u b : ℝ}
    (hd : dist (axisPoint u) (wordMove R ((n, true) :: q :: t) • axisPoint b) ≤ L) :
    ∃ u' d1 d2, dist (axisPoint u') (wordMove R (q :: t) • axisPoint b) = d2 ∧
      d1 + d2 = dist (axisPoint u) (wordMove R ((n, true) :: q :: t) • axisPoint b) ∧
      0 ≤ d1 ∧ 0 ≤ d2 ∧ d1 ≤ L ∧ d2 ≤ L ∧ |u' - u - n * R - 1| ≤ d1 ∧
      Real.sinh (halfSeam R) * Real.cosh u ≤ d1 * Real.exp L ∧
      |(n : ℝ)| * ε + ε / R ≤ 1 ∧ 0 ≤ budget R L d2 u' ∧
      budget R L d2 u' ≤ (41 * Real.exp L + 1) * L + 11 ∧
      Real.sinh (halfSeam R) * Real.cosh u + |(n : ℝ)| + 1 / R + budget R L d2 u' ≤
        budget R L (d1 + d2) u := by
  have hR := h.R_pos
  have hR20 : 20 ≤ R := by linarith [h.le_R, h.nonneg_L]
  have hε := h.nonneg_ε
  have hEL := Real.exp_pos L
  obtain ⟨v, hv⟩ := hl.exists_crossing hR20 (h.four_mul_cosh_lt dist_nonneg hd)
  obtain ⟨u', hu'⟩ : ∃ u', u' = n * R + 1 - v := ⟨_, rfl⟩
  have hpt : stepMove R (n, true) • axisPoint u' = seamMove R • axisPoint v := by
    simp [stepMove, sideMove, gluingMove, mul_smul, realTranslation_smul_axisPoint,
      turn_smul_axisPoint, hu']
    ring_nf
  set d1 := dist (axisPoint u) (seamMove R • axisPoint v)
  have hd2 : dist (seamMove R • axisPoint v) (wordMove R ((n, true) :: q :: t) • axisPoint b) =
      dist (axisPoint u') (wordMove R (q :: t) • axisPoint b) := by
    rw [← hpt, show wordMove R ((n, true) :: q :: t) =
      stepMove R (n, true) * wordMove R (q :: t) from rfl, mul_smul, dist_smul]
  rw [hd2] at hv
  have hd10 : 0 ≤ d1 := dist_nonneg
  have hd20 := dist_nonneg (x := axisPoint u') (y := wordMove R (q :: t) • axisPoint b)
  set d2 := dist (axisPoint u') (wordMove R (q :: t) • axisPoint b) with hd2def
  rw [← hv] at hd ⊢
  have hd1L : d1 ≤ L := by linarith
  have hd2L : d2 ≤ L := by linarith
  obtain ⟨hu, hv'⟩ := crossing_bounds hd1L
  have hadd := abs_add_le_dist_cross R u v
  have hu1 := abs_le_of_sinh_mul_cosh_le hR h.nonneg_L
    (hu.trans (mul_le_mul_of_nonneg_right hd1L hEL.le))
  have hv1 := abs_le_of_sinh_mul_cosh_le hR h.nonneg_L
    (hv'.trans (mul_le_mul_of_nonneg_right hd1L hEL.le))
  have hu'1 : |u'| ≤ R / 2 + 2 * L + 1 := by
    obtain ⟨v', hv''⟩ := hl.tail.exists_crossing hR20 (u := u') (b := b)
      (h.four_mul_cosh_lt hd20 hd2L)
    have hle : dist (axisPoint u') (seamMove R • axisPoint v') ≤ L := by
      linarith [dist_nonneg (x := seamMove R • axisPoint v')
        (y := wordMove R (q :: t) • axisPoint b)]
    exact abs_le_of_sinh_mul_cosh_le hR h.nonneg_L
      ((crossing_bounds hle).1.trans (mul_le_mul_of_nonneg_right hle hEL.le))
  set S0 := Real.sinh (halfSeam R)
  have hS0 : 0 ≤ S0 := (sinh_halfSeam_pos hR).le
  have hcv := mul_nonneg hS0 (Real.cosh_pos v).le
  have hcu' := mul_nonneg hS0 (Real.cosh_pos u').le
  have hn1 : |(n : ℝ)| ≤ 1 := by
    have : |(n : ℝ) * R| ≤ |v| + |u'| + 1 := by
      rw [abs_le]
      constructor <;>
        linarith [le_abs_self v, neg_abs_le v, le_abs_self u', neg_abs_le u']
    rw [abs_mul, abs_of_pos hR] at this
    have h2 : |(n : ℝ)| < 2 := by
      refine lt_of_mul_lt_mul_right (lt_of_le_of_lt this ?_) hR.le
      linarith [h.le_R, h.nonneg_L]
    have : |n| < 2 := by exact_mod_cast h2
    exact_mod_cast (show |n| ≤ 1 by omega)
  have hncost : |(n : ℝ)| ≤ 10 * (S0 * Real.cosh v + S0 * Real.cosh u') := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Int.cast_zero, abs_zero]; positivity
    · refine hn1.trans (one_le_mul_sinh_mul_cosh_add hR ?_)
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h1 : R ≤ |(n : ℝ) * R| := by
        rw [abs_mul, abs_of_pos hR]; exact le_mul_of_one_le_left hR.le this
      rcases le_abs'.1 h1 with h2 | h2 <;>
        linarith [le_abs_self v, neg_abs_le v, le_abs_self u', neg_abs_le u']
  have hiR : 1 / R ≤ (u' - u) / R + |(n : ℝ)| + d1 := by
    have hθ := abs_le.1 hadd
    have : (1 : ℝ) ≤ u' - u + |(n : ℝ)| * R + d1 := by
      nlinarith [neg_abs_le (n : ℝ), le_abs_self (n : ℝ), hθ.1, hθ.2]
    have h' : 1 / R ≤ (u' - u + |(n : ℝ)| * R + d1) / R := div_le_div_of_nonneg_right this hR.le
    refine h'.trans ?_
    rw [add_div, add_div, mul_div_assoc, div_self hR.ne', mul_one]
    linarith [div_le_self hd10 (by linarith : (1 : ℝ) ≤ R)]
  have hsmall : |(n : ℝ)| * ε + ε / R ≤ 1 := by
    have h1 : ε / R ≤ ε := div_le_self hε (by linarith)
    have := mul_le_mul_of_nonneg_right hn1 hε
    nlinarith [h.small, mul_nonneg (wordConst_pos h.nonneg_C₀ h.nonneg_L).le hε]
  have hB2 : 0 ≤ budget R L d2 u' := by
    obtain ⟨v', hv''⟩ := hl.tail.exists_crossing hR20 (u := u') (b := b)
      (h.four_mul_cosh_lt hd20 hd2L)
    have hle : dist (axisPoint u') (seamMove R • axisPoint v') ≤ d2 := by
      rw [hd2def, ← hv'']; linarith [dist_nonneg (x := seamMove R • axisPoint v')
        (y := wordMove R (q :: t) • axisPoint b)]
    have h1 := (crossing_bounds (hle.trans hd2L)).1.trans
      (mul_le_mul_of_nonneg_right hle hEL.le)
    have : u' / R ≤ 1 := by
      rw [div_le_one hR]; linarith [le_abs_self u', h.le_R, h.nonneg_L]
    have := mul_nonneg hEL.le hd20
    unfold budget
    linarith
  have hB2le : budget R L d2 u' ≤ (41 * Real.exp L + 1) * L + 11 := by
    have : -(u' / R) ≤ 1 := by
      rw [neg_le, le_div_iff₀ hR]
      linarith [neg_abs_le u', h.le_R, h.nonneg_L]
    have := mul_le_mul_of_nonneg_left hd2L (by positivity : 0 ≤ 41 * Real.exp L + 1)
    unfold budget
    linarith
  have hbud : S0 * Real.cosh u + |(n : ℝ)| + 1 / R + budget R L d2 u' ≤ budget R L (d1 + d2) u := by
    have e : (u' - u) / R = u' / R - u / R := sub_div _ _ _
    unfold budget
    linarith
  exact ⟨u', d1, d2, hd2def.symm, rfl, hd10, hd20, hd1L, hd2L,
    by rw [hu', show n * R + 1 - v - u - n * R - 1 = -(u + v) by ring, abs_neg]; exact hadd,
    hu, hsmall, hB2, hB2le, hbud⟩

/-- One more step along a word. -/
theorem IsComparable.norm_mul_sub_le (h : S.IsComparable R ε C₀ L)
    {T' T Y' Y : Matrix (Fin 2) (Fin 2) ℂ} {d1 d2 X B Bt : ℝ}
    (key : ‖T' - T‖ ≤ 32 * (1 + C₀) * (1 + L) * Real.exp L ^ 2 * ε * X)
    (hrest : ‖Y' - Y‖ ≤ Real.exp (9 * Real.exp L ^ 2 * d2) *
      ((2 * Real.exp L + 1) * stepConst C₀ L * ε * B))
    (hY : ‖Y‖ ≤ 2 * Real.exp L)
    (hT : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, ‖T * M‖ ≤ Real.exp (9 * Real.exp L ^ 2 * d1) * ‖M‖)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd2L : d2 ≤ L) (hB : 0 ≤ B)
    (hBle : B ≤ (41 * Real.exp L + 1) * L + 11) (hbud : X + B ≤ Bt) (hX : 0 ≤ X) :
    ‖T' * Y' - T * Y‖ ≤ Real.exp (9 * Real.exp L ^ 2 * (d1 + d2)) *
      ((2 * Real.exp L + 1) * stepConst C₀ L * ε * Bt) := by
  have hS := one_le_stepConst h.nonneg_C₀ h.nonneg_L
  have hG : 0 ≤ stepConst C₀ L * ε := mul_nonneg (by linarith) h.nonneg_ε
  have hk : 0 ≤ (2 * Real.exp L + 1) * stepConst C₀ L * ε := by
    rw [mul_assoc]; positivity
  have hw : ‖Y' - Y‖ ≤ 1 := by
    refine hrest.trans (le_trans ?_ (show wordConst C₀ L * ε ≤ 1 by
      nlinarith [h.small, h.nonneg_ε]))
    rw [wordConst, show Real.exp (9 * Real.exp L ^ 2 * L) * ((2 * Real.exp L + 1) * stepConst C₀ L *
      ((41 * Real.exp L + 1) * L + 11)) * ε = Real.exp (9 * Real.exp L ^ 2 * L) *
      ((2 * Real.exp L + 1) * stepConst C₀ L * ε * ((41 * Real.exp L + 1) * L + 11)) by ring]
    exact mul_le_mul (Real.exp_le_exp.2 (by gcongr)) (mul_le_mul_of_nonneg_left hBle hk)
      (mul_nonneg hk hB) (Real.exp_pos _).le
  have hY' : ‖Y'‖ ≤ 2 * Real.exp L + 1 :=
    (norm_le_norm_add_norm_sub' Y' Y).trans (add_le_add hY hw)
  rw [mul_assoc _ (stepConst C₀ L) ε] at hrest ⊢
  rw [mul_add]
  exact norm_mul_sub_mul_le (key.trans_eq (by rw [stepConst])) hY' hT hrest
    (by positivity) (by positivity) hG hX hbud

/-- Along a reduced word reached by a short segment the frames follow the model. -/
theorem IsComparable.norm_word_sub_le (h : S.IsComparable R ε C₀ L) :
    ∀ (p : ℤ × Bool) (l : List (ℤ × Bool)), IsReducedWord (p :: l) → ∀ (x : S.Foot) (u b : ℝ),
      |b| ≤ R + 1 → dist (axisPoint u) (wordMove R (p :: l) • axisPoint b) ≤ L →
      ‖((axisShift (-(u : ℂ)) * S.wordComplex R x (p :: l) * axisShift b : SL(2, ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) -
        complexify (realTranslation (-u) * wordMove R (p :: l) * realTranslation b)‖ ≤
      Real.exp (9 * Real.exp L ^ 2 * dist (axisPoint u) (wordMove R (p :: l) • axisPoint b)) *
        ((2 * Real.exp L + 1) * stepConst C₀ L * ε *
          budget R L (dist (axisPoint u) (wordMove R (p :: l) • axisPoint b)) u) := by
  intro p l
  induction l generalizing p with
  | nil =>
    intro hl x u b hb hd
    obtain ⟨n, a⟩ := p
    have hR := h.R_pos
    have hR20 : 20 ≤ R := by linarith [h.le_R, h.nonneg_L]
    have hε := h.nonneg_ε
    obtain ⟨v, hv⟩ : ∃ v, v = if a then n * R + 1 - b else n * R + b := ⟨_, rfl⟩
    have hpt : wordMove R [(n, a)] • axisPoint b = seamMove R • axisPoint v := by
      subst hv
      cases a <;>
        simp [wordMove, stepMove, sideMove, gluingMove, mul_smul, realTranslation_smul_axisPoint,
          turn_smul_axisPoint] <;> ring_nf
    rw [hpt] at hd ⊢
    obtain ⟨hu, hv'⟩ := crossing_bounds hd
    have hadd := abs_add_le_dist_cross R u v
    set d := dist (axisPoint u) (seamMove R • axisPoint v)
    have hd0 : 0 ≤ d := dist_nonneg
    have hEL := Real.exp_pos L
    have hu1 := abs_le_of_sinh_mul_cosh_le hR h.nonneg_L
      (hu.trans (mul_le_mul_of_nonneg_right hd hEL.le))
    have hv1 := abs_le_of_sinh_mul_cosh_le hR h.nonneg_L
      (hv'.trans (mul_le_mul_of_nonneg_right hd hEL.le))
    have hn : |(n : ℝ)| * R < 3 * R := by
      have : |(n : ℝ) * R| ≤ |v| + |b| + 1 := by
        have hb1 := le_abs_self b
        have hb2 := neg_abs_le b
        have hv2 := le_abs_self v
        have hv3 := neg_abs_le v
        rw [abs_le]
        subst hv
        cases a <;>
          simp only [Bool.false_eq_true, if_false, if_true] at hv2 hv3 ⊢ <;>
          constructor <;> linarith
      rw [abs_mul, abs_of_pos hR] at this
      linarith [h.le_R, h.nonneg_L]
    have hn2 : |(n : ℝ)| ≤ 2 := by
      have h3 : |(n : ℝ)| < 3 := lt_of_mul_lt_mul_right hn hR.le
      have : |n| < 3 := by exact_mod_cast h3
      exact_mod_cast (show |n| ≤ 2 by omega)
    have hiR : 1 / R ≤ 1 := by rw [div_le_one hR]; linarith
    have hsmall : |(n : ℝ)| * ε + ε / R ≤ 1 := by
      have h1 : ε / R ≤ ε := div_le_self hε (by linarith)
      have := mul_le_mul_of_nonneg_right hn2 hε
      have hs := h.small
      rw [add_mul] at hs
      linarith [mul_nonneg (wordConst_pos h.nonneg_C₀ h.nonneg_L).le hε]
    have he : |if a then b - u - n * R - 1 else -u - n * R - b| ≤ L := by
      refine le_trans ?_ (hadd.trans hd)
      subst hv
      rw [← abs_neg (u + _)]
      cases a <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        exact le_of_eq (congrArg _ (by ring))
    have key := S.norm_step_sub_le (u' := b) (by linarith) hε h.nonneg_C₀ h.isGood h.seamsWithin
      x n a he (hu.trans (mul_le_mul_of_nonneg_right hd hEL.le)) hsmall
    simp only [wordComplex, wordMove, mul_one]
    refine key.trans ?_
    have hB : Real.sinh (halfSeam R) * Real.cosh u + |(n : ℝ)| + 1 / R ≤ budget R L d u := by
      have : u / R ≤ 1 := by
        rw [div_le_one hR]; linarith [le_abs_self u, h.le_R, h.nonneg_L]
      have := mul_nonneg hEL.le hd0
      unfold budget
      linarith
    have h0 : 0 ≤ Real.sinh (halfSeam R) * Real.cosh u + |(n : ℝ)| + 1 / R := by
      have := mul_nonneg (sinh_halfSeam_pos hR).le (Real.cosh_pos u).le
      positivity
    have hG : 0 ≤ stepConst C₀ L * ε :=
      mul_nonneg (by linarith [one_le_stepConst h.nonneg_C₀ h.nonneg_L]) hε
    have h1 : 1 ≤ Real.exp (9 * Real.exp L ^ 2 * d) := Real.one_le_exp (by positivity)
    calc _ = stepConst C₀ L * ε * (Real.sinh (halfSeam R) * Real.cosh u + |(n : ℝ)| + 1 / R) := by
          rw [stepConst]
      _ ≤ stepConst C₀ L * ε * budget R L d u := mul_le_mul_of_nonneg_left hB hG
      _ ≤ (2 * Real.exp L + 1) * (stepConst C₀ L * ε * budget R L d u) :=
          le_mul_of_one_le_left (mul_nonneg hG (h0.trans hB)) (by linarith)
      _ = (2 * Real.exp L + 1) * stepConst C₀ L * ε * budget R L d u := by ring
      _ ≤ _ := le_mul_of_one_le_left (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
          (by linarith [one_le_stepConst h.nonneg_C₀ h.nonneg_L])) hε) (h0.trans hB)) h1
  | cons q t ih =>
    intro hl x u b hb hd
    obtain ⟨n, a⟩ := p
    obtain rfl : a = true := hl.gluing_of_dist_le (by linarith [h.le_R, h.nonneg_L])
      (h.four_mul_cosh_lt dist_nonneg hd)
    obtain ⟨u', d1, d2, hd2, hsum, hd10, hd20, hd1L, hd2L, he, hu, hsmall, hB2, hB2le, hbud⟩ :=
      h.exists_crossing_data hl hd
    have hR20 : 20 ≤ R := by linarith [h.le_R, h.nonneg_L]
    have hE := Real.exp_pos L
    have key := S.norm_step_sub_le (u' := u') (by linarith) h.nonneg_ε h.nonneg_C₀ h.isGood
      h.seamsWithin x n true (by simpa using he.trans hd1L)
      (hu.trans (mul_le_mul_of_nonneg_right hd1L hE.le)) hsmall
    set y := (S.stepElement R (n, true)).next x
    have hrest := ih q hl.tail y u' b hb (hd2.le.trans hd2L)
    rw [hd2] at hrest
    set T' : SL(2, ℂ) := axisShift (-(u : ℂ)) * S.stepChange x (n, true) * axisShift u'
    set T := realTranslation (-u) * stepMove R (n, true) * realTranslation u'
    set Y' : SL(2, ℂ) := axisShift (-(u' : ℂ)) * S.wordComplex R y (q :: t) * axisShift b
    set Y := realTranslation (-u') * wordMove R (q :: t) * realTranslation b
    have eT : axisShift (-(u : ℂ)) * S.wordComplex R x ((n, true) :: q :: t) * axisShift b =
        T' * Y' := by
      show axisShift (-(u : ℂ)) * (S.stepChange x (n, true) * S.wordComplex R y (q :: t)) *
        axisShift b = _
      have e : axisShift (u' : ℂ) * axisShift (-(u' : ℂ)) = 1 := by
        rw [← axisShift_add, add_neg_cancel, axisShift_zero]
      calc _ = axisShift (-(u : ℂ)) * S.stepChange x (n, true) *
            (axisShift (u' : ℂ) * axisShift (-(u' : ℂ))) *
            S.wordComplex R y (q :: t) * axisShift b := by rw [e]; simp [mul_assoc]
        _ = _ := by simp only [T', Y', mul_assoc]
    have eY : realTranslation (-u) * wordMove R ((n, true) :: q :: t) * realTranslation b =
        T * Y := by
      show realTranslation (-u) * (stepMove R (n, true) * wordMove R (q :: t)) *
        realTranslation b = _
      have e : realTranslation u' * realTranslation (-u') = 1 := by
        rw [← NearlyFuchsian.realTranslation_add, add_neg_cancel,
          NearlyFuchsian.realTranslation_zero]
      calc _ = realTranslation (-u) * stepMove R (n, true) *
            (realTranslation u' * realTranslation (-u')) *
            wordMove R (q :: t) * realTranslation b := by rw [e]; simp [mul_assoc]
        _ = _ := by simp only [T, Y, mul_assoc]
    rw [← hsum]
    rw [eT, eY, map_mul, SpecialLinearGroup.coe_mul T' Y',
      SpecialLinearGroup.coe_mul (complexify T) (complexify Y)]
    exact h.norm_mul_sub_le key hrest (by
      show size (complexify Y) ≤ _
      rw [NearlyFuchsian.size_complexify]; exact size_conj_le (hd2.le.trans hd2L))
      (norm_stepModel_mul_le (by linarith) hd1L he hu) hd10 hd20 hd2L hB2 hB2le hbud
      (add_nonneg (add_nonneg (mul_nonneg (sinh_halfSeam_pos (by linarith)).le
        (Real.cosh_pos u).le) (abs_nonneg _)) (one_div_nonneg.2 (by linarith)))

/-- Beyond the head, the frames of a reduced word follow the model, and the head winds at most
twice. -/
theorem IsComparable.word_near (h : S.IsComparable R ε C₀ L) {l : List (ℤ × Bool)}
    (hl : IsReducedWord l) (x : S.Foot) {u b : ℝ} (hb : |b| ≤ R + 1)
    (hd : dist (axisPoint u) (wordMove R l • axisPoint b) ≤ L) :
    ‖((axisShift (-(u : ℂ)) * S.wordComplex R x l * axisShift b : SL(2, ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) -
      complexify (realTranslation (-u) * wordMove R l * realTranslation b)‖ ≤ wordConst C₀ L * ε ∧
      |u| ≤ R + 2 * L + 1 := by
  have hR20 : 20 ≤ R := by linarith [h.le_R, h.nonneg_L]
  have hW := mul_nonneg (wordConst_pos h.nonneg_C₀ h.nonneg_L).le h.nonneg_ε
  cases l with
  | nil =>
    refine ⟨?_, ?_⟩
    · rw [wordComplex, wordMove, mul_one, mul_one, ← axisShift_add,
        ← NearlyFuchsian.realTranslation_add, NearlyFuchsian.complexify_realTranslation]
      push_cast
      rw [sub_self, norm_zero]
      exact hW
    · rw [wordMove, one_smul, dist_axisPoint] at hd
      have := abs_sub_abs_le_abs_sub u b
      linarith [h.nonneg_L]
  | cons p t =>
    obtain ⟨v, hv⟩ := hl.exists_crossing hR20 (h.four_mul_cosh_lt dist_nonneg hd)
    have hle : dist (axisPoint u) (seamMove R • axisPoint v) ≤ L := by
      linarith [dist_nonneg (x := seamMove R • axisPoint v) (y := wordMove R (p :: t) • axisPoint b)]
    have hu := abs_le_of_sinh_mul_cosh_le h.R_pos h.nonneg_L ((crossing_bounds hle).1.trans
      (mul_le_mul_of_nonneg_right hle (Real.exp_pos L).le))
    refine ⟨(h.norm_word_sub_le p t hl x u b hb hd).trans ?_, by linarith⟩
    set d := dist (axisPoint u) (wordMove R (p :: t) • axisPoint b)
    have hd0 : 0 ≤ d := dist_nonneg
    have hB : budget R L d u ≤ (41 * Real.exp L + 1) * L + 11 := by
      have : -(u / R) ≤ 1 := by
        rw [neg_le, le_div_iff₀ h.R_pos]
        linarith [neg_abs_le u, h.le_R, h.nonneg_L]
      have := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 41 * Real.exp L + 1)
      have := mul_nonneg (sinh_halfSeam_pos h.R_pos).le (Real.cosh_pos u).le
      unfold budget
      linarith
    have hS := one_le_stepConst h.nonneg_C₀ h.nonneg_L
    have hk : 0 ≤ (2 * Real.exp L + 1) * stepConst C₀ L * ε :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) h.nonneg_ε
    have hK : 0 ≤ (41 * Real.exp L + 1) * L + 11 := by
      have := h.nonneg_L
      positivity
    calc _ ≤ Real.exp (9 * Real.exp L ^ 2 * d) *
          ((2 * Real.exp L + 1) * stepConst C₀ L * ε * ((41 * Real.exp L + 1) * L + 11)) := by
          gcongr
      _ ≤ Real.exp (9 * Real.exp L ^ 2 * L) *
          ((2 * Real.exp L + 1) * stepConst C₀ L * ε * ((41 * Real.exp L + 1) * L + 11)) := by
          gcongr
      _ = _ := by rw [wordConst]; ring

/-- The constant of the local comparison. -/
def nearConst (C₀ L : ℝ) : ℝ :=
  12 * (2 * Real.exp L + 1) + 2 * wordConst C₀ L + 5

/-- The position from which the head of a normal form reaches `a`. -/
def headPosition (R : ℝ) (m : ℤ) (s : Bool) (a : ℝ) : ℝ :=
  if s then m * R + 1 - a else a - m * R

/-- The head of a normal form moves its position to `a`, and winds by at most both positions. -/
theorem headPosition_spec (R : ℝ) (m : ℤ) (s : Bool) (a : ℝ) :
    realTranslation (m * R) • sideMove s • axisPoint (headPosition R m s a) = axisPoint a ∧
      |(m : ℝ) * R| ≤ |headPosition R m s a| + |a| + 1 := by
  have e : ∀ u v w : ℝ, (m : ℝ) * R = u + v + w → |w| ≤ 1 → |(m : ℝ) * R| ≤ |u| + |v| + 1 :=
    fun u v w h hw => h ▸ (abs_add_three _ _ _).trans (by linarith)
  cases s
  · exact ⟨by simp [headPosition, sideMove, realTranslation_smul_axisPoint],
      by rw [← abs_neg (headPosition R m false a)]; exact e _ _ 0 (by simp [headPosition]) (by simp)⟩
  · exact ⟨by simp [headPosition, sideMove, gluingMove, mul_smul, realTranslation_smul_axisPoint,
      turn_smul_axisPoint]; ring_nf, e _ _ (-1) (by simp [headPosition]) (by simp)⟩

/-- The head of a normal form follows the model. -/
theorem IsComparable.norm_head_sub_le (h : S.IsComparable R ε C₀ L) (x : S.Foot) {m : ℤ}
    (hm : |(m : ℝ)| ≤ 2) (a : ℝ) (s : Bool) :
    ‖((axisShift (-(a : ℂ)) * (axisShift (m * S.halfLength x.1) * S.sideChange x s) *
        axisShift (headPosition R m s a : ℂ) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) -
      complexify (realTranslation (-a) * (realTranslation (m * R) * sideMove s) *
        realTranslation (headPosition R m s a))‖ ≤ 12 * ε ∧
    ‖(complexify (realTranslation (-a) * (realTranslation (m * R) * sideMove s) *
        realTranslation (headPosition R m s a)) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 := by
  have hε := h.nonneg_ε
  have hz : ∀ c : ℂ, ‖c‖ ≤ 3 * ε →
      ‖(axisShift c : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 6 * ε := by
    intro c hc
    have := norm_axisShift_sub_le (z := c) (w := 0) (by
      rw [sub_zero]; linarith [h.small, mul_nonneg (wordConst_pos h.nonneg_C₀ h.nonneg_L).le hε])
    simp only [sub_zero, Complex.zero_re, abs_zero, Real.exp_zero, mul_one, axisShift_zero,
      SpecialLinearGroup.coe_one] at this
    linarith
  have hl := h.isGood.norm_halfLength_sub_le x.1
  have hn : ‖(m : ℂ) * (S.halfLength x.1 - R)‖ ≤ 2 * ε := by
    rw [norm_mul, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hm hl (norm_nonneg _) (by norm_num)
  cases s with
  | false =>
    simp only [headPosition, Bool.false_eq_true, if_false]
    refine ⟨?_, ?_⟩
    all_goals
      rw [show realTranslation (-a) * (realTranslation (m * R) * sideMove false) *
          realTranslation (a - m * R) = 1 by
        rw [sideMove, mul_one, ← NearlyFuchsian.realTranslation_add,
          ← NearlyFuchsian.realTranslation_add, ← NearlyFuchsian.realTranslation_zero]
        congr 1; ring, map_one]
    · rw [show axisShift (-(a : ℂ)) * (axisShift (m * S.halfLength x.1) * S.sideChange x false) *
          axisShift ((a - m * R : ℝ) : ℂ) = axisShift ((m : ℂ) * (S.halfLength x.1 - R)) by
        rw [sideChange, mul_one, ← axisShift_add, ← axisShift_add]
        congr 1; push_cast; ring]
      rw [SpecialLinearGroup.coe_one]
      linarith [hz _ (hn.trans (by linarith))]
    · show size (1 : SL(2, ℂ)) ≤ 2
      exact NearlyFuchsian.size_one_le.trans (by norm_num)
  | true =>
    simp only [headPosition, if_true]
    refine ⟨?_, ?_⟩
    all_goals
      rw [show realTranslation (-a) * (realTranslation (m * R) * sideMove true) *
          realTranslation (m * R + 1 - a) = turn by
        rw [sideMove, gluingMove, ← mul_assoc (realTranslation (m * R)),
          ← NearlyFuchsian.realTranslation_add, ← mul_assoc (realTranslation (-a)),
          ← NearlyFuchsian.realTranslation_add, mul_assoc, turn_mul_realTranslation, ← mul_assoc,
          ← NearlyFuchsian.realTranslation_add,
          show -a + (m * R + 1) + -(m * R + 1 - a) = 0 by ring,
          NearlyFuchsian.realTranslation_zero, one_mul], complexify_turn]
    · rw [show axisShift (-(a : ℂ)) * (axisShift (m * S.halfLength x.1) * S.sideChange x true) *
          axisShift ((m * R + 1 - a : ℝ) : ℂ) = axisShift ((m : ℂ) * (S.halfLength x.1 - R) +
            (S.shear x.1 - 1)) * Hyperbolic.GoodPants.flip by
        rw [sideChange, pairChange, ← mul_assoc (axisShift _) (axisShift (S.shear x.1)),
          ← axisShift_add, ← mul_assoc (axisShift (-(a : ℂ))), ← axisShift_add, mul_assoc,
          flip_mul_axisShift, ← mul_assoc, ← axisShift_add]
        congr 2; push_cast; ring]
      have hs : ‖S.shear x.1 - 1‖ ≤ ε := (h.isGood.norm_shear_sub_one_le x.1).trans
        (div_le_self hε (by linarith [h.le_R, h.nonneg_L]))
      set c := (m : ℂ) * (S.halfLength x.1 - R) + (S.shear x.1 - 1)
      have hF : ‖(Hyperbolic.GoodPants.flip : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 := by
        refine (norm_le_sum_entries _).trans ?_
        simp [coe_flip]; norm_num
      rw [SpecialLinearGroup.coe_mul, show
        (axisShift c : Matrix (Fin 2) (Fin 2) ℂ) * (Hyperbolic.GoodPants.flip : SL(2, ℂ)).1 -
          (Hyperbolic.GoodPants.flip : SL(2, ℂ)).1 = ((axisShift c : Matrix (Fin 2) (Fin 2) ℂ) - 1) *
          (Hyperbolic.GoodPants.flip : SL(2, ℂ)).1 by noncomm_ring]
      refine (norm_mul_le _ _).trans ((mul_le_mul (hz c ((norm_add_le _ _).trans (by linarith)))
        hF (norm_nonneg _) (by linarith)).trans_eq (by ring))
    · refine (norm_le_sum_entries _).trans ?_
      simp [coe_flip]; norm_num

/-- Along a segment of bounded length the frames of good glued pants follow the model. -/
theorem signNear_of_dist_le {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) :
    ∃ C R₀ : ℝ, ∀ (Γ : Subgroup SL(2, ℂ)) (S : GluedPants Γ) (R ε : ℝ), R₀ ≤ R → 0 ≤ ε →
      C * ε ≤ 1 → S.IsGood R ε → S.SeamsWithin R (C₀ * ε * Real.sinh (halfSeam R)) →
      S.ClosesUp → ∀ δ ∈ S.modelGroup R, ∀ (x : S.Foot) (g : SL(2, ℝ)) (M : SL(2, ℂ)),
      toPSL g = δ.1 → toPSL M = δ.change x → ∀ a b : ℝ, |a| ≤ R + 1 → |b| ≤ R + 1 →
      dist (axisPoint a) (g • axisPoint b) ≤ L →
      SignNear (axisShift (-(a : ℂ)) * M * axisShift b)
        (complexify (realTranslation (-a) * g * realTranslation b)) (C * ε) := by
  refine ⟨nearConst C₀ L, 20 + 16 * L, fun Γ S R ε hR hε hsmall hgood hseam hclose δ hδ x g M hg
    hM a b ha hb hd => ?_⟩
  have hW := wordConst_pos hC₀ hL
  have hE := Real.exp_pos L
  have h : S.IsComparable R ε C₀ L := ⟨hR, hε, hC₀, hL, hgood, hseam, by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hε) hsmall
    unfold nearConst
    linarith⟩
  obtain ⟨m, s, l, hl, rfl⟩ := S.exists_reduced h.R_pos.ne' hclose hδ
  set y := (S.half R ^ m).next x
  set z := (S.sidePart s).next y
  obtain ⟨hy, hc⟩ := S.half_zpow R m x
  have hM0 : toPSL M = toPSL (axisShift (m * S.halfLength x.1) * S.sideChange x s *
      S.wordComplex R z l) := by
    rw [hM, normalForm, Moves.change_mul, Moves.change_mul, hc, sidePart_change, Moves.next_mul,
      toPSL_wordComplex, S.sideChange_congr hy]
    rfl
  have hg0 : toPSL g = toPSL (realTranslation (m * R) * sideMove s * wordMove R l) := by
    rw [hg, normalForm, Prod.fst_mul, Prod.fst_mul, half_zpow_fst, wordElement_fst]
    cases s <;> rfl
  obtain ⟨hu, hmu⟩ := headPosition_spec R m s a
  set u := headPosition R m s a with hudef
  have hd' : dist (axisPoint u) (wordMove R l • axisPoint b) ≤ L := by
    rcases toPSL_eq_iff.1 hg0 with rfl | rfl
    · rwa [← hu, mul_smul, mul_smul, dist_smul, dist_smul] at hd
    · rwa [neg_smul_eq, ← hu, mul_smul, mul_smul, dist_smul, dist_smul] at hd
  obtain ⟨hword, hu1⟩ := h.word_near hl z hb hd'
  have hm : |(m : ℝ)| ≤ 2 := by
    rw [abs_mul, abs_of_pos h.R_pos] at hmu
    have h3 : |(m : ℝ)| < 3 := lt_of_mul_lt_mul_right (lt_of_le_of_lt hmu (by linarith)) h.R_pos.le
    have : |m| < 3 := by exact_mod_cast h3
    exact_mod_cast (show |m| ≤ 2 by omega)
  obtain ⟨hhead, hH⟩ := h.norm_head_sub_le x hm a s
  rw [← hudef] at hhead hH
  set H' : SL(2, ℂ) := axisShift (-(a : ℂ)) *
    (axisShift (m * S.halfLength x.1) * S.sideChange x s) * axisShift u
  set H := realTranslation (-a) * (realTranslation (m * R) * sideMove s) * realTranslation u
  set Y' : SL(2, ℂ) := axisShift (-(u : ℂ)) * S.wordComplex R z l * axisShift b
  set Y := realTranslation (-u) * wordMove R l * realTranslation b
  have main : SignNear (H' * Y') (complexify (H * Y)) (nearConst C₀ L * ε) := by
    refine Or.inl ?_
    rw [map_mul, SpecialLinearGroup.coe_mul H' Y',
      SpecialLinearGroup.coe_mul (complexify H) (complexify Y),
      show (H' : Matrix (Fin 2) (Fin 2) ℂ) * (Y' : Matrix (Fin 2) (Fin 2) ℂ) -
        (complexify H : Matrix (Fin 2) (Fin 2) ℂ) * (complexify Y : Matrix (Fin 2) (Fin 2) ℂ) =
        ((H' : Matrix (Fin 2) (Fin 2) ℂ) - complexify H) * (Y' : Matrix (Fin 2) (Fin 2) ℂ) +
          (complexify H : Matrix (Fin 2) (Fin 2) ℂ) *
            ((Y' : Matrix (Fin 2) (Fin 2) ℂ) - complexify Y) by rw [sub_mul, mul_sub]; abel]
    have hY : ‖(Y' : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 * Real.exp L + 1 := by
      refine (norm_le_norm_add_norm_sub' _ (complexify Y : Matrix (Fin 2) (Fin 2) ℂ)).trans
        (add_le_add ?_ (hword.trans (by nlinarith [h.small])))
      show size (complexify Y) ≤ _
      rw [NearlyFuchsian.size_complexify]
      exact size_conj_le hd'
    refine (norm_add_le _ _).trans ?_
    have h1 := (norm_mul_le _ _).trans (mul_le_mul hhead hY (norm_nonneg _) (by linarith))
    have h2 := (norm_mul_le _ _).trans (mul_le_mul hH hword (norm_nonneg _) (by norm_num))
    refine (add_le_add h1 h2).trans ?_
    unfold nearConst
    linarith
  have e1 : H' * Y' = axisShift (-(a : ℂ)) * (axisShift (m * S.halfLength x.1) *
      S.sideChange x s * S.wordComplex R z l) * axisShift b := by
    simp only [H', Y', mul_assoc]
    rw [← mul_assoc (axisShift (u : ℂ)), ← axisShift_add, add_neg_cancel, axisShift_zero, one_mul]
  have e2 : H * Y = realTranslation (-a) * (realTranslation (m * R) * sideMove s * wordMove R l) *
      realTranslation b := by
    simp only [H, Y, mul_assoc]
    rw [← mul_assoc (realTranslation u), ← NearlyFuchsian.realTranslation_add, add_neg_cancel,
      NearlyFuchsian.realTranslation_zero, one_mul]
  rw [e1, e2] at main
  rcases toPSL_eq_iff.1 hM0 with rfl | rfl <;> rcases toPSL_eq_iff.1 hg0 with rfl | rfl
  · exact main
  · simpa only [mul_neg, neg_mul, NearlyFuchsian.complexify_neg] using main.neg_right
  · simpa only [mul_neg, neg_mul] using main.neg_left
  · simpa only [mul_neg, neg_mul, NearlyFuchsian.complexify_neg] using main.neg_left.neg_right

end GluedPants

end SurfaceSubgroups
