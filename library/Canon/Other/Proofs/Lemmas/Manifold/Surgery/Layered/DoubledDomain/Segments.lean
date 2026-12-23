import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Domain
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Segments from the holes to the outer circle

From each hole the segment in the direction of the domain reaches the outer circle without
meeting another hole, and the potential along it is the product of the two linear factors of the
ends and a positive rest. The two lifts of the segment bound a disc in space.

## Main definitions

* `HoledDisc.segmentEnd k`: the parameter of the far end;
* `HoledDisc.segmentDisc k`: the disc over the segment, with left inverse `segmentDiscInv k`.

## Main results

* `HoledDisc.height_segmentDisc`: the function on the disc.
-/

noncomputable section

open Set Function
open scoped ContDiff ComplexConjugate

namespace Canon

/-- A smooth function positive on a segment agrees there with a smooth positive function. -/
theorem exists_contDiff_pos_eqOn_Icc {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) {a b : ℝ} (hab : a < b)
    (hpos : ∀ x ∈ Icc a b, 0 < q x) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ (∀ x, 0 < Q x) ∧ EqOn Q q (Icc a b) := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc (a := a) (b := b)).exists_thickening_subset_open
    (isOpen_lt continuous_const hq.continuous) hpos
  let χ : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 2, (b - a) / 2 + δ / 2, by linarith, by linarith⟩
  have e1 : χ.rIn = (b - a) / 2 := rfl
  have e2 : χ.rOut = (b - a) / 2 + δ / 2 := rfl
  refine ⟨fun x => χ x * q x + (1 - χ x), (χ.contDiff.mul hq).add (contDiff_const.sub χ.contDiff),
    fun x => ?_, fun x hx => ?_⟩
  · rcases (χ.nonneg (x := x)).lt_or_eq with h | h
    · have hx : x ∈ support χ := h.ne'
      rw [χ.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hq0 : 0 < q x := hsub (Metric.mem_thickening_iff.2 ⟨max a (min b x),
        ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩, by
          rw [Real.dist_eq, abs_lt]
          rcases le_or_gt x a with h1 | h1
          · rw [min_eq_right (h1.trans hab.le), max_eq_left h1]
            constructor <;> linarith [hx.1]
          · rcases le_or_gt x b with h2 | h2
            · rw [min_eq_right h2, max_eq_right h1.le]
              constructor <;> linarith
            · rw [min_eq_left h2.le, max_eq_right hab.le]
              constructor <;> linarith [hx.2]⟩)
      exact add_pos_of_pos_of_nonneg (mul_pos h hq0) (sub_nonneg.2 χ.le_one)
    · simp [← h]
  · have h1 : χ x = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hx.1, hx.2])
    simp [h1]

namespace HoledDisc

variable {g : ℕ} (D : HoledDisc g)

/-- The direction times its conjugate is one. -/
theorem dir_mul_conj : D.dir * conj D.dir = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, D.norm_dir]
  simp

/-- The point of the line from the `k`th centre at the parameter `τ`. -/
def segmentPoint (k : Fin g) (τ : ℝ) : ℂ := D.centre k + (τ : ℂ) * D.dir

/-- The parameter along the line. -/
def segmentParam (k : Fin g) (p : ℂ) : ℝ := ((p - D.centre k) * conj D.dir).re

/-- The parameter of a point of the line. -/
@[simp] theorem segmentParam_segmentPoint (k : Fin g) (τ : ℝ) :
    D.segmentParam k (D.segmentPoint k τ) = τ := by
  simp [segmentParam, segmentPoint, mul_assoc, dir_mul_conj]

/-- Points of the line have no component across it. -/
theorem im_segmentPoint (k : Fin g) (τ : ℝ) :
    ((D.segmentPoint k τ - D.centre k) * conj D.dir).im = 0 := by
  simp [segmentPoint, mul_assoc, dir_mul_conj]

/-- The component of the centre along the direction. -/
def centreParam (k : Fin g) : ℝ := (D.centre k * conj D.dir).re

/-- The squared distance of a point of the line from the origin. -/
theorem norm_segmentPoint_sq (k : Fin g) (τ : ℝ) :
    ‖D.segmentPoint k τ‖ ^ 2 = ‖D.centre k‖ ^ 2 + 2 * D.centreParam k * τ + τ ^ 2 := by
  have h : D.dir.re * D.dir.re + D.dir.im * D.dir.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, D.norm_dir, one_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, segmentPoint, centreParam, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  linear_combination τ ^ 2 * h

/-- The square root giving the ends of the chord through the centre. -/
def halfChord (k : Fin g) : ℝ :=
  √(D.radius ^ 2 - ‖D.centre k‖ ^ 2 + D.centreParam k ^ 2)

/-- The parameter of the far end of the segment. -/
def segmentEnd (k : Fin g) : ℝ := D.halfChord k - D.centreParam k

/-- The square of the half chord. -/
theorem halfChord_sq (k : Fin g) :
    D.halfChord k ^ 2 = D.radius ^ 2 - ‖D.centre k‖ ^ 2 + D.centreParam k ^ 2 := by
  refine Real.sq_sqrt ?_
  nlinarith [D.norm_centre_add_lt k, D.holeRadius_pos k, norm_nonneg (D.centre k),
    sq_nonneg (D.centreParam k)]

/-- The hole is inside the chord. -/
theorem holeRadius_add_lt_halfChord (k : Fin g) :
    D.holeRadius k + |D.centreParam k| < D.halfChord k := by
  have hb : |D.centreParam k| ≤ ‖D.centre k‖ := (Complex.abs_re_le_norm _).trans_eq (by
    rw [norm_mul, RCLike.norm_conj, D.norm_dir, mul_one])
  have hr := D.holeRadius_pos k
  refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
  change _ < D.halfChord k ^ 2
  rw [D.halfChord_sq k, add_sq, sq_abs]
  nlinarith [D.norm_centre_add_lt k, norm_nonneg (D.centre k)]

/-- The segment is not a point. -/
theorem holeRadius_lt_segmentEnd (k : Fin g) : D.holeRadius k < D.segmentEnd k := by
  have := D.holeRadius_add_lt_halfChord k
  have := le_abs_self (D.centreParam k)
  rw [segmentEnd]
  linarith

/-- The line stays away from the other holes. -/
theorem holeRadius_lt_norm_segmentPoint_sub {k l : Fin g} (h : k ≠ l) (τ : ℝ) :
    D.holeRadius l < ‖D.segmentPoint k τ - D.centre l‖ := by
  have him : ((D.segmentPoint k τ - D.centre l) * conj D.dir).im =
      ((D.centre k - D.centre l) * conj D.dir).im := by
    rw [show D.segmentPoint k τ - D.centre l =
      (D.segmentPoint k τ - D.centre k) + (D.centre k - D.centre l) by ring, add_mul,
      Complex.add_im, D.im_segmentPoint, zero_add]
  have h1 : |((D.segmentPoint k τ - D.centre l) * conj D.dir).im| ≤
      ‖D.segmentPoint k τ - D.centre l‖ :=
    (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj, D.norm_dir, mul_one])
  rw [him] at h1
  linarith [D.spread k l h, D.holeRadius_pos k]

/-- The potential along the line, less the linear factors of the two ends of the segment. -/
def segmentRest (k : Fin g) (τ : ℝ) : ℝ :=
  (τ + D.halfChord k + D.centreParam k) * (τ + D.holeRadius k) *
    ∏ o ∈ (Finset.univ.erase none).erase (some k), D.factor o (D.segmentPoint k τ)

/-- The rest is smooth. -/
theorem contDiff_segmentRest (k : Fin g) : ContDiff ℝ ∞ (D.segmentRest k) :=
  (((contDiff_id.add contDiff_const).add contDiff_const).mul
    (contDiff_id.add contDiff_const)).mul (contDiff_prod fun o _ => (D.contDiff_factor o).comp
      (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)))

/-- The potential along the line. -/
theorem potential_segmentPoint (k : Fin g) (τ : ℝ) : D.potential (D.segmentPoint k τ) =
    (D.segmentEnd k - τ) * (τ - D.holeRadius k) * D.segmentRest k τ := by
  classical
  have h1 : D.factor none (D.segmentPoint k τ) =
      (D.segmentEnd k - τ) * (τ + D.halfChord k + D.centreParam k) := by
    simp only [factor, segmentEnd, D.norm_segmentPoint_sq k τ]
    linear_combination -(D.halfChord_sq k)
  have h2 : D.factor (some k) (D.segmentPoint k τ) =
      (τ - D.holeRadius k) * (τ + D.holeRadius k) := by
    simp only [factor, segmentPoint, add_sub_cancel_left, norm_mul, D.norm_dir, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [potential, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (none : Option (Fin g))),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Option.some_ne_none k, Finset.mem_univ _⟩),
    h1, h2, segmentRest]
  ring

/-- The rest is positive on the segment. -/
theorem segmentRest_pos (k : Fin g) {τ : ℝ} (hτ : τ ∈ Icc (D.holeRadius k) (D.segmentEnd k)) :
    0 < D.segmentRest k τ := by
  have hc := D.holeRadius_add_lt_halfChord k
  have := neg_abs_le (D.centreParam k)
  have hr := D.holeRadius_pos k
  refine mul_pos (mul_pos ?_ ?_) (Finset.prod_pos fun o ho => ?_)
  · linarith [hτ.1]
  · linarith [hτ.1]
  · obtain ⟨hok, hon, -⟩ : o ≠ some k ∧ o ≠ none ∧ True := by simpa using ho
    obtain ⟨l, rfl⟩ := Option.ne_none_iff_exists'.1 hon
    have h := D.holeRadius_lt_norm_segmentPoint_sub (fun e : k = l => hok (e ▸ rfl)) τ
    exact sub_pos.2 (pow_lt_pow_left₀ h (D.holeRadius_pos l).le two_ne_zero)

/-- A positive smooth function which is the rest on the segment. -/
def segmentFactor (k : Fin g) : ℝ → ℝ :=
  Classical.choose (exists_contDiff_pos_eqOn_Icc (D.contDiff_segmentRest k)
    (D.holeRadius_lt_segmentEnd k) fun _ h => D.segmentRest_pos k h)

/-- Its properties. -/
theorem segmentFactor_spec (k : Fin g) : ContDiff ℝ ∞ (D.segmentFactor k) ∧
    (∀ x, 0 < D.segmentFactor k x) ∧
    EqOn (D.segmentFactor k) (D.segmentRest k) (Icc (D.holeRadius k) (D.segmentEnd k)) :=
  Classical.choose_spec (exists_contDiff_pos_eqOn_Icc (D.contDiff_segmentRest k)
    (D.holeRadius_lt_segmentEnd k) fun _ h => D.segmentRest_pos k h)

/-- The middle parameter of the segment. -/
def segmentMid (k : Fin g) : ℝ := (D.segmentEnd k + D.holeRadius k) / 2

/-- Half the length of the segment. -/
def segmentHalf (k : Fin g) : ℝ := (D.segmentEnd k - D.holeRadius k) / 2

/-- Half the length is positive. -/
theorem segmentHalf_pos (k : Fin g) : 0 < D.segmentHalf k := by
  have := D.holeRadius_lt_segmentEnd k
  rw [segmentHalf]
  linarith

/-- The height factor of the disc over the segment. -/
def segmentScale (k : Fin g) (τ : ℝ) : ℝ := D.segmentHalf k * √(2 * D.segmentFactor k τ)

/-- The height factor is positive. -/
theorem segmentScale_pos (k : Fin g) (τ : ℝ) : 0 < D.segmentScale k τ :=
  mul_pos (D.segmentHalf_pos k) (Real.sqrt_pos.2 (mul_pos two_pos ((D.segmentFactor_spec k).2.1 τ)))

/-- The height factor is smooth. -/
theorem contDiff_segmentScale (k : Fin g) : ContDiff ℝ ∞ (D.segmentScale k) :=
  contDiff_const.mul ((contDiff_const.mul (D.segmentFactor_spec k).1).sqrt fun τ =>
    (mul_pos two_pos ((D.segmentFactor_spec k).2.1 τ)).ne')

/-- The disc over the segment from the `k`th hole, parametrised by the plane. -/
def segmentDisc (k : Fin g) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (D.segmentPoint k (D.segmentMid k + D.segmentHalf k * w.re))
    (w.im * D.segmentScale k (D.segmentMid k + D.segmentHalf k * w.re))

/-- A left inverse of the disc. -/
def segmentDiscInv (k : Fin g) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (((D.segmentParam k (planar x) - D.segmentMid k) / D.segmentHalf k : ℝ) : ℂ) +
    ((x 2 / D.segmentScale k (D.segmentParam k (planar x)) : ℝ) : ℂ) * Complex.I

/-- The left inverse inverts. -/
theorem leftInverse_segmentDiscInv (k : Fin g) :
    LeftInverse (D.segmentDiscInv k) (D.segmentDisc k) := fun w => by
  have h1 := (D.segmentHalf_pos k).ne'
  have h2 := (D.segmentScale_pos k (D.segmentMid k + D.segmentHalf k * w.re)).ne'
  simp only [segmentDiscInv, segmentDisc, planar_spacePoint, segmentParam_segmentPoint,
    spacePoint_two, add_sub_cancel_left, mul_div_cancel_left₀ _ h1, mul_div_cancel_right₀ _ h2]
  exact Complex.re_add_im w

/-- The disc is smooth. -/
theorem contDiff_segmentDisc (k : Fin g) : ContDiff ℝ ∞ (D.segmentDisc k) := by
  have hτ : ContDiff ℝ ∞ fun w : ℂ => D.segmentMid k + D.segmentHalf k * w.re :=
    contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff)
  exact contDiff_spacePoint.comp ((contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp hτ).mul contDiff_const)).prodMk
    (Complex.imCLM.contDiff.mul ((D.contDiff_segmentScale k).comp hτ)))

/-- The left inverse is smooth. -/
theorem contDiff_segmentDiscInv (k : Fin g) : ContDiff ℝ ∞ (D.segmentDiscInv k) := by
  have hτ : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => D.segmentParam k (planar x) :=
    Complex.reCLM.contDiff.comp ((planar.contDiff.sub contDiff_const).mul contDiff_const)
  exact (Complex.ofRealCLM.contDiff.comp ((hτ.sub contDiff_const).div_const _)).add
    ((Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (2 : Fin 3)).contDiff.div
      ((D.contDiff_segmentScale k).comp hτ) fun x => (D.segmentScale_pos k _).ne')).mul
      contDiff_const)

/-- Over the closed unit disc the parameter runs over the segment. -/
theorem segmentMid_add_mem (k : Fin g) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    D.segmentMid k + D.segmentHalf k * w.re ∈ Icc (D.holeRadius k) (D.segmentEnd k) := by
  have h := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have := D.segmentHalf_pos k
  simp only [segmentMid, segmentHalf] at this ⊢
  constructor <;> nlinarith

/-- The function on the disc. -/
theorem height_segmentDisc (k : Fin g) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    D.height (D.segmentDisc k w) = D.segmentHalf k ^ 2 *
      D.segmentRest k (D.segmentMid k + D.segmentHalf k * w.re) * (‖w‖ ^ 2 - 1) := by
  have hq := (D.segmentFactor_spec k).2.2 (D.segmentMid_add_mem k hw)
  have hp := (D.segmentFactor_spec k).2.1 (D.segmentMid k + D.segmentHalf k * w.re)
  rw [segmentDisc, height_spacePoint, D.potential_segmentPoint, segmentScale, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), hq, Complex.sq_norm, Complex.normSq_apply]
  simp only [segmentMid, segmentHalf]
  ring

end HoledDisc

end Canon
