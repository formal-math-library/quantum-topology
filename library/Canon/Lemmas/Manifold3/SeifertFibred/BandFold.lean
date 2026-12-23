/-
The plane as the quotient of a cylinder by an involution with two fixed points.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Folding a cylinder onto the plane

The involution `(T, v) ↦ (-T, v⁻¹)` of the cylinder `ℝ × S¹` fixes the two points `(0, ±1)`, and
`fold (T, v) = 3/8 (1 - cosh (T + i x))`, for `v = exp (i x)`, is the projection onto the plane of
its quotient.  It sends the fixed points to `0` and `3/4` and the circles `cosh T ± cos x = const`
to circles around these two points, so the discs of radius `1/4` around them and the disc of radius
`2` have explicit preimages.

## Main definitions

* `Manifold3.BandFold.fold`: the projection.
* `Manifold3.BandFold.height`: the positive height of a point over the circle of radius `2`.
* `Manifold3.BandFold.root`: a square root of `-4 * fold` on the preimage of the disc around `0`.
* `Manifold3.BandFold.angle`: an odd unit vector off the two fixed points.

## Main results

* `Manifold3.BandFold.fold_eq_fold_iff`: the fibres are the orbits of the involution.
* `Manifold3.BandFold.fold_surjective`: the projection is onto.
-/

open Real Set Function

noncomputable section

namespace Manifold3.BandFold

/-- The involution of the cylinder. -/
def flip (q : ℝ × Circle) : ℝ × Circle := (-q.1, q.2⁻¹)

/-- The point of `ℝ²` is a point of the cylinder with a point opposite in both coordinates. -/
theorem flip_flip (q : ℝ × Circle) : flip (flip q) = q := by simp [flip]

/-- The involution is continuous. -/
theorem continuous_flip : Continuous flip :=
  continuous_fst.neg.prodMk continuous_snd.inv

/-- The real part of an inverse unit complex number. -/
theorem re_inv (v : Circle) : ((v⁻¹ : Circle) : ℂ).re = (v : ℂ).re := by simp

/-- The imaginary part of an inverse unit complex number. -/
theorem im_inv (v : Circle) : ((v⁻¹ : Circle) : ℂ).im = -(v : ℂ).im := by
  simp

/-- The squares of the parts of a unit complex number sum to one. -/
theorem re_sq_add_im_sq (v : Circle) : (v : ℂ).re ^ 2 + (v : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe v
  rw [Complex.normSq_apply] at h
  linear_combination h

/-- The real part of a unit complex number is at least `-1` and at most `1`. -/
theorem re_mem (v : Circle) : -1 ≤ (v : ℂ).re ∧ (v : ℂ).re ≤ 1 := by
  constructor <;> nlinarith [re_sq_add_im_sq v, sq_nonneg (v : ℂ).im]

/-- The projection of the cylinder onto the plane. -/
def fold (q : ℝ × Circle) : ℂ :=
  ⟨3 / 8 * (1 - cosh q.1 * (q.2 : ℂ).re), -(3 / 8) * (sinh q.1 * (q.2 : ℂ).im)⟩

/-- The projection is invariant. -/
theorem fold_flip (q : ℝ × Circle) : fold (flip q) = fold q := by
  simp [fold, flip]

/-- The projection commutes with conjugation in the circle. -/
theorem fold_inv (T : ℝ) (v : Circle) : fold (T, v⁻¹) = starRingEnd ℂ (fold (T, v)) := by
  apply Complex.ext <;> simp [fold]

/-- The projection is continuous. -/
theorem continuous_fold : Continuous fold := by
  have h : fold = fun q : ℝ × Circle => Complex.equivRealProdCLM.symm
      (3 / 8 * (1 - cosh q.1 * (q.2 : ℂ).re), -(3 / 8) * (sinh q.1 * (q.2 : ℂ).im)) := by
    funext q
    apply Complex.ext <;> simp [fold]
  rw [h]
  fun_prop

/-- The distance to the image of the fixed point `(0, 1)`. -/
theorem norm_fold (q : ℝ × Circle) : ‖fold q‖ = 3 / 8 * (cosh q.1 - (q.2 : ℂ).re) := by
  have h1 := cosh_sq q.1
  have h2 := re_sq_add_im_sq q.2
  have h3 := re_mem q.2
  have h4 := one_le_cosh q.1
  rw [Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) (by nlinarith),
    Complex.normSq_apply]
  simp only [fold]
  linear_combination (9 / 64 : ℝ) * ((q.2 : ℂ).re ^ 2 - 1) * h1 +
    (9 / 64 : ℝ) * sinh q.1 ^ 2 * h2

/-- The distance to the image of the fixed point `(0, -1)`. -/
theorem norm_fold_sub (q : ℝ × Circle) :
    ‖fold q - ((3 / 4 : ℝ) : ℂ)‖ = 3 / 8 * (cosh q.1 + (q.2 : ℂ).re) := by
  have h1 := cosh_sq q.1
  have h2 := re_sq_add_im_sq q.2
  have h3 := re_mem q.2
  have h4 := one_le_cosh q.1
  rw [Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) (by nlinarith),
    Complex.normSq_apply]
  simp only [fold, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (9 / 64 : ℝ) * ((q.2 : ℂ).re ^ 2 - 1) * h1 +
    (9 / 64 : ℝ) * sinh q.1 ^ 2 * h2

/-- The fibres of the projection are the orbits of the involution. -/
theorem fold_eq_fold_iff {q q' : ℝ × Circle} : fold q = fold q' ↔ q' = q ∨ q' = flip q := by
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro (rfl | rfl)
    · rfl
    · rw [fold_flip]
  have h1 := congrArg norm h
  have h2 := congrArg (fun z => ‖z - ((3 / 4 : ℝ) : ℂ)‖) h
  simp only [norm_fold, norm_fold_sub] at h1 h2
  have hc : cosh q.1 = cosh q'.1 := by linarith
  have hr : (q.2 : ℂ).re = (q'.2 : ℂ).re := by linarith
  have hT : q'.1 = q.1 ∨ q'.1 = -q.1 := by
    rcases le_total 0 q.1 with h' | h' <;> rcases le_total 0 q'.1 with h'' | h'' <;>
      have := congrArg arcosh hc
    · rw [arcosh_cosh h', arcosh_cosh h''] at this; exact Or.inl this.symm
    · rw [arcosh_cosh h', ← cosh_neg q'.1, arcosh_cosh (by linarith)] at this
      exact Or.inr (by linarith)
    · rw [← cosh_neg q.1, arcosh_cosh (by linarith), arcosh_cosh h''] at this
      exact Or.inr this.symm
    · rw [← cosh_neg q.1, ← cosh_neg q'.1, arcosh_cosh (by linarith),
        arcosh_cosh (by linarith)] at this
      exact Or.inl (by linarith)
  have hi : (q'.2 : ℂ).im = (q.2 : ℂ).im ∨ (q'.2 : ℂ).im = -(q.2 : ℂ).im := by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    have h3 := re_sq_add_im_sq q'.2
    rw [← hr] at h3
    linarith [re_sq_add_im_sq q.2]
  have him := congrArg Complex.im h
  simp only [fold] at him
  have hsame : (q'.2 : ℂ).im = (q.2 : ℂ).im → q'.2 = q.2 := fun e =>
    Circle.ext (Complex.ext hr.symm e)
  have hopp : (q'.2 : ℂ).im = -(q.2 : ℂ).im → q'.2 = q.2⁻¹ := fun e =>
    Circle.ext (Complex.ext (by rw [re_inv]; exact hr.symm) (by rw [im_inv]; exact e))
  rcases hT with hT | hT <;> rcases hi with hi | hi
  · exact Or.inl (Prod.ext hT (hsame hi))
  · rw [hT, hi] at him
    rcases mul_eq_zero.1 (show sinh q.1 * (q.2 : ℂ).im = 0 by linarith) with h0 | h0
    · rw [sinh_eq_zero] at h0
      exact Or.inr (Prod.ext (by simp [flip, hT, h0]) (hopp hi))
    · exact Or.inl (Prod.ext hT (hsame (by simp [hi, h0])))
  · rw [hT, hi, sinh_neg] at him
    rcases mul_eq_zero.1 (show sinh q.1 * (q.2 : ℂ).im = 0 by linarith) with h0 | h0
    · rw [sinh_eq_zero] at h0
      exact Or.inl (Prod.ext (by simp [hT, h0]) (hsame hi))
    · exact Or.inr (Prod.ext (by simp [flip, hT]) (hopp (by simp [hi, h0])))
  · exact Or.inr (Prod.ext (by simp [flip, hT]) (hopp hi))

/-- The projection is onto. -/
theorem fold_surjective : Surjective fold := by
  intro z
  set A := ‖z‖
  set B := ‖z - ((3 / 4 : ℝ) : ℂ)‖
  have hAB : 3 / 4 ≤ A + B := by
    have h := norm_sub_le z (z - ((3 / 4 : ℝ) : ℂ))
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h
    exact h
  have hBA : |B - A| ≤ 3 / 4 := by
    have h := abs_norm_sub_norm_le (z - ((3 / 4 : ℝ) : ℂ)) z
    rwa [sub_sub_cancel_left, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)] at h
  set r : ℝ := 4 / 3 * (B - A)
  have hr : r ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    linarith
  obtain ⟨v, hvr, hvi⟩ : ∃ v : Circle, (v : ℂ).re = r ∧ (v : ℂ).im = √(1 - r ^ 2) := by
    refine ⟨⟨⟨r, √(1 - r ^ 2)⟩, ?_⟩, rfl, rfl⟩
    show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_apply,
      Real.sqrt_eq_one]
    show r * r + √(1 - r ^ 2) * √(1 - r ^ 2) = 1
    rw [Real.mul_self_sqrt (by linarith)]
    ring
  set C : ℝ := 4 / 3 * (A + B)
  have hC : 1 ≤ C := by simp only [C]; linarith
  have hs : sinh (arcosh C) ^ 2 = C ^ 2 - 1 := by
    have := cosh_sq (arcosh C)
    rw [cosh_arcosh hC] at this
    linarith
  have hB2 : B ^ 2 = (z.re - 3 / 4) ^ 2 + z.im ^ 2 := by
    simp only [B, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hA2 : A ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    simp only [A, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : z.re = 3 / 8 * (1 - C * r) := by
    simp only [C, r]
    linear_combination (-2 / 3 : ℝ) * hA2 + (2 / 3 : ℝ) * hB2
  have hcases : z.im = 3 / 8 * (sinh (arcosh C) * √(1 - r ^ 2)) ∨
      z.im = -(3 / 8 * (sinh (arcosh C) * √(1 - r ^ 2))) := by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [mul_pow, mul_pow, hs, Real.sq_sqrt (by linarith)]
    have hA' : A = 3 / 8 * (C - r) := by simp only [C, r]; ring
    linear_combination -hA2 + (A + 3 / 8 * (C - r)) * hA' -
      (z.re + 3 / 8 * (1 - C * r)) * hre
  rcases hcases with h | h
  · refine ⟨(-arcosh C, v), Complex.ext ?_ ?_⟩
    · simp [fold, hvr, cosh_arcosh hC, hre]
    · simp [fold, hvi, h]
  · refine ⟨(arcosh C, v), Complex.ext ?_ ?_⟩
    · simp [fold, hvr, cosh_arcosh hC, hre]
    · simp [fold, hvi, h]

/-- The positive height at which a point of the circle folds to the circle of radius `2`. -/
def height (v : Circle) : ℝ := arcosh (16 / 3 + (v : ℂ).re)

/-- The height is continuous. -/
theorem continuous_height : Continuous height :=
  continuousOn_arcosh.comp_continuous
    (continuous_const.add (Complex.continuous_re.comp continuous_subtype_val)) fun v => by
    simp only [mem_Ici]
    linarith [(re_mem v).1]

/-- The hyperbolic cosine of the height. -/
theorem cosh_height (v : Circle) : cosh (height v) = 16 / 3 + (v : ℂ).re :=
  cosh_arcosh (by linarith [(re_mem v).1])

/-- The height is positive. -/
theorem height_pos (v : Circle) : 0 < height v :=
  arcosh_pos (by linarith [(re_mem v).1])

/-- The height is even. -/
theorem height_inv (v : Circle) : height v⁻¹ = height v := by rw [height, height, re_inv]

/-- The disc of radius `2` is the image of the heights up to the height. -/
theorem norm_fold_le_two_iff (q : ℝ × Circle) : ‖fold q‖ ≤ 2 ↔ |q.1| ≤ height q.2 := by
  rw [← abs_of_pos (height_pos q.2), ← cosh_le_cosh, cosh_height, norm_fold]
  constructor <;> intro h <;> linarith

/-- The circle of radius `2` is the image of the points at the height. -/
theorem norm_fold_eq_two_iff (q : ℝ × Circle) : ‖fold q‖ = 2 ↔ |q.1| = height q.2 := by
  rw [← abs_of_pos (height_pos q.2), norm_fold]
  constructor
  · intro h
    exact le_antisymm (cosh_le_cosh.1 (by rw [cosh_height]; linarith))
      (cosh_le_cosh.1 (by rw [cosh_height]; linarith))
  · intro h
    have := congrArg cosh h
    rw [cosh_abs, cosh_abs, cosh_height] at this
    rw [this]
    ring

/-- An odd vector which vanishes exactly at the two fixed points. -/
def vector (q : ℝ × Circle) : ℂ := ⟨q.1, (q.2 : ℂ).im⟩

/-- The vector vanishes only over `0` and `3/4`. -/
theorem vector_ne_zero {q : ℝ × Circle} (h0 : fold q ≠ 0)
    (h1 : fold q ≠ ((3 / 4 : ℝ) : ℂ)) : vector q ≠ 0 := by
  intro h
  have hT : q.1 = 0 := congrArg Complex.re h
  have hi : (q.2 : ℂ).im = 0 := congrArg Complex.im h
  have h2 : (q.2 : ℂ).re ^ 2 = 1 := by
    have := re_sq_add_im_sq q.2
    rw [hi] at this
    linarith
  rcases sq_eq_one_iff.1 h2 with hr | hr
  · exact h0 (Complex.ext (by simp [fold, hT, hr]) (by simp [fold, hT]))
  · exact h1 (Complex.ext (by simp [fold, hT, hr]; norm_num) (by simp [fold, hT]))

/-- The direction of the odd vector. -/
def angle (q : ℝ × Circle) : Circle := Jordan.dir (vector q)

/-- The direction is continuous off the fixed points. -/
theorem continuousOn_angle :
    ContinuousOn angle {q | fold q ≠ 0 ∧ fold q ≠ ((3 / 4 : ℝ) : ℂ)} := by
  have hv : Continuous vector := by
    have h : vector = fun q : ℝ × Circle => (q.1 : ℂ) + ((q.2 : ℂ).im : ℂ) * Complex.I := by
      funext q
      apply Complex.ext <;> simp [vector]
    rw [h]
    fun_prop
  exact Jordan.continuousOn_dir.comp hv.continuousOn fun q hq => vector_ne_zero hq.1 hq.2

/-- The direction changes sign under the involution. -/
theorem coe_angle_flip {q : ℝ × Circle} (h0 : fold q ≠ 0) (h1 : fold q ≠ ((3 / 4 : ℝ) : ℂ)) :
    (angle (flip q) : ℂ) = -(angle q : ℂ) := by
  have hne := vector_ne_zero h0 h1
  have hneg : vector (flip q) = -vector q := by
    apply Complex.ext <;> simp [vector, flip]
  rw [angle, angle, Jordan.coe_dir hne, Jordan.coe_dir (hneg ▸ neg_ne_zero.2 hne), hneg,
    norm_neg, neg_div]

/-- A square root of `-4 * fold` on the preimage of the disc of radius `1/4` around `0`. -/
def root (q : ℝ × Circle) : ℂ :=
  ⟨√3 * (sinh (q.1 / 2) * √((1 + (q.2 : ℂ).re) / 2)),
    √3 * (cosh (q.1 / 2) * ((q.2 : ℂ).im / (2 * √((1 + (q.2 : ℂ).re) / 2))))⟩

/-- The root is odd. -/
theorem root_flip (q : ℝ × Circle) : root (flip q) = -root q := by
  apply Complex.ext <;> simp [root, flip, neg_div]

/-- The preimage of the disc of radius `1/4` around `0` stays away from `v = -1`. -/
theorem re_pos_of_norm_fold_le {q : ℝ × Circle} (h : ‖fold q‖ ≤ 1 / 4) :
    1 / 3 ≤ (q.2 : ℂ).re := by
  rw [norm_fold] at h
  linarith [one_le_cosh q.1]

/-- The square of the root. -/
theorem root_sq {q : ℝ × Circle} (h : -1 < (q.2 : ℂ).re) : root q ^ 2 = -4 * fold q := by
  set C : ℝ := √((1 + (q.2 : ℂ).re) / 2) with hC
  have hC0 : 0 < C := Real.sqrt_pos.2 (by linarith)
  have hC2 : C ^ 2 = (1 + (q.2 : ℂ).re) / 2 := Real.sq_sqrt (by linarith)
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hv := re_sq_add_im_sq q.2
  have hch : cosh q.1 = cosh (q.1 / 2) ^ 2 + sinh (q.1 / 2) ^ 2 := by
    rw [← cosh_two_mul]; ring_nf
  have hsh : sinh q.1 = 2 * sinh (q.1 / 2) * cosh (q.1 / 2) := by
    rw [← sinh_two_mul]; ring_nf
  have hcs := cosh_sq (q.1 / 2)
  have hS : ((q.2 : ℂ).im / (2 * C)) ^ 2 = (1 - (q.2 : ℂ).re) / 2 := by
    rw [div_pow, div_eq_iff (by positivity)]
    nlinarith
  apply Complex.ext
  · simp only [root, fold, sq, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.re_ofNat, Complex.im_ofNat, ← hC]
    rw [hch]
    linear_combination (sinh (q.1 / 2) ^ 2 * C ^ 2 -
      cosh (q.1 / 2) ^ 2 * ((q.2 : ℂ).im / (2 * C)) ^ 2) * h3 +
      3 * sinh (q.1 / 2) ^ 2 * hC2 - 3 * cosh (q.1 / 2) ^ 2 * hS - (3 / 2 : ℝ) * hcs
  · simp only [root, fold, sq, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.re_ofNat, Complex.im_ofNat, ← hC]
    rw [hsh]
    field_simp
    linear_combination (16 * sinh (q.1 / 2) * cosh (q.1 / 2) * (q.2 : ℂ).im) * h3

/-- The root is continuous near the disc. -/
theorem continuousOn_root : ContinuousOn root {q | -1 < (q.2 : ℂ).re} := by
  have h : root = fun q : ℝ × Circle => Complex.equivRealProdCLM.symm
      (√3 * (sinh (q.1 / 2) * √((1 + (q.2 : ℂ).re) / 2)),
        √3 * (cosh (q.1 / 2) * ((q.2 : ℂ).im / (2 * √((1 + (q.2 : ℂ).re) / 2))))) := by
    funext q
    apply Complex.ext <;> simp [root]
  rw [h]
  refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (ContinuousOn.prodMk
    (Continuous.continuousOn (by fun_prop)) (continuousOn_const.mul ?_))
  refine (Continuous.continuousOn (by fun_prop)).mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  intro q hq
  exact mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2 (by simp only [mem_ofPred_eq] at hq; linarith))

end Manifold3.BandFold

end
