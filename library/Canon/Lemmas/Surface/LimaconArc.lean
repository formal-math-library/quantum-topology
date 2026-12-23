/-
The left half of the circle as an arc, and the limaçon and its oval along it.
-/
import Canon.Lemmas.Surface.LimaconLoop

/-!
# The limaçon along the left half of the circle

The limaçon `ClosedCurve.limacon` and the curve `ClosedCurve.limaconOval` without its loop agree
on the right half of the unit circle. This file parametrises the left half of the circle by an
arc `ClosedCurve.leftArc`, from `i` through `-1` to `-i`, and describes the two curves along it:
both run from `(0, 1)` to `(0, -1)` inside the open unit disc; the oval does not cross itself,
and the limaçon crosses itself once, at the origin.

## Main results

* `ClosedCurve.exists_leftArc_eq`: every point of the circle with real part at most zero is on
  the left arc.
* `ClosedCurve.limaconOval_eq_limacon_of_forall_ne`: the two curves agree off the left arc.
* `ClosedCurve.norm_ovalArc_lt`, `ClosedCurve.norm_loopArc_lt`: between its ends each of the two
  arcs stays in the open unit disc.
* `ClosedCurve.setOf_ovalArc_eq`, `ClosedCurve.ncard_setOf_loopArc_eq`: the arc of the oval has
  no pair of different parameters with the same image, the arc of the limaçon has exactly two
  such pairs, `(s, t)` and `(t, s)` for one double point.
-/

open Set
open scoped Manifold ContDiff Real

noncomputable section

namespace ClosedCurve

/-! ### The left arc -/

/-- The left half of the unit circle as an arc: `t ↦ exp (i (π t + π / 2))`, which runs from `i`
at `t = 0` through `-1` to `-i` at `t = 1`. -/
def leftArc (t : ℝ) : Circle :=
  Circle.exp (π * t + π / 2)

/-- The left arc `leftArc` is a smooth map from the real line to the circle. -/
theorem contMDiff_leftArc : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ leftArc :=
  contMDiff_circleExp.comp ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff

/-- The left arc `leftArc` is continuous. -/
theorem continuous_leftArc : Continuous leftArc :=
  contMDiff_leftArc.continuous

/-- The real part of the left arc at `t` is `-sin (π t)`. -/
theorem re_leftArc (t : ℝ) : (leftArc t : ℂ).re = -Real.sin (π * t) := by
  rw [leftArc, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_add_pi_div_two]

/-- The imaginary part of the left arc at `t` is `cos (π t)`. -/
theorem im_leftArc (t : ℝ) : (leftArc t : ℂ).im = Real.cos (π * t) := by
  rw [leftArc, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_add_pi_div_two]

/-- The left arc is injective on `[0, 1]`. -/
theorem injOn_leftArc : InjOn leftArc (Icc 0 1) := by
  intro s hs t ht h
  rw [leftArc, leftArc, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  have hpi := Real.pi_pos
  have h1 : s - t = 2 * m := by
    have h2 : π * (s - t) = π * (2 * m) := by linarith
    exact mul_left_cancel₀ hpi.ne' h2
  have hm0 : m = 0 := by
    have h2 : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [hm0, Int.cast_zero, mul_zero] at h1
  linarith

/-- The left arc, as a family with one member, is injective on `[0, 1]`. -/
theorem injOn_leftArc_prod :
    InjOn (fun kt : Fin 1 × ℝ => leftArc kt.2) (univ ×ˢ Icc 0 1) := by
  rintro ⟨k, s⟩ ⟨-, hs⟩ ⟨l, t⟩ ⟨-, ht⟩ h
  exact Prod.ext (Subsingleton.elim k l) (injOn_leftArc hs ht h)

/-- Every point of the circle with real part at most zero is on the left arc. -/
theorem exists_leftArc_eq {z : Circle} (hz : (z : ℂ).re ≤ 0) :
    ∃ t ∈ Icc (0 : ℝ) 1, leftArc t = z := by
  have hz2 := re_sq_add_im_sq z
  have him : -1 ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ 1 := by
    constructor <;> nlinarith
  have hpi : π * (Real.arccos (z : ℂ).im / π) = Real.arccos (z : ℂ).im := by
    field_simp
  refine ⟨Real.arccos (z : ℂ).im / π, ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    div_le_one_of_le₀ (Real.arccos_le_pi _) Real.pi_pos.le⟩, ?_⟩
  apply Circle.ext
  apply Complex.ext
  · have h1 : 1 - (z : ℂ).im ^ 2 = (z : ℂ).re ^ 2 := by linarith
    rw [re_leftArc, hpi, Real.sin_arccos, h1, Real.sqrt_sq_eq_abs, abs_of_nonpos hz, neg_neg]
  · rw [im_leftArc, hpi, Real.cos_arccos him.1 him.2]

/-- The left arc starts at a point of the circle with real part zero. -/
theorem re_leftArc_zero : (leftArc 0 : ℂ).re = 0 := by
  rw [re_leftArc]
  simp

/-- The left arc ends at a point of the circle with real part zero. -/
theorem re_leftArc_one : (leftArc 1 : ℂ).re = 0 := by
  rw [re_leftArc]
  simp

/-- Between its ends the left arc has negative real part. -/
theorem re_leftArc_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    -1 ≤ (leftArc t : ℂ).re ∧ (leftArc t : ℂ).re < 0 := by
  rw [re_leftArc]
  have h1 : 0 < Real.sin (π * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ht.1])
      (by nlinarith [Real.pi_pos, ht.2])
  exact ⟨by linarith [Real.sin_le_one (π * t)], by linarith⟩

/-- The limaçon and the curve without its loop agree at every point off the left arc. -/
theorem limaconOval_eq_limacon_of_forall_ne {z : Circle}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, leftArc t ≠ z) : limaconOval z = limacon z := by
  refine limaconOval_eq_limacon (le_of_lt ?_)
  by_contra h0
  obtain ⟨t, ht, rfl⟩ := exists_leftArc_eq (not_lt.1 h0)
  exact h t ht rfl

/-! ### The two curves along the left arc -/

/-- The curve without the loop along the left arc. -/
def ovalArc (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  limaconOval (leftArc t)

/-- The limaçon along the left arc. -/
def loopArc (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  limacon (leftArc t)

/-- The arc `ovalArc` of the curve without the loop is continuous. -/
theorem continuous_ovalArc : Continuous ovalArc :=
  limaconOval.contMDiff.continuous.comp continuous_leftArc

/-- The arc `loopArc` of the limaçon is continuous. -/
theorem continuous_loopArc : Continuous loopArc :=
  limacon.contMDiff.continuous.comp continuous_leftArc

/-- The arc of the curve without the loop and the arc of the limaçon start at the same point. -/
theorem ovalArc_zero : ovalArc 0 = loopArc 0 :=
  limaconOval_eq_limacon re_leftArc_zero.ge

/-- The arc of the curve without the loop and the arc of the limaçon end at the same point. -/
theorem ovalArc_one : ovalArc 1 = loopArc 1 :=
  limaconOval_eq_limacon re_leftArc_one.ge

/-- The arc of the limaçon starts at a point of norm `1`. -/
theorem norm_loopArc_zero : ‖loopArc 0‖ = 1 := by
  rw [loopArc, limacon, norm_polarCurve, re_leftArc_zero, limaconRadius]
  norm_num

/-- The arc of the limaçon ends at a point of norm `1`. -/
theorem norm_loopArc_one : ‖loopArc 1‖ = 1 := by
  rw [loopArc, limacon, norm_polarCurve, re_leftArc_one, limaconRadius]
  norm_num

/-- The arc of the curve without the loop starts at a point of norm `1`. -/
theorem norm_ovalArc_zero : ‖ovalArc 0‖ = 1 := by
  rw [ovalArc_zero, norm_loopArc_zero]

/-- The arc of the curve without the loop ends at a point of norm `1`. -/
theorem norm_ovalArc_one : ‖ovalArc 1‖ = 1 := by
  rw [ovalArc_one, norm_loopArc_one]

/-- Between its ends the arc of the curve without the loop stays in the open unit disc. -/
theorem norm_ovalArc_lt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ‖ovalArc t‖ < 1 := by
  rw [ovalArc, limaconOval, norm_polarCurve, abs_of_pos (limaconOvalRadius_pos _)]
  exact limaconOvalRadius_lt_one (re_leftArc_mem ht).1 (re_leftArc_mem ht).2

/-- Between its ends the arc of the limaçon stays in the open unit disc. -/
theorem norm_loopArc_lt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ‖loopArc t‖ < 1 := by
  rw [loopArc, limacon, norm_polarCurve]
  exact abs_limaconRadius_lt_one (re_leftArc_mem ht).1 (re_leftArc_mem ht).2

/-- The arc of the curve without the loop does not cross itself: no two different parameters
in `[0, 1]` have the same image. -/
theorem setOf_ovalArc_eq :
    {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧ ovalArc st.1 = ovalArc st.2 ∧
      ((0 : Fin 1) = 0 → st.1 ≠ st.2)} = ∅ := by
  ext ⟨s, t⟩
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨hs, ht, h, hne⟩
  exact hne trivial (injOn_leftArc hs ht (injective_limaconOval h))

/-! ### The double point of the limaçon -/

/-- The first of the two parameters at which the arc of the limaçon is at the origin. -/
def loopParam : ℝ :=
  Real.arcsin (3 / 5) / π

/-- The parameter `loopParam` is positive. -/
theorem loopParam_pos : 0 < loopParam :=
  div_pos (Real.arcsin_pos.2 (by norm_num)) Real.pi_pos

/-- The parameter `loopParam` is less than `1 / 2`. -/
theorem loopParam_lt_half : loopParam < 1 / 2 := by
  rw [loopParam, div_lt_iff₀ Real.pi_pos]
  have := Real.arcsin_lt_pi_div_two.2 (show (3 / 5 : ℝ) < 1 by norm_num)
  linarith

/-- The parameter `loopParam` lies in `[0, 1]`. -/
theorem loopParam_mem : loopParam ∈ Icc (0 : ℝ) 1 :=
  ⟨loopParam_pos.le, by linarith [loopParam_lt_half]⟩

/-- The parameter `1 - loopParam` lies in `[0, 1]`. -/
theorem one_sub_loopParam_mem : 1 - loopParam ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [loopParam_lt_half], by linarith [loopParam_pos]⟩

/-- The sine of `π * loopParam` is `3 / 5`. -/
theorem sin_pi_mul_loopParam : Real.sin (π * loopParam) = 3 / 5 := by
  have hpi : π * loopParam = Real.arcsin (3 / 5) := by
    rw [loopParam]
    field_simp
  rw [hpi]
  exact Real.sin_arcsin (by norm_num) (by norm_num)

/-- The sine of `π * (1 - loopParam)` is `3 / 5`. -/
theorem sin_pi_mul_one_sub_loopParam : Real.sin (π * (1 - loopParam)) = 3 / 5 := by
  rw [show π * (1 - loopParam) = π - π * loopParam by ring, Real.sin_pi_sub,
    sin_pi_mul_loopParam]

/-- The parameters in `[0, 1]` at which the left arc has real part `-3/5`. -/
theorem sin_pi_mul_eq_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sin (π * t) = 3 / 5 ↔ t = loopParam ∨ t = 1 - loopParam := by
  have hpi := Real.pi_pos
  constructor
  · intro h
    rcases le_or_gt t (1 / 2) with h2 | h2
    · left
      have h3 : Real.arcsin (Real.sin (π * t)) = π * t :=
        Real.arcsin_sin (by nlinarith [ht.1]) (by nlinarith)
      rw [h] at h3
      rw [loopParam, h3]
      field_simp
    · right
      have h3 : Real.arcsin (Real.sin (π * (1 - t))) = π * (1 - t) :=
        Real.arcsin_sin (by nlinarith [ht.2]) (by nlinarith)
      have h4 : Real.sin (π * (1 - t)) = 3 / 5 := by
        rw [show π * (1 - t) = π - π * t by ring, Real.sin_pi_sub]
        exact h
      rw [h4] at h3
      rw [loopParam, h3]
      field_simp
      ring
  · rintro (rfl | rfl)
    · exact sin_pi_mul_loopParam
    · exact sin_pi_mul_one_sub_loopParam

/-- Two different parameters in `[0, 1]` have the same image under the arc of the limaçon
exactly when they are the two parameters at which the arc is at the origin. -/
theorem loopArc_eq_iff {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hst : s ≠ t) :
    loopArc s = loopArc t ↔
      (s = loopParam ∧ t = 1 - loopParam) ∨ (s = 1 - loopParam ∧ t = loopParam) := by
  constructor
  · intro h
    have hne : leftArc s ≠ leftArc t := fun h' => hst (injOn_leftArc hs ht h')
    obtain ⟨h1, -⟩ := limacon_eq_imp h hne
    obtain ⟨h2, -⟩ := limacon_eq_imp h.symm hne.symm
    rw [re_leftArc] at h1 h2
    rcases (sin_pi_mul_eq_iff hs).1 (by linarith) with hs' | hs' <;>
      rcases (sin_pi_mul_eq_iff ht).1 (by linarith) with ht' | ht'
    · exact absurd (hs'.trans ht'.symm) hst
    · exact Or.inl ⟨hs', ht'⟩
    · exact Or.inr ⟨hs', ht'⟩
    · exact absurd (hs'.trans ht'.symm) hst
  · have h1 : loopArc loopParam = 0 :=
      limacon_eq_zero (by rw [re_leftArc, sin_pi_mul_loopParam]; norm_num)
    have h2 : loopArc (1 - loopParam) = 0 :=
      limacon_eq_zero (by rw [re_leftArc, sin_pi_mul_one_sub_loopParam]; norm_num)
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [h1, h2]
    · rw [h1, h2]

/-- The arc of the limaçon crosses itself once: exactly two pairs of different parameters in
`[0, 1]` have the same image, `(s, t)` and `(t, s)` for the two parameters at the origin. -/
theorem ncard_setOf_loopArc_eq :
    {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧ loopArc st.1 = loopArc st.2 ∧
      ((0 : Fin 1) = 0 → st.1 ≠ st.2)}.ncard = 2 := by
  have hne : loopParam ≠ 1 - loopParam := by
    have := loopParam_lt_half
    intro h
    linarith
  have hset : {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      loopArc st.1 = loopArc st.2 ∧ ((0 : Fin 1) = 0 → st.1 ≠ st.2)} =
      {(loopParam, 1 - loopParam), (1 - loopParam, loopParam)} := by
    ext ⟨s, t⟩
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hs, ht, h, hst⟩
      exact (loopArc_eq_iff hs ht (hst trivial)).1 h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨loopParam_mem, one_sub_loopParam_mem,
          (loopArc_eq_iff loopParam_mem one_sub_loopParam_mem hne).2 (Or.inl ⟨rfl, rfl⟩),
          fun _ => hne⟩
      · exact ⟨one_sub_loopParam_mem, loopParam_mem,
          (loopArc_eq_iff one_sub_loopParam_mem loopParam_mem hne.symm).2 (Or.inr ⟨rfl, rfl⟩),
          fun _ => hne.symm⟩
  rw [hset]
  exact ncard_pair fun h => hne (Prod.mk.inj h).1

end ClosedCurve
