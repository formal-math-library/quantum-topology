/-
The limaçon with an inner loop and the same curve with the loop removed.
-/
import Canon.Lemmas.Surface.PolarCurve
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A limaçon and its loop

The limaçon `z ↦ (1 + (5/3) Re z) z` is a closed curve in the plane with an inner loop: it passes
through the origin at the two points of the unit circle with real part `-3/5`, and crosses itself
there. Replacing its radius on the left half of the circle by a positive one gives an injective
closed curve, `ClosedCurve.limaconOval`, which agrees with the limaçon on the right half of the
circle. The two curves differ by the birth of a monogon, and this file collects the facts about
them which show it.

## Main results

* `ClosedCurve.injective_mfderiv_limacon`, `ClosedCurve.injective_mfderiv_limaconOval`: both
  curves are immersions.
* `ClosedCurve.injective_limaconOval`, `ClosedCurve.encard_preimage_limacon_le`: the oval has no
  self-intersection, the limaçon passes at most twice through a point.
* `ClosedCurve.exists_limacon_eq`, `ClosedCurve.range_sup_range_limacon`: the limaçon has a
  double point and crosses itself there transversely.
* `ClosedCurve.limaconOval_eq_limacon`: the two curves agree on the right half of the circle.
-/

open scoped Manifold ContDiff Real

noncomputable section

namespace ClosedCurve

/-! ### The two radii -/

/-- The radius `1 + (5/3) x` of the limaçon. -/
def limaconRadius (x : ℝ) : ℝ := 1 + 5 / 3 * x

/-- The radius `limaconRadius` of the limaçon is a smooth function. -/
theorem contDiff_limaconRadius : ContDiff ℝ ∞ limaconRadius := by
  unfold limaconRadius
  fun_prop

/-- The derivative of the radius of the limaçon is `5 / 3` at every point. -/
theorem deriv_limaconRadius (x : ℝ) : deriv limaconRadius x = 5 / 3 := by
  have h : HasDerivAt (fun y : ℝ => 1 + 5 / 3 * y) (5 / 3) x := by
    simpa using ((hasDerivAt_id x).const_mul (5 / 3 : ℝ)).const_add 1
  exact h.deriv

/-- The radius of the limaçon is zero exactly at `-3/5`. -/
theorem limaconRadius_eq_zero_iff (x : ℝ) : limaconRadius x = 0 ↔ x = -3 / 5 := by
  unfold limaconRadius
  constructor <;> intro h <;> linarith

/-- On the left half of the circle the radius of the limaçon is less than `1` in absolute
value. -/
theorem abs_limaconRadius_lt_one {x : ℝ} (h1 : -1 ≤ x) (h0 : x < 0) : |limaconRadius x| < 1 := by
  unfold limaconRadius
  rw [abs_lt]
  constructor <;> linarith

/-- A positive radius which agrees with the radius of the limaçon for `x ≥ 0`. -/
def limaconOvalRadius (x : ℝ) : ℝ :=
  √((1 + 5 / 3 * x) ^ 2 + 1 / 2 * x ^ 2 * Real.smoothTransition (-x))

/-- The quantity under the square root in `limaconOvalRadius` is positive at every `x`. -/
theorem limaconOvalRadius_sq_pos (x : ℝ) :
    0 < (1 + 5 / 3 * x) ^ 2 + 1 / 2 * x ^ 2 * Real.smoothTransition (-x) := by
  have h1 : 0 ≤ 1 / 2 * x ^ 2 * Real.smoothTransition (-x) :=
    mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  by_cases hx : 1 + 5 / 3 * x = 0
  · have hx' : x = -3 / 5 := by linarith
    have h2 : 0 < Real.smoothTransition (-x) :=
      Real.smoothTransition.pos_of_pos (by rw [hx']; norm_num)
    have h3 : 0 < 1 / 2 * x ^ 2 := by rw [hx']; norm_num
    rw [hx]
    nlinarith [mul_pos h3 h2]
  · have h2 : 0 < (1 + 5 / 3 * x) ^ 2 := by positivity
    linarith

/-- The radius `limaconOvalRadius` is positive at every point. -/
theorem limaconOvalRadius_pos (x : ℝ) : 0 < limaconOvalRadius x :=
  Real.sqrt_pos.2 (limaconOvalRadius_sq_pos x)

/-- The radius `limaconOvalRadius` is a smooth function. -/
theorem contDiff_limaconOvalRadius : ContDiff ℝ ∞ limaconOvalRadius := by
  unfold limaconOvalRadius
  refine ContDiff.sqrt ?_ fun x => (limaconOvalRadius_sq_pos x).ne'
  have h : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (-x) :=
    Real.smoothTransition.contDiff.comp contDiff_neg
  fun_prop

/-- For `x ≥ 0` the positive radius is the radius of the limaçon. -/
theorem limaconOvalRadius_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    limaconOvalRadius x = limaconRadius x := by
  unfold limaconOvalRadius limaconRadius
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero,
    Real.sqrt_sq (by positivity)]

/-- On the left half of the circle the positive radius is less than `1`. -/
theorem limaconOvalRadius_lt_one {x : ℝ} (h1 : -1 ≤ x) (h0 : x < 0) :
    limaconOvalRadius x < 1 := by
  unfold limaconOvalRadius
  rw [Real.sqrt_lt' one_pos]
  have h2 := Real.smoothTransition.le_one (-x)
  have h3 := Real.smoothTransition.nonneg (-x)
  have h4 : 0 < x ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h4.le]

/-! ### The two curves -/

/-- The limaçon `z ↦ (1 + (5/3) Re z) z`, a closed curve in the plane with an inner loop. -/
def limacon : ClosedCurve (EuclideanSpace ℝ (Fin 2)) :=
  polarCurve limaconRadius contDiff_limaconRadius

/-- The limaçon with its inner loop removed: the closed curve `z ↦ ρ (Re z) z` for a positive
radius `ρ` which is the radius of the limaçon on the right half of the circle. -/
def limaconOval : ClosedCurve (EuclideanSpace ℝ (Fin 2)) :=
  polarCurve limaconOvalRadius contDiff_limaconOvalRadius

/-- The two curves agree on the right half of the circle. -/
theorem limaconOval_eq_limacon {z : Circle} (hz : 0 ≤ (z : ℂ).re) : limaconOval z = limacon z := by
  rw [limaconOval, limacon, polarCurve_apply, polarCurve_apply, limaconOvalRadius_of_nonneg hz]

/-- The limaçon with its loop removed is injective. -/
theorem injective_limaconOval : Function.Injective limaconOval :=
  injective_polarCurve _ _ limaconOvalRadius_pos

/-- The differential of the limaçon with its loop removed is injective at every point. -/
theorem injective_mfderiv_limaconOval (s : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡 2) limaconOval s) :=
  injective_mfderiv_of_velocity_ne_zero _
    (velocity_polarCurve_ne_zero _ _ (Or.inl (limaconOvalRadius_pos _).ne'))

/-- A point of the unit circle with real part `-3/5` is not real. -/
theorem im_ne_zero_of_re_eq {s : Circle} (h : (s : ℂ).re = -3 / 5) : (s : ℂ).im ≠ 0 := by
  intro h0
  have hs := re_sq_add_im_sq s
  rw [h, h0] at hs
  norm_num at hs

/-- The differential of the limaçon is injective at every point. -/
theorem injective_mfderiv_limacon (s : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡 2) limacon s) := by
  refine injective_mfderiv_of_velocity_ne_zero _ (velocity_polarCurve_ne_zero _ _ ?_)
  by_cases h : limaconRadius (s : ℂ).re = 0
  · refine Or.inr ⟨?_, im_ne_zero_of_re_eq ((limaconRadius_eq_zero_iff _).1 h)⟩
    rw [deriv_limaconRadius]
    norm_num
  · exact Or.inl h

/-- Two different points of the circle with the same image under the limaçon are complex
conjugates with real part `-3/5`: the limaçon passes twice through the origin, and once through
each of its other points. -/
theorem limacon_eq_imp {z w : Circle} (h : limacon z = limacon w) (hzw : z ≠ w) :
    (z : ℂ).re = -3 / 5 ∧ w = z⁻¹ := by
  rw [limacon, polarCurve_eq_iff] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.mul_im, add_zero] at hre him
  have hz := re_sq_add_im_sq z
  have hw := re_sq_add_im_sq w
  unfold limaconRadius at hre him
  by_cases h0 : 1 + 5 / 3 * (z : ℂ).re = 0
  · have hx : (z : ℂ).re = -3 / 5 := by linarith
    have h1 : 1 + 5 / 3 * (w : ℂ).re = 0 := by
      rw [h0, zero_mul] at hre him
      by_contra hne
      have hwre : (w : ℂ).re = 0 := by
        rcases mul_eq_zero.1 hre.symm with h2 | h2
        · exact absurd h2 hne
        · exact h2
      have hwim : (w : ℂ).im = 0 := by
        rcases mul_eq_zero.1 him.symm with h2 | h2
        · exact absurd h2 hne
        · exact h2
      rw [hwre, hwim] at hw
      norm_num at hw
    have hx' : (w : ℂ).re = -3 / 5 := by linarith
    refine ⟨hx, ?_⟩
    have hy : (w : ℂ).im = (z : ℂ).im ∨ (w : ℂ).im = -(z : ℂ).im := by
      have : (w : ℂ).im ^ 2 = (z : ℂ).im ^ 2 := by rw [hx] at hz; rw [hx'] at hw; linarith
      exact sq_eq_sq_iff_eq_or_eq_neg.1 this
    rcases hy with hy | hy
    · exact absurd (Circle.ext (Complex.ext (hx.trans hx'.symm) hy.symm)) hzw
    · apply Circle.ext
      rw [Circle.coe_inv_eq_conj]
      exact Complex.ext (by simp [hx, hx']) (by simp [hy])
  · exfalso
    apply hzw
    have hsq : (1 + 5 / 3 * (z : ℂ).re) ^ 2 = (1 + 5 / 3 * (w : ℂ).re) ^ 2 := by
      have h1 : (1 + 5 / 3 * (z : ℂ).re) ^ 2 * ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) =
          (1 + 5 / 3 * (w : ℂ).re) ^ 2 * ((w : ℂ).re ^ 2 + (w : ℂ).im ^ 2) := by
        linear_combination ((1 + 5 / 3 * (z : ℂ).re) * (z : ℂ).re +
          (1 + 5 / 3 * (w : ℂ).re) * (w : ℂ).re) * hre +
          ((1 + 5 / 3 * (z : ℂ).re) * (z : ℂ).im + (1 + 5 / 3 * (w : ℂ).re) * (w : ℂ).im) * him
      rwa [hz, hw, mul_one, mul_one] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
    · rw [← h1] at hre him
      exact Circle.ext (Complex.ext (mul_left_cancel₀ h0 hre) (mul_left_cancel₀ h0 him))
    · exfalso
      rw [h1] at hre
      have h2 : (z : ℂ).re = -(w : ℂ).re := by
        have h3 : -(1 + 5 / 3 * (w : ℂ).re) ≠ 0 := by rwa [← h1]
        have h4 : -(1 + 5 / 3 * (w : ℂ).re) * (z : ℂ).re =
            -(1 + 5 / 3 * (w : ℂ).re) * -(w : ℂ).re := by linarith
        exact mul_left_cancel₀ h3 h4
      rw [h2] at h1
      linarith

/-- Two points of the unit circle with the same real part are equal or complex conjugates. -/
theorem eq_or_eq_inv_of_re_eq {z w : Circle} (h : (z : ℂ).re = (w : ℂ).re) :
    w = z ∨ w = z⁻¹ := by
  have hz := re_sq_add_im_sq z
  have hw := re_sq_add_im_sq w
  have him : (w : ℂ).im ^ 2 = (z : ℂ).im ^ 2 := by
    rw [h] at hz
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 him with h1 | h1
  · exact Or.inl (Circle.ext (Complex.ext h.symm h1))
  · refine Or.inr (Circle.ext ?_)
    rw [Circle.coe_inv_eq_conj]
    exact Complex.ext (by simp [h]) (by simp [h1])

/-! ### Both curves are generic -/

/-- Every point of the plane has at most one preimage under the limaçon with its loop removed. -/
theorem encard_preimage_limaconOval_le_one (p : EuclideanSpace ℝ (Fin 2)) :
    (limaconOval ⁻¹' {p}).encard ≤ 1 :=
  Set.encard_le_one_iff.2 fun _ _ ha hb => injective_limaconOval (ha.trans hb.symm)

/-- Every point of the plane has at most two preimages under the limaçon. -/
theorem encard_preimage_limacon_le (p : EuclideanSpace ℝ (Fin 2)) :
    (limacon ⁻¹' {p}).encard ≤ 2 := by
  rcases (limacon ⁻¹' {p}).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h]
    simp
  · have hsub : limacon ⁻¹' {p} ⊆ {z, z⁻¹} := fun w hw => by
      by_cases hzw : z = w
      · exact Or.inl hzw.symm
      · exact Or.inr (limacon_eq_imp (hz.trans hw.symm) hzw).2
    refine (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans ?_)
    rw [Set.encard_singleton, one_add_one_eq_two]

/-- The limaçon passes through the origin at every point of the circle with real part `-3/5`. -/
theorem limacon_eq_zero {z : Circle} (hz : (z : ℂ).re = -3 / 5) : limacon z = 0 := by
  rw [limacon, polarCurve_apply, (limaconRadius_eq_zero_iff _).2 hz, zero_smul, map_zero]

/-- The limaçon is not injective: it passes twice through the origin. -/
theorem exists_limacon_eq : ∃ x y : Circle, x ≠ y ∧ limacon x = limacon y := by
  have h : (-3 / 5 : ℂ) + 4 / 5 * Complex.I ∈ Submonoid.unitSphere ℂ := by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) = -3 / 5 + 4 / 5 * Complex.I := ⟨⟨_, h⟩, rfl⟩
  have hre : (z : ℂ).re = -3 / 5 := by
    rw [hz]
    simp
  refine ⟨z, z⁻¹, fun h0 => ?_, ?_⟩
  · have h1 := congrArg (fun w : Circle => (w : ℂ).im) h0
    simp only [Circle.coe_inv_eq_conj, Complex.conj_im, hz] at h1
    norm_num at h1
  · rw [limacon_eq_zero hre, limacon_eq_zero (by rw [Circle.coe_inv_eq_conj, Complex.conj_re, hre])]

/-- At its double point the limaçon crosses itself transversely: the images of its two
differentials span the plane. -/
theorem range_sup_range_limacon {x y : Circle} (hxy : x ≠ y) (h : limacon x = limacon y) :
    LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) limacon x).toLinearMap ⊔
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) limacon y).toLinearMap = ⊤ := by
  obtain ⟨hx, rfl⟩ := limacon_eq_imp h hxy
  have hy : (x : ℂ).im ≠ 0 := im_ne_zero_of_re_eq hx
  rw [range_sup_range_eq_top_iff]
  unfold velocityDet
  rw [limacon, velocity_polarCurve, velocity_polarCurve]
  simp only [planeEquiv_apply_zero, planeEquiv_apply_one, deriv_limaconRadius,
    Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im, hx,
    (limaconRadius_eq_zero_iff _).2 rfl, zero_smul, add_zero, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h3 : (x : ℂ).im ^ 3 ≠ 0 := pow_ne_zero 3 hy
  intro h0
  apply h3
  linear_combination (-3 / 10 : ℝ) * h0

/-- The images of two linear maps of the line into the plane do not meet in the whole plane. -/
theorem range_inf_range_ne_top
    (A B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.range A.toLinearMap ⊓ LinearMap.range B.toLinearMap ≠ ⊤ := by
  intro h
  have h1 : LinearMap.range A.toLinearMap = ⊤ := top_le_iff.1 (h ▸ inf_le_left)
  have h2 := LinearMap.finrank_range_le A.toLinearMap
  rw [h1, finrank_top] at h2
  simp at h2

end ClosedCurve
