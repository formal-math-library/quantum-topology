/-
The Bochner terms in the chart of the sphere at infinity.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.BochnerJet
import Canon.Lemmas.Riemannian.Surgery.Width.InversionJet

/-!
# The Bochner terms in the two charts of the sphere

A two-jet at `w ≠ 0` in one chart is a two-jet at `1 / w` in the other.  The energy density
against the round area does not change, and the tension, the defects and the curvature term
against the square of the round density do not either, so the Bochner margin changes like a
density of area.

* `Riemannian.Width.IsJetInverse`: the relation between the two jets.
* `Riemannian.Width.jetEnergy_inv`, `tensionSq_inv`, `defectSq_inv`, `jetCurvature_inv`,
  `bochnerMargin_inv`: the transformation laws.
-/

open Complex

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ} {k δ : ℝ} {w : ℂ} {x : E}
  {P P' : ℂ →L[ℝ] E} {H H' : ℂ →L[ℝ] ℂ →L[ℝ] E}

/-- The jet `(P', H')` at `1 / w` is the jet `(P, H)` at `w` read in the other chart. -/
structure IsJetInverse (w : ℂ) (P P' : ℂ →L[ℝ] E) (H H' : ℂ →L[ℝ] ℂ →L[ℝ] E) : Prop where
  /-- The first derivative. -/
  first : ∀ a, P' a = P (a * -w ^ 2)
  /-- The second derivative. -/
  second : ∀ a b, H' a b = H (a * -w ^ 2) (b * -w ^ 2) + P (a * b * (2 * w ^ 3))

omit [FiniteDimensional ℝ E] in
/-- The jets of a map of the sphere in its two charts are related so. -/
theorem isJetInverse_of_eq {u v : ℂ → E} (hv : ContDiff ℝ 2 v) (huv : ∀ z ≠ 0, u z = v z⁻¹)
    (hw : w ≠ 0) :
    IsJetInverse w (fderiv ℝ v w) (fderiv ℝ u w⁻¹) (fderiv ℝ (fderiv ℝ v) w)
      (fderiv ℝ (fderiv ℝ u) w⁻¹) where
  first a := by
    rw [fderiv_comp_inv hv huv (inv_ne_zero hw), inv_inv, inv_pow, inv_inv]
  second a b := by
    rw [fderiv_fderiv_comp_inv hv huv (inv_ne_zero hw), inv_inv, inv_pow, inv_inv, inv_pow,
      div_inv_eq_mul]

omit [FiniteDimensional ℝ E] in
/-- A linear map on a complex multiple. -/
theorem apply_eq_re_im (L : ℂ →L[ℝ] E) (p : ℂ) : L p = p.re • L 1 + p.im • L I := by
  conv_lhs => rw [show p = p.re • (1 : ℂ) + p.im • I by simp]
  rw [map_add, map_smul, map_smul]

omit [FiniteDimensional ℝ E] in
/-- The first derivative in the other chart, on the two standard vectors. -/
theorem first_one_I (hP : ∀ a, P' a = P (a * -w ^ 2)) :
    P' 1 = (-w ^ 2).re • P 1 + (-w ^ 2).im • P I ∧
      P' I = (-(-w ^ 2).im) • P 1 + (-w ^ 2).re • P I := by
  rw [hP, hP, one_mul, apply_eq_re_im P, apply_eq_re_im P (I * -w ^ 2)]
  simp [Complex.mul_re, Complex.mul_im]

/-- The square of the round density in the other chart. -/
theorem roundDensity_inv_sq (hw : w ≠ 0) :
    roundDensity w⁻¹ = normSq (-w ^ 2) * roundDensity w := by
  rw [roundDensity_inv hw, normSq_neg, map_pow]

omit [FiniteDimensional ℝ E] in
/-- The energy density against the round area does not depend on the chart. -/
theorem jetEnergy_inv (hs : ∀ a b, G x a b = G x b a) (hw : w ≠ 0)
    (hP : ∀ a, P' a = P (a * -w ^ 2)) :
    jetEnergy G w⁻¹ x P' = jetEnergy G w x P := by
  have hr := roundDensity_pos w
  have hn : 0 < normSq (-w ^ 2) := normSq_pos.2 (by simpa using hw)
  obtain ⟨h1, hI⟩ := first_one_I hP
  rw [jetEnergy, jetEnergy, roundDensity_inv_sq hw, h1, hI, div_eq_div_iff (by positivity)
    (by positivity), Complex.normSq_apply]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs (P I) (P 1)]
  ring

/-- The curvature term in the other chart. -/
theorem jetCurvature_inv {U : Set E} (hG : IsMetricOn G U) (hx : x ∈ U)
    (hP : ∀ a, P' a = P (a * -w ^ 2)) :
    jetCurvature G x P' = normSq (-w ^ 2) ^ 2 * jetCurvature G x P := by
  obtain ⟨h1, hI⟩ := first_one_I hP
  have hswap := fun a b => hG.apply_curvature_swap hx a b
  have hself : ∀ a b : E, G x (curvature G x a b a) a = 0 := fun a b => by
    have := hswap a b a a; linarith
  have hself' : ∀ a b : E, G x (curvature G x a b b) b = 0 := fun a b => by
    have := hswap a b b b; linarith
  rw [jetCurvature, jetCurvature, h1, hI, Complex.normSq_apply]
  set r := (-w ^ 2).re
  set s := (-w ^ 2).im
  set X := P 1
  set Y := P I
  have hR : ∀ c, curvature G x (r • X + s • Y) ((-s) • X + r • Y) c =
      (r * r + s * s) • curvature G x X Y c := fun c => by
    simp only [hG.curvature_eq hx, map_add, map_smul, add_apply, smul_apply]
    module
  have hlin : ∀ c d, curvature G x X Y ((-s) • c + r • d) =
      (-s) • curvature G x X Y c + r • curvature G x X Y d := fun c d => by
    simp only [hG.curvature_eq hx, map_add, map_smul]
    module
  rw [hR, hlin]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hself X Y, hself' X Y,
    hswap X Y X Y]
  ring

/-- The covariant second derivative in the other chart. -/
theorem jetHessian_inv (h : IsJetInverse w P P' H H') (a b : ℂ) :
    jetHessian G x P' H' a b =
      jetHessian G x P H (a * -w ^ 2) (b * -w ^ 2) + P (a * b * (2 * w ^ 3)) := by
  simp only [jetHessian, h.first, h.second]
  abel

/-- The covariant second derivative on complex multiples of the standard vectors. -/
theorem jetHessian_mul (hs : ∀ y a b, G y a b = G y b a) (hH : ∀ a b, H a b = H b a) (p q : ℂ) :
    jetHessian G x P H p q = (p.re * q.re) • jetHessian G x P H 1 1 +
      (p.re * q.im + p.im * q.re) • jetHessian G x P H 1 I +
      (p.im * q.im) • jetHessian G x P H I I := by
  have hc : jetHessian G x P H I 1 = jetHessian G x P H 1 I := jetHessian_comm hs hH I 1
  let L : ℂ →L[ℝ] ℂ →L[ℝ] E := H + (christoffelCLM G x).bilinearComp P P
  have hL : ∀ a b, L a b = jetHessian G x P H a b := fun a b => rfl
  simp only [← hL] at hc ⊢
  conv_lhs => rw [show p = p.re • (1 : ℂ) + p.im • I by simp,
    show q = q.re • (1 : ℂ) + q.im • I by simp]
  simp only [map_add, map_smul, add_apply, smul_apply, hc]
  module

/-- The tension in the other chart. -/
theorem jetTension_inv (hs : ∀ y a b, G y a b = G y b a) (hH : ∀ a b, H a b = H b a)
    (h : IsJetInverse w P P' H H') :
    jetTension G x P' H' = normSq (-w ^ 2) • jetTension G x P H := by
  rw [jetTension, jetTension, jetHessian_inv h, jetHessian_inv h, jetHessian_mul hs hH,
    jetHessian_mul hs hH (I * _), one_mul, one_mul, one_mul, I_mul_I, neg_one_mul, map_neg,
    Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  module

/-- The squared length of the tension in the other chart. -/
theorem tensionSq_inv (hs : ∀ y a b, G y a b = G y b a) (hH : ∀ a b, H a b = H b a)
    (h : IsJetInverse w P P' H H') :
    tensionSq G x P' H' = normSq (-w ^ 2) ^ 2 * tensionSq G x P H := by
  simp only [tensionSq, jetTension_inv hs hH h, map_smul, smul_apply, smul_eq_mul]
  ring

/-- The derivative of the logarithm of the round density in the other chart, as a complex
number. -/
theorem roundLogDeriv_inv (hw : w ≠ 0) :
    2 * (2 * w ^ 3) - -w ^ 2 * ((roundLogDeriv w⁻¹ 1 : ℂ) - I * roundLogDeriv w⁻¹ I) =
      -((-w ^ 2) ^ 2 * ((roundLogDeriv w 1 : ℂ) - I * roundLogDeriv w I)) := by
  have hl : ∀ z : ℂ, (roundLogDeriv z 1 : ℂ) - I * roundLogDeriv z I =
      -4 * (starRingEnd ℂ) z / (1 + (normSq z : ℂ)) := fun z => by
    have h1 : (1 + (normSq z : ℂ)) ≠ 0 := by
      have := normSq_nonneg z
      norm_cast
      positivity
    simp only [roundLogDeriv, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    push_cast
    rw [eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h1]
    conv_rhs => rw [show (starRingEnd ℂ) z = (z.re : ℂ) - z.im * I by
      apply Complex.ext <;> simp]
    ring
  rw [hl, hl, map_inv₀, Complex.normSq_inv]
  have h0 : (normSq w : ℂ) = (starRingEnd ℂ) w * w := normSq_eq_conj_mul_self
  have hc : (starRingEnd ℂ) w ≠ 0 := by simpa using hw
  have h1 : (1 + (normSq w : ℂ)) ≠ 0 := by
    have := normSq_nonneg w
    norm_cast
    positivity
  have h2 : 1 + w * (starRingEnd ℂ) w ≠ 0 := by rw [mul_comm, ← h0]; exact h1
  push_cast
  rw [h0, show 1 + ((starRingEnd ℂ) w * w)⁻¹ =
    (1 + w * (starRingEnd ℂ) w) / ((starRingEnd ℂ) w * w) by field_simp; ring,
    show 1 + (starRingEnd ℂ) w * w = 1 + w * (starRingEnd ℂ) w by ring, div_div_eq_mul_div]
  field_simp
  ring

/-- The two defects in the other chart. -/
theorem defect_inv (hs : ∀ y a b, G y a b = G y b a) (hH : ∀ a b, H a b = H b a) (hw : w ≠ 0)
    (h : IsJetInverse w P P' H H') :
    defectFst G w⁻¹ x P' H' = ((-w ^ 2) ^ 2).re • defectFst G w x P H +
        ((-w ^ 2) ^ 2).im • defectSnd G w x P H ∧
      defectSnd G w⁻¹ x P' H' = (-((-w ^ 2) ^ 2).im) • defectFst G w x P H +
        ((-w ^ 2) ^ 2).re • defectSnd G w x P H := by
  obtain ⟨h1, hI⟩ := first_one_I h.first
  have hid := roundLogDeriv_inv hw
  set p := -w ^ 2
  set c := 2 * w ^ 3
  have hA : jetHessian G x P' H' 1 1 = jetHessian G x P H p p + P c := by
    rw [jetHessian_inv h]; simp [p, c]
  have hB : jetHessian G x P' H' I I = jetHessian G x P H (I * p) (I * p) - P c := by
    rw [jetHessian_inv h, I_mul_I, neg_one_mul, map_neg]; simp [p, c, sub_eq_add_neg]
  have hC : jetHessian G x P' H' 1 I = jetHessian G x P H p (I * p) + P (I * c) := by
    rw [jetHessian_inv h]; simp [p, c]
  have hre := congrArg Complex.re hid
  have him := congrArg Complex.im hid
  rw [sq p] at hre him ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat] at hre him
  simp only [defectFst, defectSnd]
  rw [hA, hB, hC, h1, hI, jetHessian_mul hs hH p p, jetHessian_mul hs hH (I * p) (I * p),
    jetHessian_mul hs hH p (I * p), apply_eq_re_im P c, apply_eq_re_im P (I * c)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  constructor
  · match_scalars <;> first | (ring1) | linarith
  · match_scalars <;> first | (ring1) | linarith

/-- The squared length of the defects in the other chart. -/
theorem defectSq_inv (hs : ∀ y a b, G y a b = G y b a) (hH : ∀ a b, H a b = H b a) (hw : w ≠ 0)
    (h : IsJetInverse w P P' H H') :
    defectSq G w⁻¹ x P' H' = normSq (-w ^ 2) ^ 2 * defectSq G w x P H := by
  obtain ⟨h1, h2⟩ := defect_inv (x := x) hs hH hw h
  rw [defectSq, defectSq, h1, h2, ← map_pow, Complex.normSq_apply]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hs x (defectSnd G w x P H) (defectFst G w x P H)]
  ring

/-- The margin changes like a density of area. -/
theorem bochnerMargin_inv {U : Set E} (hG : IsMetricOn G U) (hx : x ∈ U)
    (hs : ∀ y a b, G y a b = G y b a) (hH : ∀ a b, H a b = H b a) (hw : w ≠ 0)
    (h : IsJetInverse w P P' H H') :
    bochnerMargin G k δ w⁻¹ x P' H' = normSq (-w ^ 2) * bochnerMargin G k δ w x P H := by
  have hr := roundDensity_pos w
  have hn : 0 < normSq (-w ^ 2) := normSq_pos.2 (by simpa using hw)
  rw [bochnerMargin, bochnerMargin, jetEnergy_inv (hs x) hw h.first, tensionSq_inv hs hH h,
    defectSq_inv hs hH hw h, jetCurvature_inv hG hx h.first, roundDensity_inv_sq hw]
  field_simp

end Riemannian.Width

end
