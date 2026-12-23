import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.Taming
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Radius

/-!
# Narrowed tubes

The two squeezes that narrow a tube before it is made smooth carry the open tube onto a thinner
one and scale its boundary torus, so a homeomorphism of the ambient space carries the tube onto the
narrowed one, open part to open part and boundary parameter to boundary parameter.

## Main results

* `Canon.exists_homeomorph_narrow`
-/

noncomputable section

open Set Metric Topology

namespace Canon

open SolidTorus

/-- A narrowing of the unit disc is a radial map onto the open disc of radius `r / √3`. -/
private theorem image_narrow {r : ℝ} (hr : 0 < r) :
    (fun w : ℂ => squeeze r (squeeze 1 w)) '' {w | ‖w‖ < 1} = {y | ‖y‖ < r / √3} := by
  have hform : ∀ w : ℂ, squeeze r (squeeze 1 w) = (r / √(1 + 2 * ‖w‖ ^ 2)) • w := fun w => by
    rw [squeeze_eq hr, squeeze_eq one_pos, one_mul, smul_smul]
    congr 1
    have h1 : (0 : ℝ) < √(1 + ‖w‖ ^ 2) := by positivity
    have h2 : ‖(√(1 + ‖w‖ ^ 2))⁻¹ • w‖ ^ 2 = ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
      rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg h1.le,
        Real.sq_sqrt (by positivity), inv_mul_eq_div]
    rw [h2, mul_assoc, ← mul_inv, ← Real.sqrt_mul (by positivity), div_eq_mul_inv]
    congr 3
    field_simp
    ring
  have h3 : (0 : ℝ) < √3 := by positivity
  ext y
  simp only [mem_image, mem_ofPred_eq, hform]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hs : (0 : ℝ) < √(1 + 2 * ‖w‖ ^ 2) := by positivity
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_lt_div_iff₀ hs h3, mul_assoc, mul_lt_mul_iff_right₀ hr]
    refine (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    nlinarith [norm_nonneg w]
  · intro hy
    have hy2 : ‖y‖ ^ 2 * 3 < r ^ 2 := by
      have := (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).2
        ((lt_div_iff₀ h3).1 hy)
      rwa [mul_pow, Real.sq_sqrt (by norm_num)] at this
    have hd : 0 < r ^ 2 - 2 * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
    have hsd : (0 : ℝ) < √(r ^ 2 - 2 * ‖y‖ ^ 2) := by positivity
    have hw : ‖(√(r ^ 2 - 2 * ‖y‖ ^ 2))⁻¹ • y‖ ^ 2 = ‖y‖ ^ 2 / (r ^ 2 - 2 * ‖y‖ ^ 2) := by
      rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg hsd.le,
        Real.sq_sqrt hd.le, inv_mul_eq_div]
    refine ⟨(√(r ^ 2 - 2 * ‖y‖ ^ 2))⁻¹ • y, ?_, ?_⟩
    · refine (pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 ?_
      rw [hw, one_pow, div_lt_one hd]
      linarith
    · rw [hw, smul_smul]
      have : 1 + 2 * (‖y‖ ^ 2 / (r ^ 2 - 2 * ‖y‖ ^ 2)) = r ^ 2 / (r ^ 2 - 2 * ‖y‖ ^ 2) := by
        field_simp
        ring
      rw [this, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
      convert one_smul ℝ y using 2
      field_simp

/-- A homeomorphism of the space carries a tube onto the narrowed tube, on the open part and on
the boundary torus. -/
theorem exists_homeomorph_narrow {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : Circle × ℂ → X} (hf : IsOpenEmbedding f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ H : X ≃ₜ X,
      H '' ((fun p : SolidTorus => f (p.1, p.2)) '' openPart) =
        (fun p : SolidTorus => f (squeezeTube r (squeezeTube 1 (p.1, p.2)))) '' openPart ∧
      ∀ t, H (f ((boundaryMap t).1, ((boundaryMap t).2 : ℂ))) =
        f (squeezeTube r (squeezeTube 1 ((boundaryMap t).1, ((boundaryMap t).2 : ℂ)))) := by
  set s : ℝ := r / √3
  have h3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have hs : 0 < s := div_pos hr (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 (hr1.trans h3)
  obtain ⟨H, hH, -⟩ := exists_homeomorph_knotExterior_radius hf hs hs1
  refine ⟨H, ?_, fun t => ?_⟩
  · rw [image_image]
    ext x
    simp only [mem_image, hH]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : ‖(s : ℂ) * p.2‖ < r / √3 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
        exact mul_lt_of_lt_one_right hs hp
      obtain ⟨w, hw, e⟩ := (image_narrow hr).ge hp'
      exact ⟨(p.1, ⟨w, mem_closedBall_zero_iff.2 (le_of_lt hw)⟩), hw,
        congrArg f (Prod.ext rfl e)⟩
    · rintro ⟨p, hp, rfl⟩
      have hy : ‖squeeze r (squeeze 1 p.2)‖ < s := (image_narrow hr).le ⟨p.2, hp, rfl⟩
      have hn : ‖(s : ℂ)⁻¹ * squeeze r (squeeze 1 p.2)‖ < 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, inv_mul_lt_one₀ hs]
        exact hy
      exact ⟨(p.1, ⟨_, mem_closedBall_zero_iff.2 hn.le⟩), hn,
        congrArg f (Prod.ext rfl (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hs.ne') _))⟩
  · refine (hH _).trans (congrArg f (Prod.ext rfl ?_))
    have h2 : ‖(√2)⁻¹ • ((boundaryMap t).2 : ℂ)‖ = (√2)⁻¹ := by
      rw [norm_smul, show ‖((boundaryMap t).2 : ℂ)‖ = 1 from Circle.norm_coe _, mul_one,
        Real.norm_of_nonneg (by positivity)]
    show (s : ℂ) * _ = squeeze r (squeeze 1 _)
    rw [squeeze_eq one_pos, show ‖((boundaryMap t).2 : ℂ)‖ = 1 from Circle.norm_coe _, one_pow,
      one_mul, show (1 : ℝ) + 1 = 2 by norm_num, squeeze_eq hr, h2, smul_smul, ← Complex.real_smul]
    congr 1
    rw [inv_pow, Real.sq_sqrt (by norm_num), mul_assoc, ← mul_inv, ← Real.sqrt_mul (by norm_num),
      show ((1 : ℝ) + 2⁻¹) * 2 = 3 by norm_num]
    rfl

end Canon

end
