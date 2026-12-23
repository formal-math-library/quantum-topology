/-
A scaled Gagliardo–Nirenberg inequality on Euclidean space.
-/
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A scaled Gagliardo–Nirenberg inequality

For `n ≥ 1` there is an exponent `q > 2` such that a compactly supported `C¹` function `h` on `ℝⁿ`
satisfies, at every scale `τ > 0`,
`(∫ |h|^q)^(2/q) ≤ C τ^(-n(1/2 - 1/q)) (τ ∫ |dh|² + ∫ h²)`.

* `Riemannian.Entropy.integral_abs_fderiv_sq_le`: the `L¹` norm of `d(h²)` at the scale `τ`.
* `Riemannian.Entropy.exists_gagliardoNirenberg`: the inequality, from the inequality of
  Gagliardo, Nirenberg and Sobolev for `h²` if `n ≥ 2` and from `h² ≤ ∫ |(h²)'|` if `n = 1`.
-/

open MeasureTheory Module
open scoped ENNReal NNReal

namespace Riemannian.Entropy

variable {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ} {τ : ℝ}

/-- The `L¹` norm of `d(h²)` is at most `τ^(-1/2) (τ ∫ |dh|² + ∫ h²)`. -/
theorem integral_abs_fderiv_sq_le (hh : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (hτ : 0 < τ) :
    ∫ y, ‖fderiv ℝ (fun z => h z * h z) y‖ ≤
      τ ^ (-(1 / 2) : ℝ) * (τ * (∫ y, ‖fderiv ℝ h y‖ ^ 2) + ∫ y, h y ^ 2) := by
  have hcd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hd2 : Integrable (fun y => ‖fderiv ℝ h y‖ ^ 2) :=
    (hcd.norm.pow 2).integrable_of_hasCompactSupport
      ((hs.fderiv ℝ).mono fun y hy h0 => hy (by simp [h0]))
  have hh2 : Integrable (fun y => h y ^ 2) :=
    (hh.continuous.pow 2).integrable_of_hasCompactSupport
      (hs.mono fun y hy h0 => hy (by simp [h0]))
  have hf : Integrable (fun y => ‖fderiv ℝ (fun z => h z * h z) y‖) :=
    ((hh.mul hh).continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport
      (((hs.mul_left (f := h)).fderiv ℝ).norm)
  refine (integral_mono hf (((hd2.const_mul τ).add hh2).const_mul (τ ^ (-(1 / 2) : ℝ)))
    fun y => ?_).trans_eq ?_
  · have hd := hh.differentiable one_ne_zero y
    rw [Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow]
    simp only [Pi.add_apply, fderiv_fun_mul hd hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hs0 : 0 < √τ := Real.sqrt_pos.2 hτ
    rw [le_inv_mul_iff₀ hs0]
    nlinarith [sq_nonneg (√τ * ‖fderiv ℝ h y‖ - |h y|), Real.sq_sqrt hτ.le, sq_abs (h y)]
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hd2.const_mul τ) hh2, integral_const_mul]

/-- On the line the square of a compactly supported function is at most the integral of the norm
of the derivative of its square. -/
theorem sq_le_integral_abs_fderiv_sq {h : EuclideanSpace ℝ (Fin 1) → ℝ} (hh : ContDiff ℝ 1 h)
    (hs : HasCompactSupport h) (x : EuclideanSpace ℝ (Fin 1)) :
    h x * h x ≤ ∫ y, ‖fderiv ℝ (fun z => h z * h z) y‖ := by
  let L : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z => h z * h z with hfdef
  have hfc : ContDiff ℝ 1 f := hh.mul hh
  have hgc : ContDiff ℝ 1 (f ∘ L) := hfc.comp L.toContinuousLinearEquiv.contDiff
  have hgs : HasCompactSupport (f ∘ L) :=
    (hs.mul_left (f := h)).comp_homeomorph L.toHomeomorph
  have hd : ∀ t, ‖deriv (f ∘ L) t‖ ≤ ‖fderiv ℝ f (L t)‖ := fun t => by
    have h1 : HasDerivAt (f ∘ L) (fderiv ℝ f (L t) (L 1)) t :=
      ((hfc.differentiable one_ne_zero (L t)).hasFDerivAt).comp_hasDerivAt t
        (L.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt)
    rw [h1.deriv]
    simpa using (fderiv ℝ f (L t)).le_opNorm (L 1)
  have hint : Integrable (fun y => ‖fderiv ℝ f y‖) :=
    (hfc.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport
      ((hs.mul_left (f := h)).fderiv ℝ).norm
  have hint' : Integrable (fun t => ‖fderiv ℝ f (L t)‖) :=
    L.measurePreserving.integrable_comp_of_integrable hint
  calc f x = (f ∘ L) (L.symm x) := by simp
    _ = ∫ t in Set.Iic (L.symm x), deriv (f ∘ L) t :=
        (HasCompactSupport.integral_Iic_deriv_eq hgc hgs _).symm
    _ ≤ ∫ t in Set.Iic (L.symm x), ‖fderiv ℝ f (L t)‖ :=
        setIntegral_mono ((hgc.continuous_deriv le_rfl).integrable_of_hasCompactSupport
          hgs.deriv).integrableOn hint'.integrableOn fun t => (le_abs_self _).trans (hd t)
    _ ≤ ∫ t, ‖fderiv ℝ f (L t)‖ :=
        setIntegral_le_integral hint' (Filter.Eventually.of_forall fun t => norm_nonneg _)
    _ = ∫ y, ‖fderiv ℝ f y‖ :=
        L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
          (fun y => ‖fderiv ℝ f y‖)

/-- The inequality in dimension one, with `q = 4`. -/
theorem gagliardoNirenberg_one {h : EuclideanSpace ℝ (Fin 1) → ℝ} (hh : ContDiff ℝ 1 h)
    (hs : HasCompactSupport h) (hτ : 0 < τ) :
    (∫ y, |h y| ^ (4 : ℝ)) ^ (2 / 4 : ℝ) ≤
      τ ^ (-(1 / 4) : ℝ) * (τ * (∫ y, ‖fderiv ℝ h y‖ ^ 2) + ∫ y, h y ^ 2) := by
  set X := τ * (∫ y, ‖fderiv ℝ h y‖ ^ 2) + ∫ y, h y ^ 2 with hX
  have hB : 0 ≤ ∫ y, h y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hA : 0 ≤ τ * ∫ y, ‖fderiv ℝ h y‖ ^ 2 :=
    mul_nonneg hτ.le (integral_nonneg fun y => sq_nonneg _)
  have hX0 : 0 ≤ X := by linarith
  have hh2 : Integrable (fun y => h y ^ 2) :=
    (hh.continuous.pow 2).integrable_of_hasCompactSupport
      (hs.mono fun y hy h0 => hy (by simp [h0]))
  have h4 : ∫ y, |h y| ^ (4 : ℝ) ≤ τ ^ (-(1 / 2) : ℝ) * X * X := by
    calc ∫ y, |h y| ^ (4 : ℝ) ≤ ∫ y, τ ^ (-(1 / 2) : ℝ) * X * h y ^ 2 := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => by positivity)
            (hh2.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
          have h1 := (sq_le_integral_abs_fderiv_sq hh hs y).trans
            (integral_abs_fderiv_sq_le hh hs hτ)
          calc |h y| ^ (4 : ℝ) = h y * h y * h y ^ 2 := by
                rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                  show 4 = 2 * 2 from rfl, pow_mul, sq_abs]
                ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = τ ^ (-(1 / 2) : ℝ) * X * ∫ y, h y ^ 2 := integral_const_mul _ _
      _ ≤ τ ^ (-(1 / 2) : ℝ) * X * X :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc (∫ y, |h y| ^ (4 : ℝ)) ^ (2 / 4 : ℝ)
      ≤ (τ ^ (-(1 / 2) : ℝ) * X * X) ^ (2 / 4 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun y => by positivity) h4 (by norm_num)
    _ = τ ^ (-(1 / 4) : ℝ) * X := by
        rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hτ.le,
          show (2 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_mul_self hX0]
        norm_num

/-- The inequality in dimension at least two, with `q = 2n/(n - 1)`: the inequality of Gagliardo,
Nirenberg and Sobolev applied to `h²`. -/
theorem exists_gagliardoNirenberg_two_le {p : ℝ} (hp : Real.HolderConjugate (n : ℝ) p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∀ h : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 h → HasCompactSupport h →
        (∫ y, |h y| ^ (2 * p)) ^ (2 / (2 * p)) ≤
          C * τ ^ (-(1 / 2) : ℝ) * (τ * (∫ y, ‖fderiv ℝ h y‖ ^ 2) + ∫ y, h y ^ 2) := by
  have hp0 : 0 < p := hp.symm.pos
  set c := lintegralPowLePowLIntegralFDerivConst
    (volume : Measure (EuclideanSpace ℝ (Fin n))) p with hc
  refine ⟨(c : ℝ) ^ p⁻¹, by positivity, fun τ hτ h hh hs => ?_⟩
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun z => h z * h z with hfdef
  have hfc : ContDiff ℝ 1 f := hh.mul hh
  have hfs : HasCompactSupport f := hs.mul_left (f := h)
  have hI : Integrable (fun y => ‖fderiv ℝ f y‖) :=
    (hfc.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport (hfs.fderiv ℝ).norm
  have hI0 : 0 ≤ ∫ y, ‖fderiv ℝ f y‖ := integral_nonneg fun y => norm_nonneg _
  have hL : Integrable (fun y => ‖f y‖ ^ p) :=
    (hfc.continuous.norm.rpow_const fun _ => Or.inr hp0.le).integrable_of_hasCompactSupport
      (hfs.norm.comp_left (g := fun r : ℝ => r ^ p) (Real.zero_rpow hp0.ne'))
  have key : ∫ y, ‖f y‖ ^ p ≤ c * (∫ y, ‖fderiv ℝ f y‖) ^ p := by
    have hg := lintegral_pow_le_pow_lintegral_fderiv
      (volume : Measure (EuclideanSpace ℝ (Fin n))) hfc hfs
      (p := p) (by rwa [finrank_euclideanSpace_fin])
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal hL (Filter.Eventually.of_forall fun y => by positivity),
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hI0 hp0.le,
      ofReal_integral_norm_eq_lintegral_enorm
        ((hfc.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hfs.fderiv ℝ)),
      ENNReal.ofReal_coe_nnreal]
    convert! hg using 3 with y
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  have hexp : (2 : ℝ) / (2 * p) = p⁻¹ := by field_simp
  have hpow : ∀ y, |h y| ^ (2 * p) = ‖f y‖ ^ p := fun y => by
    rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, Real.norm_eq_abs, hfdef]
    simp [sq, abs_mul]
  calc (∫ y, |h y| ^ (2 * p)) ^ (2 / (2 * p)) = (∫ y, ‖f y‖ ^ p) ^ p⁻¹ := by
        simp only [hpow, hexp]
    _ ≤ ((c : ℝ) * (∫ y, ‖fderiv ℝ f y‖) ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg fun y => by positivity) key (inv_nonneg.2 hp0.le)
    _ = (c : ℝ) ^ p⁻¹ * ∫ y, ‖fderiv ℝ f y‖ := by
        rw [Real.mul_rpow c.coe_nonneg (by positivity), Real.rpow_rpow_inv hI0 hp0.ne']
    _ ≤ (c : ℝ) ^ p⁻¹ * (τ ^ (-(1 / 2) : ℝ) *
          (τ * (∫ y, ‖fderiv ℝ h y‖ ^ 2) + ∫ y, h y ^ 2)) :=
        mul_le_mul_of_nonneg_left (integral_abs_fderiv_sq_le hh hs hτ) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- For `n ≥ 1` there are `q > 2` and `C` such that every compactly supported `C¹` function `h`
satisfies `(∫ |h|^q)^(2/q) ≤ C τ^(-n(1/2 - 1/q)) (τ ∫ |dh|² + ∫ h²)` at every scale `τ > 0`. -/
theorem exists_gagliardoNirenberg (hn : 1 ≤ n) :
    ∃ q : ℝ, 2 < q ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ →
      ∀ h : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 h → HasCompactSupport h →
        (∫ y, |h y| ^ q) ^ (2 / q) ≤ C * τ ^ (-((n : ℝ) * (1 / 2 - 1 / q))) *
          (τ * (∫ y, ‖fderiv ℝ h y‖ ^ 2) + ∫ y, h y ^ 2) := by
  obtain rfl | hn' := hn.eq_or_lt'
  · refine ⟨4, by norm_num, 1, zero_le_one, fun τ hτ h hh hs => ?_⟩
    convert! gagliardoNirenberg_one hh hs hτ using 1
    norm_num
  · have h1 : (1 : ℝ) < n := by exact_mod_cast hn'
    have hp : Real.HolderConjugate (n : ℝ) ((n : ℝ).conjExponent) :=
      Real.HolderConjugate.conjExponent h1
    obtain ⟨C, hC, hCb⟩ := exists_gagliardoNirenberg_two_le hp
    have hθ : (n : ℝ) * (1 / 2 - 1 / (2 * (n : ℝ).conjExponent)) = 1 / 2 := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      rw [Real.conjExponent]
      field_simp
      ring
    refine ⟨2 * (n : ℝ).conjExponent, by linarith [hp.symm.lt], C, hC, fun τ hτ h hh hs => ?_⟩
    rw [hθ]
    exact hCb τ hτ h hh hs

end Riemannian.Entropy
