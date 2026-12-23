/-
The derivatives in the linearised equations near a line of zeros.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.PlaneInequalities
import Canon.Lemmas.SeibergWitten.ZeroLine.Potential
import Canon.Lemmas.SeibergWitten.ZeroLine.PotentialBounds

/-!
# Derivatives in the linearised equations

Let `x`, `y` be pairs of functions with compact support on the plane, and `S (x, y)` the linearised
equations at a solution along a line of zeros. The derivatives of `x` and `y` are bounded by
`S (x, y)` and by `x` and `y₁` with the weight `growth`. If `x` is odd and `y` is even, then so is
the quotient of the variation of `α β̄` by `z`, by Hardy's inequality.

## Main results

* `SeibergWitten.ZeroLine.integral_productVariation_div_le`: Hardy's inequality.
* `SeibergWitten.ZeroLine.integral_norm_fderiv_apply_le`: the bound of the derivatives.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ c l : ℝ} {m z : ℂ} {g : ℂ → ℝ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)}

theorem contDiff_growth (hl : 0 < l) (m : ℂ) : ContDiff ℝ ∞ (growth l m) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sqrt fun z => by positivity

/-- The derivative of the growth. -/
theorem wirtingerBar_growth (hl : 0 < l) (m z : ℂ) :
    2 * growth l m z * wirtingerBar (fun w => (growth l m w : ℂ)) z = ‖m‖ ^ 2 * z := by
  have hd : DifferentiableAt ℝ (fun w => (growth l m w : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z ((contDiff_growth hl m).differentiable (by simp) z)
  have h1 : (fun w => (growth l m w : ℂ) * growth l m w) =
      fun w => (l : ℂ) ^ 2 + ‖m‖ ^ 2 * (w * conj w) := funext fun w => by
    rw [← sq, mul_conj']
    exact_mod_cast growth_sq l m w
  have h2 := congrFun (congrArg wirtingerBar h1) z
  have hid := wirtinger_of_differentiableAt (f := fun w : ℂ => w) (z := z) differentiableAt_fun_id
  have hw : DifferentiableAt ℝ (fun w : ℂ => w) z := differentiableAt_fun_id
  have hwc : DifferentiableAt ℝ (fun w : ℂ => conj w) z := conjCLE.differentiableAt
  rw [(wirtinger_mul hd hd).2, (wirtinger_add (differentiableAt_const _)
    ((hw.fun_mul hwc).const_mul _)).2, (wirtinger_const_mul _ (hw.fun_mul hwc)).2,
    (wirtinger_mul hw hwc).2, (wirtinger_conj hw).2, hid.1, hid.2,
    (wirtinger_of_differentiableAt (differentiableAt_const _)).2, deriv_id''] at h2
  simp only [map_one, zero_mul, mul_one, zero_add] at h2
  linear_combination h2

theorem norm_wirtingerBar_growth_le (hl : 0 < l) (m z : ℂ) :
    ‖2 * wirtingerBar (fun w => (growth l m w : ℂ)) z‖ ≤ ‖m‖ := by
  have hG := hl.trans_le (le_growth l m z)
  have h1 := congrArg norm (wirtingerBar_growth hl m z)
  rw [mul_right_comm, norm_mul, norm_mul (_ ^ 2), norm_pow, norm_real, norm_real, norm_norm,
    Real.norm_of_nonneg hG.le] at h1
  refine le_of_mul_le_mul_right (h1.trans_le ?_) hG
  rw [sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (norm_nonneg m)
  rw [mul_pow]
  exact le_add_of_nonneg_left (sq_nonneg l)

/-- The inverse root of the growth. -/
private theorem exists_root (hl : 0 < l) (m : ℂ) : ∃ σ : ℂ → ℝ, ContDiff ℝ ∞ σ ∧
    (∀ z, σ (-z) = σ z) ∧ ∀ z, σ z ^ 2 * growth l m z = 1 ∧
      growth l m z ^ 3 * ‖2 * wirtingerBar (fun w => (σ w : ℂ)) z‖ ^ 2 ≤ ‖m‖ ^ 2 := by
  have hG (z : ℂ) := hl.trans_le (le_growth l m z)
  obtain ⟨σ, hs, he, h1⟩ : ∃ σ : ℂ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ z, σ (-z) = σ z) ∧
      ∀ z, σ z ^ 2 * growth l m z = 1 :=
    ⟨fun z => (√(growth l m z))⁻¹, ((contDiff_growth hl m).sqrt fun z => (hG z).ne').inv
      fun z => (Real.sqrt_pos.2 (hG z)).ne', fun z => by simp [growth], fun z => by
        rw [inv_pow, Real.sq_sqrt (hG z).le, inv_mul_cancel₀ (hG z).ne']⟩
  refine ⟨σ, hs, he, fun z => ⟨h1 z, ?_⟩⟩
  have hd {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : DifferentiableAt ℝ (fun w => (f w : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (hf.differentiable (by simp) z)
  have h2 : (fun w => (σ w * σ w : ℂ) * growth l m w) = fun _ => 1 := funext fun w => by
    rw [← sq]
    exact_mod_cast h1 w
  have h3 := congrFun (congrArg wirtingerBar h2) z
  rw [(wirtinger_mul ((hd hs).fun_mul (hd hs)) (hd (contDiff_growth hl m))).2,
    (wirtinger_mul (hd hs) (hd hs)).2,
    (wirtinger_of_differentiableAt (differentiableAt_const _)).2] at h3
  have h4 : (growth l m z : ℂ) * (2 * wirtingerBar (fun w => (σ w : ℂ)) z) =
      -σ z * wirtingerBar (fun w => (growth l m w : ℂ)) z := by
    have h5 : (σ z : ℂ) ≠ 0 := fun h => by
      have h6 := h1 z
      rw [ofReal_eq_zero.1 h] at h6
      norm_num at h6
    refine mul_left_cancel₀ h5 ?_
    linear_combination h3
  have h5 := congrArg norm h4
  have h6 := norm_wirtingerBar_growth_le hl m z
  rw [norm_mul, norm_mul (-_), norm_neg, norm_real, norm_real, Real.norm_of_nonneg (hG z).le] at h5
  rw [norm_mul, norm_ofNat] at h6
  have h7 : ‖wirtingerBar (fun w => (growth l m w : ℂ)) z‖ ^ 2 ≤ ‖m‖ ^ 2 := by
    gcongr
    linarith [norm_nonneg (wirtingerBar (fun w => (growth l m w : ℂ)) z)]
  refine (le_of_eq ?_).trans h7
  rw [pow_succ', mul_assoc, ← mul_pow, h5, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc,
    mul_comm (growth l m z), h1, one_mul]

theorem IsPotential.density_le (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g)
    (hl0 : 0 < l) (hc : |c| ≤ l) (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3) (z : ℂ) :
    density m g z ≤ 6 * growth l m z := by
  have h1 := h.norm_profileSection_sq_le hκ hm hl0 hc hl z
  have h2 := h.norm_betaSection_sq_le hκ hm hl0 hc hl z
  rw [density]
  linarith

/-- The derivatives of the four functions in terms of the linearised equations. -/
theorem wirtinger_eq (κ : ℝ) (m : ℂ) (g : ℂ → ℝ) (x y : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) :
    2 * wirtinger (fun w => x w 0) z = (hessian κ m g x y z).snd 0 - I * √(2 * κ) *
        (conj (profileSection g z) * x z 1 - betaSection m g z * conj (y z 1)) ∧
      2 * wirtingerBar (fun w => x w 1) z = (hessian κ m g x y z).snd 1 +
        2 * wirtingerBar (fun w => (g w : ℂ)) z * x z 1 + I * √(2 * κ) *
          (profileSection g z * x z 0 + betaSection m g z * conj (y z 0)) ∧
      2 * wirtingerBar (fun w => y w 0) z = -(hessian κ m g x y z).fst 0 +
        I * √(2 * κ) * conj (productVariation m g x y z) ∧
      2 * wirtinger (fun w => y w 1) z = -(hessian κ m g x y z).fst 1 -
        2 * conj (wirtingerBar (fun w => (g w : ℂ)) z) * y z 1 - I * √(2 * κ) *
          (profileSection g z * y z 0 - betaSection m g z * conj (x z 0)) := by
  simp only [hessian, hessianFirst, hessianSecond, adjointLinearised, linearised, bracketFirst,
    dbar, del, realConnection, productVariation]
  generalize √(2 * κ) = s
  generalize profileSection g z = α
  generalize betaSection m g z = β
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
    ring
  · simp
    linear_combination (-2 * wirtingerBar (fun w => (g w : ℂ)) z * x z 1) * I_sq
  · simp
    ring
  · simp [conj_ofNat]
    linear_combination (2 * conj (wirtingerBar (fun w => (g w : ℂ)) z) * y z 1) * I_sq

theorem norm_add_sq_le {V : Type*} [SeminormedAddGroup V] (a b : V) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans add_sq_le

theorem norm_add_add_sq_le {V : Type*} [SeminormedAddGroup V] (a b c : V) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le) 2).trans ?_
  linarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

/-- The norm of a multiple in the equations. -/
theorem norm_I_mul_sq (hκ : 0 ≤ κ) (t : ℂ) : ‖I * √(2 * κ) * t‖ ^ 2 = 2 * κ * ‖t‖ ^ 2 := by
  rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity)]

/-- The derivative of `y₀`. -/
theorem norm_wirtingerBar_apply_sq_le (hκ : 0 ≤ κ) :
    ‖2 * wirtingerBar (fun w => y w 0) z‖ ^ 2 ≤
      2 * (‖(hessian κ m g x y z).fst 0‖ ^ 2 + 2 * κ * ‖productVariation m g x y z‖ ^ 2) := by
  have h := norm_add_sq_le (-(hessian κ m g x y z).fst 0)
    (I * √(2 * κ) * conj (productVariation m g x y z))
  rwa [← (wirtinger_eq κ m g x y z).2.2.1, norm_neg, norm_I_mul_sq hκ, norm_conj] at h

theorem norm_wirtingerBar_sq_le (hg : DifferentiableAt ℝ g z) :
    ‖2 * wirtingerBar (fun w => (g w : ℂ)) z‖ ^ 2 ≤ 2 * ‖fderiv ℝ g z‖ ^ 2 := by
  have h1 (v : ℂ) : fderiv ℝ (fun w => (g w : ℂ)) z v = fderiv ℝ g z v :=
    DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp z hg.hasFDerivAt).fderiv v
  have h2 (v : ℂ) (hv : ‖v‖ = 1) : fderiv ℝ g z v ^ 2 ≤ ‖fderiv ℝ g z‖ ^ 2 :=
    sq_le_sq.2 (((fderiv ℝ g z).le_opNorm v).trans_eq (by
      rw [hv, mul_one, abs_of_nonneg (norm_nonneg _)]))
  rw [wirtingerBar, mul_div_cancel₀ _ two_ne_zero, h1, h1, mul_comm I, ← normSq_eq_norm_sq,
    normSq_add_mul_I]
  linarith [h2 1 norm_one, h2 I norm_I]

/-- The derivatives at a point. -/
private theorem sum_norm_wirtinger_sq_le (hκ : 0 ≤ κ) {W Γ : ℝ} (hW : density m g z ≤ 6 * W)
    (hΓ : ‖2 * wirtingerBar (fun w => (g w : ℂ)) z‖ ^ 2 ≤ Γ * W) :
    ‖2 * wirtinger (fun w => x w 0) z‖ ^ 2 + ‖2 * wirtingerBar (fun w => x w 1) z‖ ^ 2 +
        (‖2 * wirtingerBar (fun w => y w 0) z‖ ^ 2 + ‖2 * wirtinger (fun w => y w 1) z‖ ^ 2) ≤
      3 * ‖hessian κ m g x y z‖ ^ 2 +
        12 * κ * (‖productVariation m g x y z‖ ^ 2 + density m g z * ‖y z 0‖ ^ 2) +
          (72 * κ + 3 * Γ) * (W * (‖x z‖ ^ 2 + ‖y z 1‖ ^ 2)) := by
  obtain ⟨h1, h2, -, h4⟩ := wirtinger_eq κ m g x y z
  have e1 := norm_add_sq_le ((hessian κ m g x y z).snd 0) (-(I * √(2 * κ) *
    (conj (profileSection g z) * x z 1 - betaSection m g z * conj (y z 1))))
  have e2 := norm_add_add_sq_le ((hessian κ m g x y z).snd 1)
    (2 * wirtingerBar (fun w => (g w : ℂ)) z * x z 1) (I * √(2 * κ) *
      (profileSection g z * x z 0 + betaSection m g z * conj (y z 0)))
  have e3 := norm_wirtingerBar_apply_sq_le (m := m) (g := g) (x := x) (y := y) (z := z) hκ
  have e4 := norm_add_add_sq_le (-(hessian κ m g x y z).fst 1)
    (-(2 * conj (wirtingerBar (fun w => (g w : ℂ)) z) * y z 1)) (-(I * √(2 * κ) *
      (profileSection g z * y z 0 - betaSection m g z * conj (x z 0))))
  have h5 : ‖2 * conj (wirtingerBar (fun w => (g w : ℂ)) z)‖ =
      ‖2 * wirtingerBar (fun w => (g w : ℂ)) z‖ := by
    rw [norm_mul, norm_mul, norm_conj]
  have d1 := norm_mul_add_mul_sq_le (conj (profileSection g z)) (x z 1) (-betaSection m g z)
    (conj (y z 1))
  have d2 := norm_mul_add_mul_sq_le (profileSection g z) (x z 0) (betaSection m g z) (conj (y z 0))
  have d3 := norm_mul_add_mul_sq_le (profileSection g z) (y z 0) (-betaSection m g z)
    (conj (x z 0))
  rw [neg_mul, ← sub_eq_add_neg, norm_neg, norm_conj, norm_conj, ← density] at d1
  rw [norm_conj, ← density] at d2
  rw [neg_mul, ← sub_eq_add_neg, norm_neg, norm_conj, ← density] at d3
  rw [← sub_eq_add_neg, norm_neg, norm_I_mul_sq hκ] at e1
  rw [norm_I_mul_sq hκ, norm_mul (2 * _), mul_pow] at e2
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, norm_neg, norm_neg, norm_neg, norm_I_mul_sq hκ,
    norm_mul (2 * _), h5, mul_pow] at e4
  rw [h1, h2, h4, norm_hessian_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hW0 : 0 ≤ W := by linarith [density_nonneg m g z]
  have k1 := mul_le_mul_of_nonneg_right hW (add_nonneg (sq_nonneg ‖x z 1‖) (sq_nonneg ‖y z 1‖))
  have k2 := mul_le_mul_of_nonneg_right hW (sq_nonneg ‖x z 0‖)
  have k3 := mul_le_mul_of_nonneg_left (d1.trans k1) hκ
  have k4 := mul_le_mul_of_nonneg_left d2 hκ
  have k5 := mul_le_mul_of_nonneg_left d3 hκ
  have k6 := mul_le_mul_of_nonneg_left k2 hκ
  have k7 := mul_le_mul_of_nonneg_right hΓ (add_nonneg (sq_nonneg ‖x z 1‖) (sq_nonneg ‖y z 1‖))
  have k8 : 0 ≤ Γ * W * ‖x z 0‖ ^ 2 := mul_nonneg ((sq_nonneg _).trans hΓ) (sq_nonneg _)
  have k9 : 0 ≤ 48 * (κ * (W * (‖x z 1‖ ^ 2 + ‖y z 1‖ ^ 2))) := by positivity
  have k10 : 0 ≤ 8 * (κ * ‖productVariation m g x y z‖ ^ 2) + (‖(hessian κ m g x y z).fst 0‖ ^ 2 +
    ‖(hessian κ m g x y z).snd 0‖ ^ 2) := by positivity
  linarith

theorem integrable_mul_norm_sq {W : ℂ → ℝ} (hW : Continuous W) (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hxc : HasCompactSupport x) (hyc : HasCompactSupport y) :
    Integrable fun z => W z * (‖x z‖ ^ 2 + ‖y z 1‖ ^ 2) := by
  have h1 : HasCompactSupport fun z => ‖x z‖ ^ 2 :=
    hxc.comp_left (g := fun a : EuclideanSpace ℂ (Fin 2) => ‖a‖ ^ 2) (by simp)
  have h2 : HasCompactSupport fun z => ‖y z 1‖ ^ 2 :=
    hyc.comp_left (g := fun a : EuclideanSpace ℂ (Fin 2) => ‖a 1‖ ^ 2) (by simp)
  exact (hW.mul ((hx.continuous.norm.pow 2).add
    ((contDiff_apply hy 1).continuous.norm.pow 2))).integrable_of_hasCompactSupport
      (h1.add h2).mul_left

section Integrals

variable (hκ : 0 < κ) (hm : m ≠ 0) (h : IsPotential κ c m g) (hl0 : 0 < l) (hc : |c| ≤ l)
  (hl : 2 * ‖m‖ ^ 2 ≤ κ * l ^ 3) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
  (hxc : HasCompactSupport x) (hyc : HasCompactSupport y)
include hκ hm h hl0 hc hl hx hy hxc hyc

/-- **Hardy's inequality for the variation of `α β̄`.** -/
theorem integral_productVariation_div_le (hxo : ∀ z, x (-z) = -x z) (hye : ∀ z, y (-z) = y z) :
    Integrable (fun z => ‖productVariation m g x y z‖ ^ 2 / (growth l m z * ‖z‖ ^ 2)) ∧
      ∫ z, ‖productVariation m g x y z‖ ^ 2 / (growth l m z * ‖z‖ ^ 2) ≤
        192 * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  obtain ⟨σ, hσ, hσe, hσz⟩ := exists_root hl0 m
  have hG (z : ℂ) := hl0.trans_le (le_growth l m z)
  have hP := contDiff_productVariation (m := m) h.contDiff hx hy
  have hQ : ContDiff ℝ ∞ fun z => (σ z : ℂ) * productVariation m g x y z :=
    (ofRealCLM.contDiff.comp hσ).mul hP
  have hQc : HasCompactSupport fun z => (σ z : ℂ) * productVariation m g x y z :=
    (hasCompactSupport_productVariation hxc hyc).mul_left
  have ho (z : ℂ) : (σ (-z) : ℂ) * productVariation m g x y (-z) =
      -(σ z * productVariation m g x y z) := by
    have hge : g (-z) = g z := h.eq_of_norm_eq hκ hm (norm_neg z)
    simp only [productVariation, profileSection, betaSection, hge, hσe, hxo, hye]
    simp
    ring
  have h1 := integral_norm_sq_div_le (hQ.of_le (by simp)) hQc ho
  have h2 (z : ℂ) : ‖(σ z : ℂ) * productVariation m g x y z‖ ^ 2 / ‖z‖ ^ 2 =
      ‖productVariation m g x y z‖ ^ 2 / (growth l m z * ‖z‖ ^ 2) := by
    rw [norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, eq_inv_of_mul_eq_one_left (hσz z).1,
      inv_mul_eq_div, div_div]
  simp only [h2] at h1
  refine ⟨h1.1, h1.2.trans ?_⟩
  have h3 (z : ℂ) : ‖2 * wirtingerBar (fun z => (σ z : ℂ) * productVariation m g x y z) z‖ ^ 2 ≤
      48 * κ * (‖productVariation m g x y z‖ ^ 2 + density m g z * ‖y z 0‖ ^ 2) +
        24 * ‖hessian κ m g x y z‖ ^ 2 := by
    have hd := h.contDiff.differentiable (by simp) z
    have h4 := (productVariation_system (κ := κ) (m := m) hd (hx.differentiable (by simp) z)
      (hy.differentiable (by simp) z)).2
    have h5 := norm_mul_add_mul_sq_le (conj (betaSection m g z)) ((hessian κ m g x y z).snd 1)
      (-profileSection g z) (conj ((hessian κ m g x y z).fst 1))
    rw [norm_neg, norm_conj, norm_conj, add_comm (‖betaSection m g z‖ ^ 2), ← density, ← h4] at h5
    have h6 : ‖(hessian κ m g x y z).snd 1‖ ^ 2 + ‖(hessian κ m g x y z).fst 1‖ ^ 2 ≤
        ‖hessian κ m g x y z‖ ^ 2 := by
      rw [norm_hessian_sq]
      linarith [sq_nonneg ‖(hessian κ m g x y z).snd 0‖, sq_nonneg ‖(hessian κ m g x y z).fst 0‖]
    have h7 : ‖I * √(2 * κ) * density m g z * conj (y z 0)‖ ^ 2 =
        2 * κ * density m g z ^ 2 * ‖y z 0‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_I, norm_conj, norm_real, norm_real, one_mul, mul_pow,
        mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    have h8 := norm_add_sq_le (2 * wirtingerBar (productVariation m g x y) z -
      I * √(2 * κ) * density m g z * conj (y z 0)) (I * √(2 * κ) * density m g z * conj (y z 0))
    rw [sub_add_cancel, h7] at h8
    have h9 := norm_add_sq_le (2 * wirtingerBar (fun w => (σ w : ℂ)) z * productVariation m g x y z)
      (σ z * (2 * wirtingerBar (productVariation m g x y) z))
    have h10 : DifferentiableAt ℝ (fun w => (σ w : ℂ)) z :=
      ofRealCLM.differentiableAt.comp z (hσ.differentiable (by simp) z)
    rw [(wirtinger_mul h10 (hP.differentiable (by simp) z)).2, mul_add, mul_left_comm 2 (σ z : ℂ),
      ← mul_assoc 2]
    refine h9.trans ?_
    have h11 : ‖2 * wirtingerBar (fun w => (σ w : ℂ)) z‖ ^ 2 ≤ κ / 2 := by
      refine le_of_mul_le_mul_left ((hσz z).2.trans ?_) (pow_pos (hG z) 3)
      have h12 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le (le_growth l m z) 3) hκ.le
      linarith
    have h12 : σ z ^ 2 * density m g z ≤ 6 := by
      refine (mul_le_mul_of_nonneg_left (h.density_le hκ hm hl0 hc hl z) (sq_nonneg _)).trans_eq ?_
      linear_combination 6 * (hσz z).1
    rw [norm_mul, norm_mul (σ z : ℂ), mul_pow, mul_pow, norm_real, Real.norm_eq_abs, sq_abs]
    have h13 := mul_le_mul_of_nonneg_right h11 (sq_nonneg ‖productVariation m g x y z‖)
    have h14 := mul_le_mul_of_nonneg_left h6 (density_nonneg m g z)
    have h15 := mul_le_mul_of_nonneg_left (h8.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (h5.trans h14) _) zero_le_two)) (sq_nonneg (σ z))
    have h16 := mul_le_mul_of_nonneg_right h12 (add_nonneg (sq_nonneg ‖hessian κ m g x y z‖)
      (mul_nonneg (by positivity : 0 ≤ 2 * κ) (mul_nonneg (density_nonneg m g z)
        (sq_nonneg ‖y z 0‖))))
    have h17 := mul_nonneg hκ.le (sq_nonneg ‖productVariation m g x y z‖)
    linarith
  obtain ⟨hi1, hi2⟩ := integrable_productVariation (m := m) h.contDiff hx hy hxc hyc
  have hi3 := integrable_comp_hessian (κ := κ) (m := m) h.contDiff hx hy hxc hyc
    (f := fun a => ‖a‖ ^ 2) (by fun_prop) (by simp)
  have h4 := (integral_norm_fderiv_sq_le hQ hQc).trans (integral_mono_of_nonneg
    (.of_forall fun z => by positivity) (((hi1.fun_add hi2).const_mul (48 * κ)).fun_add
      (hi3.const_mul 24)) (.of_forall h3))
  rw [integral_add ((hi1.fun_add hi2).const_mul _) (hi3.const_mul _), integral_const_mul,
    integral_const_mul] at h4
  linarith [integral_productVariation_le (m := m) h.contDiff hx hy hxc hyc hκ.le]

/-- **The derivatives** are bounded by the functions. -/
theorem integral_norm_fderiv_apply_le {Γ : ℝ}
    (hΓ : ∀ z, ‖fderiv ℝ g z‖ ^ 2 ≤ Γ * growth l m z) :
    (∫ z, ‖fderiv ℝ (fun w => x w 0) z‖ ^ 2) + (∫ z, ‖fderiv ℝ (fun w => x w 1) z‖ ^ 2) +
        ((∫ z, ‖fderiv ℝ (fun w => y w 0) z‖ ^ 2) + ∫ z, ‖fderiv ℝ (fun w => y w 1) z‖ ^ 2) ≤
      9 * (∫ z, ‖hessian κ m g x y z‖ ^ 2) +
        (72 * κ + 6 * Γ) * ∫ z, growth l m z * (‖x z‖ ^ 2 + ‖y z 1‖ ^ 2) := by
  obtain ⟨hi1, hi2⟩ := integrable_productVariation (m := m) h.contDiff hx hy hxc hyc
  have hi3 := integrable_comp_hessian (κ := κ) (m := m) h.contDiff hx hy hxc hyc
    (f := fun a => ‖a‖ ^ 2) (by fun_prop) (by simp)
  have hi4 := integrable_mul_norm_sq (contDiff_growth hl0 m).continuous hx hy hxc hyc
  have hu {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (hxc : HasCompactSupport x)
      (i : Fin 2) :=
    integrable_norm_wirtinger_sq (contDiff_apply hx i) (hasCompactSupport_apply hxc i)
  have hu' {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (hxc : HasCompactSupport x)
      (i : Fin 2) :=
    integral_norm_fderiv_sq_le (contDiff_apply hx i) (hasCompactSupport_apply hxc i)
  have h1 := integral_mono (((hu hx hxc 0).1.fun_add (hu hx hxc 1).2).fun_add
    ((hu hy hyc 0).2.fun_add (hu hy hyc 1).1)) (((hi3.const_mul 3).fun_add
      ((hi1.fun_add hi2).const_mul (12 * κ))).fun_add (hi4.const_mul (72 * κ + 3 * (2 * Γ))))
        fun z => sum_norm_wirtinger_sq_le hκ.le (h.density_le hκ hm hl0 hc hl z)
          ((norm_wirtingerBar_sq_le (h.contDiff.differentiable (by simp) z)).trans
            (by linarith [hΓ z]))
  rw [integral_add ((hu hx hxc 0).1.fun_add (hu hx hxc 1).2) ((hu hy hyc 0).2.fun_add
    (hu hy hyc 1).1), integral_add (hu hx hxc 0).1 (hu hx hxc 1).2,
    integral_add (hu hy hyc 0).2 (hu hy hyc 1).1, integral_add ((hi3.const_mul 3).fun_add
      ((hi1.fun_add hi2).const_mul (12 * κ))) (hi4.const_mul _), integral_add (hi3.const_mul 3)
        ((hi1.fun_add hi2).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_norm_wirtinger_sq (contDiff_apply hx 0)
      (hasCompactSupport_apply hxc 0), integral_norm_wirtinger_sq (contDiff_apply hy 1)
        (hasCompactSupport_apply hyc 1)] at h1
  linarith [hu' hx hxc 0, hu' hx hxc 1, hu' hy hyc 0, hu' hy hyc 1,
    integral_productVariation_le (m := m) h.contDiff hx hy hxc hyc hκ.le]

end Integrals

end SeibergWitten.ZeroLine
