/-
The linearised equations near a line of zeros are invertible.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Adjoint
import Canon.Lemmas.SeibergWitten.PlaneVortex.Zeros
import Canon.Lemmas.SeibergWitten.ZeroLine.UpperBound

/-!
# The linearised equations near a line of zeros

Let `S (x, y)` be the linearised equations on the plane at the pair `α = z exp g`, `β = m exp (-g)`,
for any real function `g`. The variation of `α β̄` and the conjugate of `y₀` solve a system of
equations of the first order with the mass `2 κ (|α|² + |β|²)` and a right side made of `S (x, y)`.
Then so do `y₁ exp g` and the conjugate of `m̄ x₀`. This bounds `(x, y)` by `S (x, y)`.

## Main definitions

* `SeibergWitten.ZeroLine.density`: the function `|α|² + |β|²`.
* `SeibergWitten.ZeroLine.productVariation`: the variation of `α β̄`.

## Main results

* `SeibergWitten.ZeroLine.integral_productVariation_le`: the bound of the first two functions.
* `SeibergWitten.ZeroLine.norm_sq_mul_integral_le`: the bound of `(x, y)`.
* `SeibergWitten.ZeroLine.exists_le_hessian`: the bound for the solutions along a line of zeros.
-/

open Complex MeasureTheory SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

section MassiveSystem

private theorem norm_sq_eq (a b c p : ℂ) (s w : ℝ) : ‖2 * p + I * s * b‖ ^ 2 =
    ‖2 * p‖ ^ 2 + s ^ 2 * ‖b‖ ^ 2 + 2 * s ^ 2 * w * ‖a‖ ^ 2 -
      2 * (s * (a * conj (2 * c - I * s * w * a)).im) + 4 * s * (p * conj b + a * conj c).im := by
  simp only [← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

/-- **A massive system**: two functions with compact support are bounded by `2 ∂u + i s v` and
`2 ∂̄v - i s w u`, for a weight `w`. -/
theorem sq_mul_integral_le {u v : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v) {w F : ℂ → ℝ} (hw : Continuous w)
    (hw0 : ∀ z, 0 ≤ w z) (hF : Integrable F) (hF0 : ∀ z, 0 ≤ F z) (s : ℝ)
    (h : ∀ z, ‖2 * wirtingerBar v z - I * s * w z * u z‖ ^ 2 ≤ w z * F z) :
    s ^ 2 * ∫ z, (‖v z‖ ^ 2 + w z * ‖u z‖ ^ 2) ≤
      ∫ z, (‖2 * wirtinger u z + I * s * v z‖ ^ 2 + F z) := by
  have hvs : ContDiff ℝ ∞ fun z => conj (v z) := conjCLE.contDiff.comp hv
  have hD : ContDiff ℝ ∞ fun z => u z * conj (v z) := hu.mul hvs
  have hDc : HasCompactSupport fun z => u z * conj (v z) := huc.mul_right
  have hDi : Integrable (wirtinger fun z => u z * conj (v z)) :=
    (contDiff_wirtinger hD).1.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_wirtinger hDc).1
  have key (z : ℂ) : s ^ 2 * (‖v z‖ ^ 2 + w z * ‖u z‖ ^ 2) ≤
      ‖2 * wirtinger u z + I * s * v z‖ ^ 2 + F z +
        -(4 * s) * (wirtinger (fun z => u z * conj (v z)) z).im := by
    have h1 := (wirtinger_mul (hu.differentiable (by simp) z) (hvs.differentiable (by simp) z)).1
    rw [(wirtinger_conj (hv.differentiable (by simp) z)).1] at h1
    set f : ℂ := 2 * wirtingerBar v z - I * s * w z * u z with hf
    have h3 : 2 * (|s| * ‖u z‖ * ‖f‖) ≤ s ^ 2 * w z * ‖u z‖ ^ 2 + F z := by
      have h4 : (|s| * ‖u z‖ * ‖f‖) ^ 2 ≤ (s ^ 2 * ‖u z‖ ^ 2) * (w z * F z) := by
        rw [mul_pow, mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left (h z) (by positivity)
      have h5 : 0 ≤ s ^ 2 * w z * ‖u z‖ ^ 2 := mul_nonneg (mul_nonneg (sq_nonneg s) (hw0 z))
        (sq_nonneg _)
      refine abs_le_of_sq_le_sq' ?_ (add_nonneg h5 (hF0 z)) |>.2
      nlinarith [sq_nonneg (s ^ 2 * w z * ‖u z‖ ^ 2 - F z)]
    have h4 : |s * (u z * conj f).im| ≤ |s| * ‖u z‖ * ‖f‖ := by
      rw [abs_mul, mul_assoc, ← norm_conj f, ← norm_mul]
      exact mul_le_mul_of_nonneg_left (abs_im_le_norm _) (abs_nonneg s)
    have h5 := norm_sq_eq (u z) (v z) (wirtingerBar v z) (wirtinger u z) s (w z)
    rw [← h1, ← hf] at h5
    linarith [le_abs_self (s * (u z * conj f).im), sq_nonneg ‖2 * wirtinger u z‖]
  have hn {f : ℂ → ℂ} (hf : HasCompactSupport f) : HasCompactSupport fun z => ‖f z‖ ^ 2 :=
    hf.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp)
  have hi1 : Integrable fun z => ‖v z‖ ^ 2 :=
    (hv.continuous.norm.pow 2).integrable_of_hasCompactSupport (hn hvc)
  have hi2 : Integrable fun z => w z * ‖u z‖ ^ 2 :=
    (hw.mul (hu.continuous.norm.pow 2)).integrable_of_hasCompactSupport (hn huc).mul_left
  have he : Continuous fun z => 2 * wirtinger u z + I * s * v z :=
    (continuous_const.mul (contDiff_wirtinger hu).1.continuous).add
      (continuous_const.mul hv.continuous)
  have hec : HasCompactSupport fun z => 2 * wirtinger u z + I * s * v z :=
    (hasCompactSupport_wirtinger huc).1.mul_left.add hvc.mul_left
  have hi3 : Integrable fun z => ‖2 * wirtinger u z + I * s * v z‖ ^ 2 :=
    (he.norm.pow 2).integrable_of_hasCompactSupport (hn hec)
  have hi4 : Integrable fun z => (wirtinger (fun z => u z * conj (v z)) z).im := hDi.im
  have h1 : ∫ z, (wirtinger (fun z => u z * conj (v z)) z).im = 0 := by
    rw [← Complex.zero_im, ← (integral_wirtinger_eq_zero (hD.of_le (by simp)) hDc).1]
    exact integral_im hDi
  have h2 := integral_mono ((hi1.fun_add hi2).const_mul (s ^ 2))
    ((hi3.fun_add hF).fun_add (hi4.const_mul (-(4 * s)))) key
  rwa [integral_const_mul, integral_add (hi3.fun_add hF) (hi4.const_mul _), integral_const_mul, h1,
    mul_zero, add_zero] at h2

end MassiveSystem

variable {κ K : ℝ} {m z : ℂ} {g : ℂ → ℝ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The function `|α|² + |β|²`. -/
def density (m : ℂ) (g : ℂ → ℝ) (z : ℂ) : ℝ := ‖profileSection g z‖ ^ 2 + ‖betaSection m g z‖ ^ 2

/-- The variation of `α β̄`. -/
def productVariation (m : ℂ) (g : ℂ → ℝ) (x y : ℂ → EuclideanSpace ℂ (Fin 2)) (z : ℂ) : ℂ :=
  profileSection g z * conj (y z 1) + conj (betaSection m g z) * x z 1

theorem density_nonneg (m : ℂ) (g : ℂ → ℝ) (z : ℂ) : 0 ≤ density m g z := by
  unfold density
  positivity

private theorem density_eq (m : ℂ) (g : ℂ → ℝ) (z : ℂ) :
    (density m g z : ℂ) = profileSection g z * conj (profileSection g z) +
      betaSection m g z * conj (betaSection m g z) := by
  rw [mul_conj', mul_conj', density]
  push_cast
  ring

private theorem exp_mul_exp_neg (g : ℂ → ℝ) (z : ℂ) :
    (Real.exp (g z) : ℂ) * Real.exp (-g z) = 1 := by
  rw [← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one]

section Pointwise

variable (hg : DifferentiableAt ℝ g z) (hx : DifferentiableAt ℝ x z) (hy : DifferentiableAt ℝ y z)

theorem differentiableAt_apply (hx : DifferentiableAt ℝ x z) (i : Fin 2) :
    DifferentiableAt ℝ (fun w => x w i) z :=
  ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
    ℝ).differentiableAt.comp z hx

include hg

theorem wirtinger_exp_mul {η : ℂ → ℂ} (hη : DifferentiableAt ℝ η z) :
    wirtinger (fun w => (Real.exp (g w) : ℂ) * η w) z = Real.exp (g z) *
        (wirtinger η z + conj (wirtingerBar (fun w => (g w : ℂ)) z) * η z) ∧
      wirtingerBar (fun w => (Real.exp (g w) : ℂ) * η w) z = Real.exp (g z) *
        (wirtingerBar η z + wirtingerBar (fun w => (g w : ℂ)) z * η z) := by
  have h1 : DifferentiableAt ℝ (fun w => (g w : ℂ)) z := ofRealCLM.differentiableAt.comp z hg
  have h2 : wirtinger (fun w => (g w : ℂ)) z = conj (wirtingerBar (fun w => (g w : ℂ)) z) := by
    simpa only [conj_ofReal] using (wirtinger_conj h1).1
  simp only [ofReal_exp]
  rw [(wirtinger_mul h1.cexp hη).1, (wirtinger_mul h1.cexp hη).2, (wirtinger_exp h1).1,
    (wirtinger_exp h1).2, h2]
  constructor <;> ring

include hx hy

/-- The system for the variation of `α β̄` and the conjugate of `y₀`. -/
theorem productVariation_system :
    2 * wirtinger (fun w => conj (y w 0)) z + I * √(2 * κ) * productVariation m g x y z =
        -conj ((hessian κ m g x y z).fst 0) ∧
      2 * wirtingerBar (productVariation m g x y) z -
          I * √(2 * κ) * density m g z * conj (y z 0) =
        conj (betaSection m g z) * (hessian κ m g x y z).snd 1 +
          -profileSection g z * conj ((hessian κ m g x y z).fst 1) := by
  have hc (i : Fin 2) : DifferentiableAt ℝ (fun w => conj (y w i)) z :=
    conjCLE.differentiableAt.comp z (differentiableAt_apply hy i)
  have hx1 := differentiableAt_apply hx 1
  refine ⟨?_, ?_⟩
  · rw [(wirtinger_conj (differentiableAt_apply hy 0)).1]
    simp [hessian, hessianFirst, adjointLinearised, bracketFirst, productVariation, conj_ofNat]
    ring
  · have h1 : productVariation m g x y = fun w => (Real.exp (g w) : ℂ) * (w * conj (y w 1)) +
        conj m * ((Real.exp (-g w) : ℂ) * x w 1) := by
      funext w
      simp only [productVariation, profileSection, betaSection, map_mul, conj_ofReal]
      ring
    have hz : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_fun_id
    have h2 := (hz.restrictScalars ℝ).fun_mul (hc 1)
    have h3 : DifferentiableAt ℝ (fun w => (g w : ℂ)) z := ofRealCLM.differentiableAt.comp z hg
    have h4 : DifferentiableAt ℝ (fun w => (Real.exp (g w) : ℂ)) z :=
      ofRealCLM.differentiableAt.comp z hg.exp
    have h5 : DifferentiableAt ℝ (fun w => (Real.exp (-g w) : ℂ)) z :=
      ofRealCLM.differentiableAt.comp z hg.neg.exp
    have h6 : wirtingerBar (fun w => ((-g w : ℝ) : ℂ)) z =
        -wirtingerBar (fun w => (g w : ℂ)) z := by
      have h7 := (wirtinger_const_mul (-1) h3).2
      simpa using h7
    rw [h1, (wirtinger_add (h4.fun_mul h2) ((h5.fun_mul hx1).const_mul _)).2,
      (wirtinger_const_mul _ (h5.fun_mul hx1)).2, (wirtinger_exp_mul hg h2).2,
      (wirtinger_exp_mul (g := fun w => -g w) hg.fun_neg hx1).2,
      (wirtinger_mul (hz.restrictScalars ℝ) (hc 1)).2, (wirtinger_of_differentiableAt hz).2,
      (wirtinger_conj (differentiableAt_apply hy 1)).2, h6, density_eq]
    simp only [hessian, hessianFirst, hessianSecond, adjointLinearised, linearised, bracketFirst,
      dbar, del, realConnection, profileSection, betaSection]
    simp [conj_ofNat, -ofReal_exp]
    linear_combination (2 * wirtingerBar (fun w => (g w : ℂ)) z *
      (z * Real.exp (g z) * conj (y z 1) - conj m * Real.exp (-g z) * x z 1)) * I_sq

/-- The system for `y₁ exp g` and the conjugate of `m̄ x₀`. -/
theorem second_system :
    2 * wirtinger (fun w => (Real.exp (g w) : ℂ) * y w 1) z +
        I * √(2 * κ) * (-m * conj (x z 0)) =
          -Real.exp (g z) * ((hessian κ m g x y z).fst 1 +
            I * √(2 * κ) * profileSection g z * y z 0) ∧
      2 * wirtingerBar (fun w => -m * conj (x w 0)) z -
          I * √(2 * κ) * density m g z * (Real.exp (g z) * y z 1) =
        -Real.exp (g z) * (betaSection m g z * conj ((hessian κ m g x y z).snd 0) +
          profileSection g z * (I * √(2 * κ) * conj (productVariation m g x y z))) := by
  have h1 := exp_mul_exp_neg g z
  have hx0 := differentiableAt_apply hx 0
  refine ⟨?_, ?_⟩
  · rw [(wirtinger_exp_mul hg (differentiableAt_apply hy 1)).1]
    simp only [hessian, hessianFirst, adjointLinearised, bracketFirst, del, realConnection,
      betaSection]
    generalize √(2 * κ) = s
    simp [conj_ofNat, -ofReal_exp]
    linear_combination (2 * Real.exp (g z) * conj (wirtingerBar (fun w => (g w : ℂ)) z) * y z 1) *
      I_sq + I * s * m * conj (x z 0) * h1
  · have h4 : DifferentiableAt ℝ (fun w => conj (x w 0)) z := conjCLE.differentiableAt.comp z hx0
    rw [(wirtinger_const_mul (-m) h4).2, (wirtinger_conj hx0).2, density_eq]
    simp only [hessian, hessianSecond, linearised, productVariation, betaSection]
    generalize √(2 * κ) = s
    simp [conj_ofNat, -ofReal_exp]
    linear_combination (2 * m * conj (wirtinger (fun w => x w 0) z)) * h1

end Pointwise

theorem norm_hessian_sq (z : ℂ) : ‖hessian κ m g x y z‖ ^ 2 =
    ‖(hessian κ m g x y z).fst 0‖ ^ 2 + ‖(hessian κ m g x y z).fst 1‖ ^ 2 +
      (‖(hessian κ m g x y z).snd 0‖ ^ 2 + ‖(hessian κ m g x y z).snd 1‖ ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]

theorem norm_mul_add_mul_sq_le (a b c d : ℂ) :
    ‖a * b + c * d‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖c‖ ^ 2) * (‖b‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 := norm_add_le (a * b) (c * d)
  rw [norm_mul, norm_mul] at h1
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  linarith [sq_nonneg (‖a‖ * ‖d‖ - ‖c‖ * ‖b‖)]

/-- The linearised equations are zero off the supports. -/
theorem hessian_eq_zero (hx : z ∉ tsupport x) (hy : z ∉ tsupport y) : hessian κ m g x y z = 0 := by
  have h0 {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hz : z ∉ tsupport x) (i : Fin 2) : x z i = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hz]
    rfl
  have h1 {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hz : z ∉ tsupport x) (i : Fin 2) :=
    wirtinger_of_notMem_tsupport (f := fun w => x w i) fun h' =>
      hz (closure_mono (fun w (hw : x w i ≠ 0) (hw' : x w = 0) => hw (by rw [hw']; rfl)) h')
  have h2 : (!₂[0, 0] : EuclideanSpace ℂ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
  simp [hessian, hessianFirst, hessianSecond, adjointLinearised, linearised, bracketFirst, dbar,
    del, h0 hx, h0 hy, h1 hx, h1 hy, h2]

theorem hasCompactSupport_hessian (hxc : HasCompactSupport x) (hyc : HasCompactSupport y) :
    HasCompactSupport (hessian κ m g x y) :=
  .of_support_subset_isCompact (IsCompact.union hxc hyc) fun _ hz => by_contra fun h =>
    hz (hessian_eq_zero (fun hx => h (.inl hx)) fun hy => h (.inr hy))

section Integrals

variable (hg : ContDiff ℝ ∞ g) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
include hg

theorem contDiff_sections :
    ContDiff ℝ ∞ (profileSection g) ∧ ContDiff ℝ ∞ (betaSection m g) :=
  ⟨contDiff_id.mul (ofRealCLM.contDiff.comp hg.exp),
    contDiff_const.mul (ofRealCLM.contDiff.comp hg.neg.exp)⟩

theorem continuous_density : Continuous (density m g) :=
  ((contDiff_sections hg (m := m)).1.continuous.norm.pow 2).add
    ((contDiff_sections hg).2.continuous.norm.pow 2)

include hx hy

theorem contDiff_hessian : ContDiff ℝ ∞ (hessian κ m g x y) := by
  have hq : ContDiff ℝ ∞ (realConnection g) :=
    (contDiff_const.mul (contDiff_wirtinger (ofRealCLM.contDiff.comp hg)).2).neg
  obtain ⟨hα, hβ⟩ := contDiff_sections hg (m := m)
  have hc {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (i : Fin 2) :
      ContDiff ℝ ∞ fun z => conj (x z i) := conjCLE.contDiff.comp (contDiff_apply hx i)
  refine (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2))).symm.contDiff.comp (ContDiff.prodMk ?_ ?_)
  · refine (contDiff_adjointLinearised hq hα hy).add
      (ContDiff.const_smul (√(2 * κ) : ℂ) (contDiff_pair ?_ ?_))
    · exact (contDiff_const.mul (hc hx 1)).mul hβ
    · exact ((contDiff_const.mul (hc hx 0)).mul hβ).sub
        ((contDiff_const (c := I * 0)).mul (contDiff_apply hx 1))
  · refine (contDiff_linearised hq hα hx).sub
      (ContDiff.const_smul (√(2 * κ) : ℂ) (contDiff_pair ?_ ?_))
    · exact (contDiff_const.mul hβ).mul (hc hy 1)
    · exact (contDiff_const.mul hβ).mul (hc hy 0)

theorem contDiff_productVariation : ContDiff ℝ ∞ (productVariation m g x y) :=
  ((contDiff_sections hg (m := m)).1.mul (conjCLE.contDiff.comp (contDiff_apply hy 1))).add
    ((conjCLE.contDiff.comp (contDiff_sections hg).2).mul (contDiff_apply hx 1))

variable (hxc : HasCompactSupport x) (hyc : HasCompactSupport y)
include hxc hyc

/-- Functions of the linearised equations are integrable. -/
theorem integrable_comp_hessian
    {f : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) → ℝ} (hf : Continuous f)
    (h0 : f 0 = 0) : Integrable fun z => f (hessian κ m g x y z) :=
  (hf.comp (contDiff_hessian hg hx hy).continuous).integrable_of_hasCompactSupport
    ((hasCompactSupport_hessian hxc hyc).comp_left h0)

omit hg hx hy in
theorem hasCompactSupport_productVariation :
    HasCompactSupport (productVariation m g x y) :=
  ((hasCompactSupport_apply hyc 1).comp_left (map_zero conj)).mul_left.add
    (hasCompactSupport_apply hxc 1).mul_left

theorem integrable_productVariation :
    Integrable (fun z => ‖productVariation m g x y z‖ ^ 2) ∧
      Integrable fun z => density m g z * ‖y z 0‖ ^ 2 := by
  have hn {f : ℂ → ℂ} (hf : HasCompactSupport f) : HasCompactSupport fun z => ‖f z‖ ^ 2 :=
    hf.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp)
  exact ⟨((contDiff_productVariation hg hx hy).continuous.norm.pow
    2).integrable_of_hasCompactSupport (hn (hasCompactSupport_productVariation hxc hyc)),
    ((continuous_density hg).mul ((contDiff_apply hy 0).continuous.norm.pow
      2)).integrable_of_hasCompactSupport (hn (hasCompactSupport_apply hyc 0)).mul_left⟩

/-- **The first bound**, of the variation of `α β̄` and of `y₀`. -/
theorem integral_productVariation_le (hκ : 0 ≤ κ) :
    2 * κ * ∫ z, (‖productVariation m g x y z‖ ^ 2 + density m g z * ‖y z 0‖ ^ 2) ≤
      ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  have hs (z : ℂ) := productVariation_system (κ := κ) (m := m) (hg.differentiable (by simp) z)
    (hx.differentiable (by simp) z) (hy.differentiable (by simp) z)
  have hF : Integrable fun z => ‖(hessian κ m g x y z).snd 1‖ ^ 2 +
      ‖(hessian κ m g x y z).fst 1‖ ^ 2 :=
    integrable_comp_hessian hg hx hy hxc hyc (f := fun a => ‖a.snd 1‖ ^ 2 + ‖a.fst 1‖ ^ 2)
      (by fun_prop) (by simp)
  have h1 := sq_mul_integral_le (u := fun z => conj (y z 0)) (v := productVariation m g x y)
    (w := density m g) (conjCLE.contDiff.comp (contDiff_apply hy 0))
    (contDiff_productVariation hg hx hy)
    ((hasCompactSupport_apply hyc 0).comp_left (map_zero conj))
    (hasCompactSupport_productVariation hxc hyc) (continuous_density hg) (density_nonneg m g) hF
    (fun z => by positivity) √(2 * κ) (fun z => ?_)
  · simp only [(hs _).1, norm_neg, norm_conj] at h1
    rw [Real.sq_sqrt (by positivity)] at h1
    refine h1.trans (integral_mono (integrable_comp_hessian hg hx hy hxc hyc
      (f := fun a => ‖a.fst 0‖ ^ 2 + (‖a.snd 1‖ ^ 2 + ‖a.fst 1‖ ^ 2)) (by fun_prop) (by simp))
        (integrable_comp_hessian hg hx hy hxc hyc (f := fun a => ‖a‖ ^ 2) (by fun_prop) (by simp))
          fun z => ?_)
    dsimp only
    rw [norm_hessian_sq]
    linarith [sq_nonneg ‖(hessian κ m g x y z).snd 0‖]
  · rw [(hs z).2]
    have h2 := norm_mul_add_mul_sq_le (conj (betaSection m g z)) ((hessian κ m g x y z).snd 1)
      (-profileSection g z) (conj ((hessian κ m g x y z).fst 1))
    rwa [norm_neg, norm_conj, norm_conj, add_comm (‖betaSection m g z‖ ^ 2)] at h2

/-- The bound of `x₀` and `y₁`. -/
private theorem integral_second_le (hκ : 0 ≤ κ) (hK : ∀ z, Real.exp (g z) ≤ K) :
    2 * κ * ∫ z, (‖m‖ ^ 2 * ‖x z 0‖ ^ 2 + density m g z * (Real.exp (g z) * ‖y z 1‖) ^ 2) ≤
      4 * K ^ 2 * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  have hs (z : ℂ) := second_system (κ := κ) (m := m) (hg.differentiable (by simp) z)
    (hx.differentiable (by simp) z) (hy.differentiable (by simp) z)
  obtain ⟨hi1, hi2⟩ := integrable_productVariation hg hx hy hxc hyc (m := m)
  have hi3 := integrable_comp_hessian (κ := κ) (m := m) hg hx hy hxc hyc (f := fun a => ‖a‖ ^ 2)
    (by fun_prop) (by simp)
  have hF : Integrable fun z => K ^ 2 * (‖(hessian κ m g x y z).snd 0‖ ^ 2 +
      2 * κ * ‖productVariation m g x y z‖ ^ 2) :=
    ((integrable_comp_hessian hg hx hy hxc hyc (f := fun a => ‖a.snd 0‖ ^ 2)
      (by fun_prop) (by simp)).fun_add (hi1.const_mul (2 * κ))).const_mul (K ^ 2)
  have hE (z : ℂ) (a : ℂ) : ‖-(Real.exp (g z) : ℂ) * a‖ ^ 2 ≤ K ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    gcongr
    exact hK z
  have hI (a : ℂ) : ‖I * √(2 * κ) * a‖ ^ 2 = 2 * κ * ‖a‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity)]
  have h1 := sq_mul_integral_le (u := fun z => (Real.exp (g z) : ℂ) * y z 1)
    (v := fun z => -m * conj (x z 0)) (w := density m g)
    ((ofRealCLM.contDiff.comp hg.exp).mul (contDiff_apply hy 1))
    (contDiff_const.mul (conjCLE.contDiff.comp (contDiff_apply hx 0)))
    (hasCompactSupport_apply hyc 1).mul_left
    ((hasCompactSupport_apply hxc 0).comp_left (map_zero conj)).mul_left (continuous_density hg)
    (density_nonneg m g) hF (fun z => by positivity) √(2 * κ) (fun z => ?_)
  · rw [Real.sq_sqrt (by positivity)] at h1
    have h2 (z : ℂ) : ‖-m * conj (x z 0)‖ ^ 2 + density m g z * ‖(Real.exp (g z) : ℂ) * y z 1‖ ^ 2 =
        ‖m‖ ^ 2 * ‖x z 0‖ ^ 2 + density m g z * (Real.exp (g z) * ‖y z 1‖) ^ 2 := by
      rw [norm_mul, norm_mul, norm_neg, norm_conj, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    simp only [h2, (hs _).1] at h1
    refine h1.trans ((integral_mono_of_nonneg (.of_forall fun z => ?_)
      ((hi3.const_mul (2 * K ^ 2)).fun_add ((hi1.fun_add hi2).const_mul (2 * K ^ 2 * (2 * κ))))
        (.of_forall fun z => ?_)).trans ?_)
    · rw [Pi.zero_apply]
      positivity
    · have h3 : ‖(hessian κ m g x y z).fst 1 + I * √(2 * κ) * profileSection g z * y z 0‖ ^ 2 ≤
          2 * ‖(hessian κ m g x y z).fst 1‖ ^ 2 + 2 * (2 * κ * (density m g z * ‖y z 0‖ ^ 2)) := by
        have h4 := norm_mul_add_mul_sq_le 1 ((hessian κ m g x y z).fst 1) 1
          (I * √(2 * κ) * (profileSection g z * y z 0))
        rw [hI, one_mul, one_mul, ← mul_assoc (I * (√(2 * κ) : ℂ)), norm_one, norm_mul,
          mul_pow] at h4
        have h5 : ‖profileSection g z‖ ^ 2 ≤ density m g z := le_add_of_nonneg_right (sq_nonneg _)
        have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖y z 0‖))
          (show 0 ≤ 2 * κ by positivity)
        linarith
      have h4 := (hE z _).trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg K))
      have h5 := norm_hessian_sq (κ := κ) (m := m) (g := g) (x := x) (y := y) z
      have h6 : 0 ≤ 2 * ‖(hessian κ m g x y z).fst 0‖ ^ 2 + ‖(hessian κ m g x y z).snd 0‖ ^ 2 +
          2 * ‖(hessian κ m g x y z).snd 1‖ ^ 2 + 2 * κ * ‖productVariation m g x y z‖ ^ 2 := by
        positivity
      dsimp only
      rw [h5]
      linarith [mul_nonneg (sq_nonneg K) h6]
    · rw [integral_add (hi3.const_mul _) ((hi1.fun_add hi2).const_mul _), integral_const_mul,
        integral_const_mul, mul_assoc (2 * K ^ 2) (2 * κ)]
      have h3 := mul_le_mul_of_nonneg_left (integral_productVariation_le (m := m) hg hx hy hxc hyc
        hκ) (show 0 ≤ 2 * K ^ 2 by positivity)
      linarith
  · rw [(hs z).2]
    refine (hE z _).trans ?_
    have h2 := norm_mul_add_mul_sq_le (betaSection m g z) (conj ((hessian κ m g x y z).snd 0))
      (profileSection g z) (I * √(2 * κ) * conj (productVariation m g x y z))
    rw [hI, norm_conj, norm_conj, add_comm (‖betaSection m g z‖ ^ 2)] at h2
    exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg K)).trans_eq (mul_left_comm _ _ _)

/-- **The second bound**, of all functions. -/
theorem norm_sq_mul_integral_le (hκ : 0 ≤ κ) (hK : ∀ z, Real.exp (g z) ≤ K) :
    κ * (‖m‖ ^ 2 * ∫ z, (‖x z‖ ^ 2 + ‖y z‖ ^ 2)) ≤
      5 * K ^ 2 * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  obtain ⟨hi1, hi2⟩ := integrable_productVariation hg hx hy hxc hyc (m := m)
  have hn {f : ℂ → ℂ} (hf : HasCompactSupport f) : HasCompactSupport fun z => ‖f z‖ ^ 2 :=
    hf.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp)
  have hi3 : Integrable fun z => ‖m‖ ^ 2 * ‖x z 0‖ ^ 2 :=
    (continuous_const.mul ((contDiff_apply hx 0).continuous.norm.pow
      2)).integrable_of_hasCompactSupport (hn (hasCompactSupport_apply hxc 0)).mul_left
  have hi4 : Integrable fun z => density m g z * (Real.exp (g z) * ‖y z 1‖) ^ 2 := by
    refine ((continuous_density hg).mul ((hg.continuous.rexp.mul
      (contDiff_apply hy 1).continuous.norm).pow 2)).integrable_of_hasCompactSupport
        ((hasCompactSupport_apply hyc 1).mono fun z hz hz' => hz ?_)
    simp [hz']
  have h1 := integral_mono_of_nonneg (μ := volume) (f := fun z => ‖m‖ ^ 2 * (‖x z‖ ^ 2 + ‖y z‖ ^ 2))
    (.of_forall fun z => by rw [Pi.zero_apply]; positivity)
    (((hi3.fun_add hi4).const_mul 2).fun_add ((hi1.fun_add hi2).const_mul (2 * K ^ 2)))
    (.of_forall fun z => ?_)
  · rw [integral_const_mul, integral_add ((hi3.fun_add hi4).const_mul 2)
      ((hi1.fun_add hi2).const_mul _), integral_const_mul, integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (integral_productVariation_le (m := m) hg hx hy hxc hyc hκ)
      (sq_nonneg K)
    have h3 := integral_second_le (m := m) hg hx hy hxc hyc hκ hK
    linarith [mul_le_mul_of_nonneg_left h1 hκ]
  · have hE : Real.exp (g z) * Real.exp (-g z) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : ‖m‖ = Real.exp (g z) * ‖betaSection m g z‖ := by
      rw [betaSection, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      linear_combination (-‖m‖) * hE
    have h3 : ‖m‖ ^ 2 * ‖x z 1‖ ^ 2 ≤ 2 * (K ^ 2 * ‖productVariation m g x y z‖ ^ 2) +
        2 * (‖profileSection g z‖ ^ 2 * (Real.exp (g z) * ‖y z 1‖) ^ 2) := by
      have h4 : ‖m‖ * ‖x z 1‖ ≤ K * ‖productVariation m g x y z‖ +
          ‖profileSection g z‖ * (Real.exp (g z) * ‖y z 1‖) := by
        have h5 : conj (betaSection m g z) * x z 1 =
            productVariation m g x y z - profileSection g z * conj (y z 1) := by
          rw [productVariation, add_sub_cancel_left]
        have h6 := (congrArg norm h5).trans_le (norm_sub_le _ _)
        rw [norm_mul, norm_mul, norm_conj, norm_conj] at h6
        rw [h2, mul_assoc]
        refine (mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le).trans ?_
        linarith [mul_le_mul_of_nonneg_right (hK z) (norm_nonneg (productVariation m g x y z))]
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      refine (pow_le_pow_left₀ (by positivity) h4 2).trans ?_
      linarith [sq_nonneg (K * ‖productVariation m g x y z‖ -
        ‖profileSection g z‖ * (Real.exp (g z) * ‖y z 1‖))]
    have h4 : ‖m‖ ^ 2 * ‖y z 0‖ ^ 2 ≤ K ^ 2 * (‖betaSection m g z‖ ^ 2 * ‖y z 0‖ ^ 2) := by
      rw [h2, mul_pow, mul_assoc]
      gcongr
      exact hK z
    have h5 : ‖m‖ ^ 2 * ‖y z 1‖ ^ 2 =
        ‖betaSection m g z‖ ^ 2 * (Real.exp (g z) * ‖y z 1‖) ^ 2 := by
      rw [h2]
      ring
    dsimp only
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      density]
    have h6 : 0 ≤ ‖m‖ ^ 2 * ‖x z 0‖ ^ 2 +
        ‖betaSection m g z‖ ^ 2 * (Real.exp (g z) * ‖y z 1‖) ^ 2 := by positivity
    have h7 : 0 ≤ K ^ 2 * (‖betaSection m g z‖ ^ 2 * ‖y z 0‖ ^ 2 +
        2 * ‖profileSection g z‖ ^ 2 * ‖y z 0‖ ^ 2) := by positivity
    linarith

end Integrals

/-- **The linearised equations are invertible**, with the sharp bound. -/
theorem exists_le_hessian (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 →
    IsPotential κ c m g → ∀ x y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → ContDiff ℝ ∞ y →
      HasCompactSupport x → HasCompactSupport y →
        ‖m‖ ^ 2 * ∫ z, (‖x z‖ ^ 2 + ‖y z‖ ^ 2) ≤
          C * (‖m‖ ^ (4 / 3 : ℝ) + c ^ 2) * ∫ z, ‖hessian κ m g x y z‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_exp_sq_le hκ
  refine ⟨5 * C / κ, by positivity, fun {c m g} hm hg x y hx hy hxc hyc => ?_⟩
  have h1 := norm_sq_mul_integral_le (m := m) hg.contDiff hx hy hxc hyc hκ.le
    fun z => Real.le_sqrt_of_sq_le (h hm hg z)
  rw [Real.sq_sqrt (by positivity), ← le_div_iff₀' hκ] at h1
  refine h1.trans_eq ?_
  ring

end SeibergWitten.ZeroLine
