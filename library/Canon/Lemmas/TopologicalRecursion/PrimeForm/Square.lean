/-
The regularised Bergman kernel along one curve.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.CutKernel
import Canon.Lemmas.TopologicalRecursion.PrimeForm.Diagonal
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The regularised Bergman kernel along one curve

The Bergman kernel less the double pole of a form `θ` is integrated over the square of a curve.  The
exponential of half the integral is a product of values of an odd theta function and its derivative.

## Main definition

* `TopologicalRecursion.thetaSlope`: an odd theta function divided by the integral of `θ`.

## Main results

* `TopologicalRecursion.IsAbelMap.exp_integral_square`: the exponential of the integral.
* `TopologicalRecursion.IsAbelMap.exp_half_integral_square`: the exponential of half of it.
-/

noncomputable section

open Set Filter Metric StableMappingClass.Moduli Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations
open RiemannSurface (thetaWithCharacteristic)
open Checks.RiemannTheta (differentiable_thetaWithCharacteristic)
open scoped Topology Manifold Real ComplexConjugate

namespace TopologicalRecursion

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {μ ν : Fin g → ℂ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace ℂ X] {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ} {a : X → Fin g → ℂ} {γ : ℝ → X}
  {θ : X → ℂ}

/-- Integrals over a part of a curve. -/
theorem integral_eq_sub_of_continuousOn {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ r in s..t, f r = (∫ r in (0 : ℝ)..t, f r) - ∫ r in (0 : ℝ)..s, f r := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, IntervalIntegrable f MeasureTheory.volume 0 t := fun t ht =>
    (hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  exact (intervalIntegral.integral_interval_sub_left (h1 t ht) (h1 s hs)).symm

/-- The quotient of an odd theta function and the integral of the form `θ` along a curve, with its
value on the diagonal. -/
def thetaSlope (τ : Matrix (Fin g) (Fin g) ℂ) (μ ν : Fin g → ℂ) (η : Fin g → X → ℂ)
    (a : X → Fin g → ℂ) (θ : X → ℂ) (γ : ℝ → X) (t : ℝ) : ℝ → ℂ :=
  Function.update (fun s => thetaWithCharacteristic τ μ ν (abelLift η a γ s - abelLift η a γ t) /
    ∫ r in t..s, formAlong θ γ r) t
      (fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k (γ t)) / θ (γ t))

/-- Its value on the diagonal. -/
theorem thetaSlope_self (t : ℝ) : thetaSlope τ μ ν η a θ γ t t =
    fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k (γ t)) / θ (γ t) :=
  Function.update_self _ _ _

/-- Its other values. -/
theorem thetaSlope_of_ne {s t : ℝ} (h : s ≠ t) : thetaSlope τ μ ν η a θ γ t s =
    thetaWithCharacteristic τ μ ν (abelLift η a γ s - abelLift η a γ t) /
      ∫ r in t..s, formAlong θ γ r :=
  Function.update_of_ne h _ _

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]

/-- This quotient is continuous. -/
theorem continuousOn_thetaSlope (h : IsPeriodData A B η τ)
    (h0 : thetaWithCharacteristic τ μ ν 0 = 0) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (hi : InjOn γ (Icc 0 1))
    (hθ : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (chartCoeff θ (γ t)) (extChartAt 𝓘(ℂ) (γ t) (γ t)) ∧
      θ (γ t) ≠ 0)
    (hu : InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong θ γ t) (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hT : fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k (γ t)) ≠ 0) :
    ContinuousOn (thetaSlope τ μ ν η a θ γ t) (Icc 0 1) := by
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  have hc := continuousOn_formAlong hγ fun t ht => (hθ t ht).1
  refine continuousOn_update_iff.2 ⟨fun s hs => ?_, fun _ =>
    (tendsto_theta_div (a := a) h h0 hγ hi hc ht (hθ t ht).1 (hθ t ht).2 hT).1⟩
  refine ContinuousWithinAt.div (((differentiable_thetaWithCharacteristic hτ' μ
    ν).continuous.continuousAt.comp ((hasDerivAt_abelLift h.holomorphic a hγ s).continuousAt.sub
      continuousAt_const)).continuousWithinAt) ?_ ?_
  · refine ((((intervalIntegral.continuousOn_primitive_interval'
      (hc.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc).mono
        Icc_subset_uIcc) s hs.1).mono sdiff_subset |>.sub continuousWithinAt_const).congr_of_mem
          (fun s hs => integral_eq_sub_of_continuousOn hc ht hs.1) hs
  · rw [integral_eq_sub_of_continuousOn hc ht hs.1]
    exact sub_ne_zero.2 (hu.ne hs.1 ht hs.2)

/-- **The integral of the regularised Bergman kernel over a square**, up to its sign. -/
theorem IsAbelMap.exp_integral_square (h : IsPeriodData A B η τ) (ha : IsAbelMap η τ a)
    {K : X → X → ℂ} (hK : IsNormalised h.isMarking K)
    (hodd : ∀ w, thetaWithCharacteristic τ μ ν (-w) = -thetaWithCharacteristic τ μ ν w)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hi : InjOn γ (Icc 0 1))
    (hθ : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (chartCoeff θ (γ t)) (extChartAt 𝓘(ℂ) (γ t) (γ t)) ∧
      θ (γ t) ≠ 0)
    (hu : InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong θ γ t) (Icc 0 1))
    (hT' : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k (γ t)) ≠ 0)
    {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    Complex.exp (∫ s in (0 : ℝ)..q, ∫ t in (0 : ℝ)..q,
      (formAlong (fun p => formAlong (K p) γ t) γ s -
        formAlong θ γ s * formAlong θ γ t / (∫ r in t..s, formAlong θ γ r) ^ 2)) *
      thetaSlope τ μ ν η a θ γ 0 q ^ 2 =
        thetaSlope τ μ ν η a θ γ 0 0 * thetaSlope τ μ ν η a θ γ q q := by
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  have hT0 : thetaWithCharacteristic τ μ ν 0 = 0 := by
    have h1 := hodd 0
    rw [neg_zero] at h1
    exact self_eq_neg.1 h1
  have hPc := fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
    continuousOn_thetaSlope (a := a) h hT0 hγ hi hθ hu ht (hT' t ht)
  obtain ⟨R, hR, hRW⟩ := exists_continuous_eq_offDiag
    (F := fun a b => formAlong (fun p => formAlong (K p) γ b) γ a -
      formAlong θ γ a * formAlong θ γ b / (∫ r in b..a, formAlong θ γ r) ^ 2)
    fun _ ha _ hb => exists_tendsto_kernel_sub hK hγ hi hθ hu ha hb
  have hc := continuousOn_formAlong hγ fun t ht => (hθ t ht).1
  set T := thetaWithCharacteristic τ μ ν
  have hT : Differentiable ℂ T := differentiable_thetaWithCharacteristic hτ' μ ν
  set U : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..s, formAlong θ γ t
  have hUI : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ∫ r in s..t, formAlong θ γ r = U t - U s := fun hs ht =>
    integral_eq_sub_of_continuousOn hc hs ht
  have hUd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt U (formAlong θ γ s) s := fun s hs =>
    intervalIntegral.integral_hasDerivAt_right ((hc.mono (Icc_subset_Icc_right
      hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (hc.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hUc : ContinuousOn U (Icc 0 1) := (intervalIntegral.continuousOn_primitive_interval'
    (hc.intervalIntegrable_of_Icc zero_le_one) left_mem_uIcc).mono Icc_subset_uIcc
  have hUne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≠ t → U s - U t ≠ 0 :=
    fun s hs t ht hst => sub_ne_zero.2 (hu.ne hs ht hst)
  set α := abelLift η a γ
  set N : ℝ → ℝ → ℂ := fun s t => fderiv ℂ T (α s - α t) (fun k => formAlong (η k) γ s) /
    T (α s - α t) - formAlong θ γ s / (U s - U t)
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≠ t → T (α s - α t) ≠ 0 ∧
      HasDerivAt (fun t => fderiv ℂ T (α s - α t) (fun k => formAlong (η k) γ s) / T (α s - α t))
        (formAlong (fun p => formAlong (K p) γ t) γ s) t := fun s hs t ht hst =>
    ha.hasDerivAt_kernel h hK hodd hγ hγ (hT' s hs) (hT' t ht) (hi.ne hs ht hst)
  have hq' : q ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hq
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hqI : Icc 0 q ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hq.2
  -- the inner integral
  have inner : ∀ s ∈ Ioo 0 q, ∫ t in (0 : ℝ)..q, R s t = N s q - N s 0 := fun s hs => by
    have hs' : s ∈ Icc (0 : ℝ) 1 := hqI (Ioo_subset_Icc_self hs)
    obtain ⟨-, c, hc'⟩ := tendsto_theta_div (a := a) h hT0 hγ hi hc hs' (hθ s hs').1 (hθ s hs').2
      (hT' s hs')
    have h1 := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (Function.update (N s) s (-velocity γ s * c)) (R s) hq.1.le (countable_singleton s) ?_ ?_
      (Continuous.intervalIntegrable (hR.comp (Continuous.prodMk_right s)) _ _)
    · rwa [Function.update_of_ne hs.2.ne', Function.update_of_ne hs.1.ne] at h1
    · refine continuousOn_update_iff.2 ⟨fun t ht => ?_, fun _ => ?_⟩
      · exact (key s hs' t (hqI ht.1) (Ne.symm ht.2)).2.continuousAt.continuousWithinAt.sub
          (continuousWithinAt_const.div (continuousWithinAt_const.sub
            ((hUc t (hqI ht.1)).mono (sdiff_subset.trans hqI))) (hUne s hs' t (hqI ht.1)
              (Ne.symm ht.2)))
      · refine ((hc'.mono_left (nhdsWithin_mono _ (sdiff_subset_sdiff_left hqI))).const_mul
          (-velocity γ s)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have h2 : (fun k => formAlong (η k) γ s) = velocity γ s • fun k => η k (γ s) :=
          funext fun k => mul_comm _ _
        have h3 := hodd (α s - α t)
        have h4 : fderiv ℂ T (-(α s - α t)) = fderiv ℂ T (α s - α t) :=
          fderiv_theta_neg hτ' hodd _
        rw [neg_sub] at h3 h4
        change -velocity γ s * (fderiv ℂ T (α t - α s) (fun k => η k (γ s)) / T (α t - α s) -
          θ (γ s) / ∫ r in s..t, formAlong θ γ r) = fderiv ℂ T (α s - α t)
            (fun k => formAlong (η k) γ s) / T (α s - α t) - θ (γ s) * velocity γ s / (U s - U t)
        rw [hUI hs' (hqI ht.1), h3, h4, h2, map_smul, smul_eq_mul, ← neg_sub (U s), div_neg,
          div_neg]
        ring
    · rintro t ⟨ht, hts⟩
      have ht' : t ∈ Icc (0 : ℝ) 1 := hqI (Ioo_subset_Icc_self ht)
      have hst : s ≠ t := Ne.symm hts
      refine (((key s hs' t ht' hst).2.sub ((hasDerivAt_const t (formAlong θ γ s)).div
        ((hUd t ⟨ht.1, ht.2.trans_le hq.2⟩).const_sub (U s))
          (hUne s hs' t ht' hst))).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [isOpen_ne.mem_nhds hts] with t' ht'
        exact Function.update_of_ne ht' _ _
      · rw [hRW s hs' t ht' hst, hUI ht' hs']
        ring
  -- the outer integral
  set P := thetaSlope τ μ ν η a θ γ
  have hPs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, s ≠ t →
      P t s = T (α s - α t) / (U s - U t) := fun t ht s hs hst =>
    (thetaSlope_of_ne hst).trans (congrArg (_ / ·) (hUI ht hs))
  have hP0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, P t s ≠ 0 := fun t ht s hs => by
    obtain rfl | hst := eq_or_ne s t
    · exact (thetaSlope_self s).trans_ne (div_ne_zero (hT' s ht) (hθ s ht).2)
    · rw [hPs t ht s hs hst]
      exact div_ne_zero (key s hs t ht hst).1 (hUne s hs t ht hst)
  have hPd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ t →
      HasDerivAt (P t) (N s t * P t s) s := fun t ht s hs hst => by
    have hs' := Ioo_subset_Icc_self hs
    have h1 := (key s hs' t ht hst).1
    have h2 := hUne s hs' t ht hst
    have h3 : HasDerivAt (fun s => T (α s - α t))
        (fderiv ℂ T (α s - α t) fun k => formAlong (η k) γ s) s :=
      ((hT _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
        ((hasDerivAt_abelLift h.holomorphic a hγ s).sub_const _)
    refine ((h3.div ((hUd s hs).sub_const _) h2).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_ne.mem_nhds hst, Icc_mem_nhds hs.1 hs.2] with r hr hr'
      exact hPs t ht r hr' hr
    · rw [hPs t ht s hs' hst]
      simp only [N]
      field_simp
  have h1 := eq_mul_exp_integral (G := fun s => P q s / P 0 s)
    (f := fun s => ∫ t in (0 : ℝ)..q, R s t) hq.1.le
    (((hPc q hq').div (hPc 0 h0) (hP0 0 h0)).mono hqI)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hR 0 q).continuousOn
    fun s hs => by
      have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le hq.2⟩
      have h2 := hP0 0 h0 s (Ioo_subset_Icc_self hs')
      refine ((hPd q hq' s hs' hs.2.ne).div (hPd 0 h0 s hs' hs.1.ne') h2).congr_deriv ?_
      rw [inner s hs]
      field_simp
  have h2 : ∫ s in (0 : ℝ)..q, ∫ t in (0 : ℝ)..q, R s t = _ :=
    intervalIntegral.integral_congr fun s hs =>
      integral_eq_of_eq_offDiag hRW (hqI (by rwa [uIcc_of_le hq.1.le] at hs)) h0 hq'
  have h3 : P q 0 = P 0 q := by
    rw [hPs q hq' 0 h0 hq.1.ne, hPs 0 h0 q hq' hq.1.ne', ← neg_sub (α q), ← neg_sub (U q), hodd,
      neg_div_neg_eq]
  have h6 := hP0 0 h0 q hq'
  have h7 := hP0 0 h0 0 h0
  rw [h2, h3, div_eq_iff h6] at h1
  rw [h1]
  field_simp

/-- **The integral of the regularised Bergman kernel over a square** in terms of an odd theta
function and a square root `r` of the quotient of its derivative and the form `θ`. -/
theorem IsAbelMap.exp_half_integral_square (h : IsPeriodData A B η τ) (ha : IsAbelMap η τ a)
    {K : X → X → ℂ} (hK : IsNormalised h.isMarking K)
    (hodd : ∀ w, thetaWithCharacteristic τ μ ν (-w) = -thetaWithCharacteristic τ μ ν w)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hi : InjOn γ (Icc 0 1))
    (hθ : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (chartCoeff θ (γ t)) (extChartAt 𝓘(ℂ) (γ t) (γ t)) ∧
      θ (γ t) ≠ 0)
    (hu : InjOn (fun s => ∫ t in (0 : ℝ)..s, formAlong θ γ t) (Icc 0 1))
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k (γ t)) ≠ 0)
    {r : ℝ → ℂ} (hr : ContinuousOn r (Icc 0 1))
    (hrT : ∀ t ∈ Icc (0 : ℝ) 1, r t ^ 2 * θ (γ t) =
      fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 fun k => η k (γ t)) :
    Complex.exp ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      (formAlong (fun p => formAlong (K p) γ t) γ s -
        formAlong θ γ s * formAlong θ γ t / (∫ r in t..s, formAlong θ γ r) ^ 2)) / 2) *
      (thetaWithCharacteristic τ μ ν (abelLift η a γ 1 - abelLift η a γ 0) /
        ∫ t in (0 : ℝ)..1, formAlong θ γ t) = r 0 * r 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hT0 : thetaWithCharacteristic τ μ ν 0 = 0 := by
    have h1 := hodd 0
    rw [neg_zero] at h1
    exact self_eq_neg.1 h1
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, thetaSlope τ μ ν η a θ γ t t = r t ^ 2 := fun t ht =>
    (thetaSlope_self t).trans ((div_eq_iff (hθ t ht).2).2 (hrT t ht).symm)
  have hr0 : ∀ t ∈ Icc (0 : ℝ) 1, r t ≠ 0 := fun t ht h2 => hT t ht (by
    rw [← hrT t ht, h2, zero_pow two_ne_zero, zero_mul])
  set D : ℝ → ℂ := fun q => ∫ s in (0 : ℝ)..q, ∫ t in (0 : ℝ)..q,
    (formAlong (fun p => formAlong (K p) γ t) γ s -
      formAlong θ γ s * formAlong θ γ t / (∫ r in t..s, formAlong θ γ r) ^ 2)
  have hD : ContinuousOn D (Icc 0 1) := (continuousOn_integral_square_offDiag
    fun _ ha _ hb => exists_tendsto_kernel_sub hK hγ hi hθ hu ha hb).comp
      (Continuous.prodMk_right (0 : ℝ)).continuousOn fun q hq => ⟨h0, hq⟩
  have h2 : Complex.exp (D 0 / 2) * thetaSlope τ μ ν η a θ γ 0 0 = r 0 * r 0 := by
    rw [show D 0 = 0 from intervalIntegral.integral_same, zero_div, Complex.exp_zero, one_mul,
      hd 0 h0, sq]
  have h3 : EqOn (fun q => Complex.exp (D q / 2) * thetaSlope τ μ ν η a θ γ 0 q)
      (fun q => r 0 * r q) (Icc 0 1) := by
    refine isPreconnected_Icc.eq_of_sq_eq ((hD.div_const 2).cexp.mul (continuousOn_thetaSlope h
      hT0 hγ hi hθ hu h0 (hT 0 h0))) (hr.const_smul (r 0)) (fun q hq => ?_)
      (fun hq => mul_ne_zero (hr0 0 h0) (hr0 _ hq)) h0 h2
    change (Complex.exp (D q / 2) * thetaSlope τ μ ν η a θ γ 0 q) ^ 2 = (r 0 * r q) ^ 2
    obtain rfl | hq0 := eq_or_ne q 0
    · rw [h2]
    · rw [mul_pow, mul_pow, ← hd 0 h0, ← hd q hq, ← ha.exp_integral_square h hK hodd hγ hi hθ hu hT
        ⟨hq.1.lt_of_ne' hq0, hq.2⟩, ← Complex.exp_nat_mul, Nat.cast_two,
        mul_div_cancel₀ _ two_ne_zero]
  rw [← thetaSlope_of_ne one_ne_zero]
  exact h3 h1

end TopologicalRecursion

end
