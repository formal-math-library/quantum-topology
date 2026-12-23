/-
The curve of one framed leg in its square root frame.
-/
import Canon.Lemmas.TopologicalVertex.FramedCurve
import Canon.Lemmas.TopologicalRecursion.Local.LaplaceFramedCurve
import Canon.Lemmas.TopologicalRecursion.Local.LocalFrame
import Canon.Lemmas.TopologicalRecursion.Local.MumfordNumbers

/-!
# The curve of one framed leg at its ramification point

The framed curve has the ramification point `a = 1 / (1 - F)`, where
`dx' a = D = (1 - F)^3 / F`.  In the frame `ρ` with
`dx = D ρ dρ`, `ρ' a = 1`, the Taylor coefficients of `dy` and of the bidifferential with one
point at `a` are those of the moved modes of the series `R`, the Bernoulli exponential of the
weights `1, -F, F - 1` with its variable scaled by `D`.

## Main definitions

* `TopologicalVertex.OneLeg.curveScale`: the number `D`.
* `TopologicalVertex.OneLeg.expCoeff`, `TopologicalVertex.OneLeg.frameSeries`: `R` and its
  logarithm.

## Main results

* `TopologicalVertex.OneLeg.exists_frame`: the frame.
* `TopologicalVertex.OneLeg.isExpSeries_frameSeries`,
  `TopologicalVertex.OneLeg.isUnitarySeries_frameSeries`: the series.
* `TopologicalVertex.OneLeg.taylorCoeff_pull_framedDy`: the translation.
* `TopologicalVertex.OneLeg.exists_regularPart`: the propagator.
-/

noncomputable section

namespace TopologicalVertex.OneLeg

open Filter Homfly.TorusKnot TopologicalRecursion TopologicalRecursion.Local
open scoped Topology Nat

variable {F : ℂ}

/-- The derivative of `dx` at the ramification point. -/
def curveScale (F : ℂ) : ℂ :=
  (1 - F) ^ 3 / F

/-- The coefficients of the logarithm of `R`. -/
def expCoeff (F : ℂ) (k : ℕ) : ℂ :=
  curveScale F ^ k * (((-1) ^ (k + 1) * bernoulli (k + 1) / (k + 1) : ℚ) *
    (1 + (-F)⁻¹ ^ k - (1 - F)⁻¹ ^ k)) / k

/-- The coefficients of `R`. -/
def frameSeries (F : ℂ) (m : ℕ) : ℂ :=
  curveScale F ^ m * PowerSeries.coeff m (framedStirling (-F)⁻¹ (1 + -F)⁻¹ (-1) (-1))

/-- `dx` as one fraction. -/
theorem framedDx_eq_div {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    framedDx F s = (1 - (1 - F) * s) / (1 - s) / s := by
  have : 1 - s ≠ 0 := sub_ne_zero.2 h1.symm
  rw [framedDx_eq h0 h1]
  field_simp
  ring

/-- The ramification point as an inverse. -/
theorem framedBranchPoint_eq (F : ℂ) : framedBranchPoint F = (1 - F)⁻¹ :=
  one_div _

/-- The ramification point is neither `0` nor `1`. -/
theorem point_ne (hF : F ≠ 0) (hF1 : F ≠ 1) : (1 - F)⁻¹ ≠ 0 ∧ (1 - F)⁻¹ ≠ 1 := by
  rw [← framedBranchPoint_eq]
  exact ⟨framedBranchPoint_ne_zero hF1, framedBranchPoint_ne_one hF hF1⟩

/-- The scale is not zero. -/
theorem curveScale_ne_zero (hF : F ≠ 0) (hF1 : F ≠ 1) : curveScale F ≠ 0 :=
  div_ne_zero (pow_ne_zero 3 (sub_ne_zero.2 hF1.symm)) hF

/-- **The frame**, normalised by `ρ' a = 1`. -/
theorem exists_frame (hF : F ≠ 0) (hF1 : F ≠ 1) {σ : ℂ → ℂ}
    (hσ : IsDeckInvolution (framedDx F) (framedBranchPoint F) σ) :
    ∃ ρ τ : ℂ → ℂ,
      IsLocalFrame (framedDx F) framedDy σ (framedBranchPoint F) ρ τ (curveScale F) ∧
        deriv τ 0 = 1 := by
  obtain ⟨-, -, -, -, hdx, h0, hne⟩ := id hσ
  have h0' := framedBranchPoint_ne_zero (f := F) hF1
  have h1' := framedBranchPoint_ne_one hF hF1
  obtain ⟨ρ, hρ, hρ0, hρ1, he⟩ := exists_squareRootCoordinate hdx h0 hne
  obtain ⟨τ, hτ, hτ0, hτ1, hl, hr⟩ := exists_localInverse hρ (by rw [hρ1]; exact one_ne_zero)
  rw [hρ0] at hτ hτ0 hτ1 hr
  rw [deriv_framedDx_branchPoint hF hF1] at he
  refine ⟨ρ, τ, ⟨hσ, analyticAt_framedDy h0' h1', ?_, hρ, hρ0, hτ, hτ0, hl, hr,
    curveScale_ne_zero hF hF1, he⟩, by simp [hτ1, hρ1]⟩
  rw [framedDy_eq h0']
  exact div_ne_zero (by norm_num) (sub_ne_zero.2 h1'.symm)

/-- The series is the exponential. -/
theorem isExpSeries_frameSeries (F : ℂ) : IsExpSeries (expCoeff F) (frameSeries F) := by
  have hr : (fun m => frameSeries F m) = fun m => PowerSeries.coeff m
      (SymmetricFunction.completeSeries fun k => curveScale F ^ k *
        (algebraMap ℚ ℂ ((-1) ^ (k + 1) * bernoulli (k + 1) / (k + 1)) *
          (1 + (-F)⁻¹ ^ k - (1 + -F)⁻¹ ^ k))) := by
    funext m
    rw [frameSeries, framedStirling_neg_one_neg_one, ← rescale_completeSeries,
      PowerSeries.coeff_rescale]
  have hp : ∀ L : ℕ, ((L : ℂ) + 1) * expCoeff F (L + 1) = curveScale F ^ (L + 1) *
      (algebraMap ℚ ℂ ((-1) ^ (L + 1 + 1) * bernoulli (L + 1 + 1) / ((L + 1 : ℕ) + 1)) *
        (1 + (-F)⁻¹ ^ (L + 1) - (1 + -F)⁻¹ ^ (L + 1))) := fun L => by
    rw [expCoeff, eq_ratCast, show (1 : ℂ) + -F = 1 - F by ring, Nat.cast_succ]
    field_simp
    push_cast
    ring
  refine ⟨?_, fun m => ?_, fun l hl => ?_⟩
  · simp [congrFun hr 0]
  · rw [congrFun hr (m + 1)]
    have h := congrArg (PowerSeries.coeff m) (SymmetricFunction.derivative_completeSeries
      (fun k => curveScale F ^ k *
        (algebraMap ℚ ℂ ((-1) ^ (k + 1) * bernoulli (k + 1) / (k + 1)) *
          (1 + (-F)⁻¹ ^ k - (1 + -F)⁻¹ ^ k))))
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
        PowerSeries.coeff i _ * PowerSeries.coeff j _] at h
    rw [mul_comm, h]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [SymmetricFunction.powerSumSeries, PowerSeries.coeff_mk, hp, congrFun hr (m - L)]
  · rcases Nat.eq_zero_or_pos l with rfl | hpos
    · simp [expCoeff]
    · rw [expCoeff, bernoulli_eq_zero_of_odd hl.add_one (by omega)]
      simp

/-- The series is unitary. -/
theorem isUnitarySeries_frameSeries (F : ℂ) : IsUnitarySeries (frameSeries F) := fun M => by
  have h := congrArg (PowerSeries.coeff M)
    (framedStirling_mul_rescale_neg_one (R := ℂ) (-F)⁻¹ (1 + -F)⁻¹)
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
    PowerSeries.coeff i _ * PowerSeries.coeff j _, PowerSeries.coeff_one] at h
  calc ∑ m ∈ Finset.range (M + 1), (-1) ^ m * frameSeries F m * frameSeries F (M - m)
      = curveScale F ^ M * if M = 0 then 1 else 0 := by
        rw [← h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [frameSeries, frameSeries, PowerSeries.coeff_rescale]
        conv_rhs => rw [← Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)),
          pow_add, Nat.add_sub_cancel_left]
        ring
    _ = _ := by split_ifs with hM <;> simp [hM]

section Frame

variable {σ ρ τ : ℂ → ℂ}
  (hτ : IsLocalFrame (framedDx F) framedDy σ (framedBranchPoint F) ρ τ (curveScale F))
  (hτ1 : deriv τ 0 = 1) (hF : F ≠ 0) (hF1 : F ≠ 1)

omit hτ in
/-- The Taylor coefficients of a germ are those of its series. -/
theorem taylorCoeff_zero_eq (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff 0 n f = PowerSeries.coeff n (taylorSeries f) := by
  simp [taylorCoeff, taylorSeries]

include hτ hτ1

/-- The series of the inverse of the frame. -/
theorem taylorSeries_sub_facts :
    AnalyticAt ℂ (fun u => τ u - (1 - F)⁻¹) 0 ∧
      PowerSeries.constantCoeff (taylorSeries fun u => τ u - (1 - F)⁻¹) = 0 ∧
      PowerSeries.coeff 1 (taylorSeries fun u => τ u - (1 - F)⁻¹) = 1 ∧
      PowerSeries.derivative ℂ (taylorSeries fun u => τ u - (1 - F)⁻¹) =
        taylorSeries (deriv τ) := by
  refine ⟨hτ.analyticAt_inv.fun_sub analyticAt_const, ?_, ?_, ?_⟩
  · simp [hτ.inv_zero, framedBranchPoint_eq]
  · simp [taylorSeries, iteratedDeriv_one, hτ1]
  · rw [← taylorSeries_deriv]
    congr 1
    funext u
    simp

include hF hF1

/-- The inverse of the frame is a coordinate of the framed curve. -/
theorem isFramedCoordinate :
    IsFramedCoordinate (-F) (-curveScale F) (taylorSeries fun u => τ u - (1 - F)⁻¹) := by
  obtain ⟨han, h0, h1, hd⟩ := taylorSeries_sub_facts hτ hτ1
  obtain ⟨hp0, hp1⟩ := point_ne hF hF1
  have hb : (1 - F) ≠ 0 := sub_ne_zero.2 hF1.symm
  refine ⟨neg_ne_zero.2 hF, by rwa [← sub_eq_add_neg], h0, by rw [h1]; exact one_ne_zero, ?_⟩
  have he : (fun u => (1 + -F) * (τ u - (1 - F)⁻¹) * deriv τ u) =ᶠ[𝓝 0] fun u =>
      -curveScale F * u * ((1 + -F)⁻¹ + (τ u - (1 - F)⁻¹)) *
        (-F / (1 + -F) - (τ u - (1 - F)⁻¹)) := by
    filter_upwards [hτ.tendsto_inv.eventually hτ.dx_eq, hτ.coord_inv, hτ.eventually_deriv_mul,
      (show Tendsto τ (𝓝 0) (𝓝 (1 - F)⁻¹) by
        simpa [framedBranchPoint_eq] using hτ.tendsto_inv).eventually
          ((eventually_ne_nhds hp0).and (eventually_ne_nhds hp1))]
      with u hu hρ hd' hne
    rw [framedDx_eq_div hne.1 hne.2, hρ] at hu
    have h1' : 1 - τ u ≠ 0 := sub_ne_zero.2 hne.2.symm
    have e : (1 - (1 - F) * τ u) * deriv τ u = curveScale F * u * ((1 - τ u) * τ u) := by
      field_simp [hne.1] at hu
      linear_combination deriv τ u * hu + curveScale F * u * ((1 - τ u) * τ u) * hd'
    have hone : (1 : ℂ) - (1 - F)⁻¹ = -F / (1 - F) := by
      field_simp
      ring
    rw [show (1 : ℂ) + -F = 1 - F by ring, ← hone]
    linear_combination -e - (deriv τ u) * mul_inv_cancel₀ hb
  have hT := taylorSeries_congr he
  have hid : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
  have hτa := hτ.analyticAt_inv
  rw [taylorSeries_mul (analyticAt_const.fun_mul han) hτa.deriv,
    taylorSeries_mul analyticAt_const han, taylorSeries_const,
    taylorSeries_mul ((analyticAt_const.fun_mul hid).fun_mul
      (analyticAt_const.fun_add han)) (analyticAt_const.fun_sub han),
    taylorSeries_mul (analyticAt_const.fun_mul hid) (analyticAt_const.fun_add han),
    taylorSeries_mul analyticAt_const hid, taylorSeries_const, taylorSeries_id,
    taylorSeries_add analyticAt_const han, taylorSeries_const, ← hd,
    show (fun u => -F / (1 + -F) - (τ u - (1 - F)⁻¹)) =
      fun u => -F / (1 + -F) + (-1) * (τ u - (1 - F)⁻¹) from funext fun u => by ring,
    taylorSeries_add analyticAt_const (analyticAt_const.fun_mul han), taylorSeries_const,
    taylorSeries_mul analyticAt_const han, taylorSeries_const] at hT
  rw [hT, map_neg, map_neg, map_one]
  ring

/-- **The translation**: the Taylor coefficients of `dy` in the frame. -/
theorem taylorCoeff_pull_framedDy (J : ℕ) :
    F / ((1 - F) * curveScale F) * curveScale F *
        taylorCoeff 0 (2 * J) (pull τ framedDy) = frameSeries F J * modeNum (-1 - J) := by
  have hσ := isFramedCoordinate hτ hτ1 hF hF1
  obtain ⟨han, h0, h1, hd⟩ := taylorSeries_sub_facts hτ hτ1
  obtain ⟨hp0, hp1⟩ := point_ne hF hF1
  have hb : (1 - F) ≠ 0 := sub_ne_zero.2 hF1.symm
  have hD := curveScale_ne_zero hF hF1
  set S := taylorSeries fun u => τ u - (1 - F)⁻¹ with hS
  set q : ℂ := -F / (1 + -F) with hq
  have hq1 : q = 1 - (1 - F)⁻¹ := by
    rw [hq, show (1 : ℂ) + -F = 1 - F by ring]
    field_simp
    ring
  have hq0 : q ≠ 0 := by rw [hq1]; exact sub_ne_zero.2 hp1.symm
  have hne : τ 0 ≠ 1 := by rwa [hτ.inv_zero, framedBranchPoint_eq]
  have hne0 : τ 0 ≠ 0 := by rwa [hτ.inv_zero, framedBranchPoint_eq]
  have hpull : AnalyticAt ℂ (pull τ framedDy) 0 :=
    (AnalyticAt.comp (g := framedDy) (by rw [hτ.inv_zero]; exact hτ.analyticAt_dy)
      hτ.analyticAt_inv).fun_mul hτ.analyticAt_inv.deriv
  have he : (fun u => (q + (-1) * (τ u - (1 - F)⁻¹)) * pull τ framedDy u) =ᶠ[𝓝 0]
      fun u => (-1) * deriv τ u := by
    filter_upwards [hτ.analyticAt_inv.continuousAt.eventually_ne hne,
      hτ.analyticAt_inv.continuousAt.eventually_ne hne0] with u hu hu0
    have : 1 - τ u ≠ 0 := sub_ne_zero.2 hu.symm
    rw [hq1, pull, framedDy_eq hu0, show (1 - (1 - F)⁻¹ + -1 * (τ u - (1 - F)⁻¹)) = 1 - τ u by ring]
    field_simp
  have hT := taylorSeries_congr he
  rw [taylorSeries_mul (analyticAt_const.fun_add (analyticAt_const.fun_mul han)) hpull,
    taylorSeries_add analyticAt_const (analyticAt_const.fun_mul han), taylorSeries_const,
    taylorSeries_mul analyticAt_const han, taylorSeries_const, ← hS,
    taylorSeries_mul analyticAt_const hτ.analyticAt_inv.deriv, taylorSeries_const, ← hd] at hT
  have hmap : PowerSeries.map (algebraMap ℂ ℂ) (PowerSeries.derivative ℂ S) =
      PowerSeries.derivative ℂ S := by
    rw [Algebra.algebraMap_self, PowerSeries.map_id]
    rfl
  have hcc : PowerSeries.constantCoeff (PowerSeries.C q - S) ≠ 0 := by
    rwa [map_sub, PowerSeries.constantCoeff_C, h0, sub_zero]
  have hL : powerFamily (logDerivLeft (-F) S) (0 : ℂ) = 1 := by
    ext n
    simp [powerFamily, SymmetricFunction.coeff_completeSeries, PowerSeries.coeff_one,
      SymmetricFunction.completeOfPowerSum_zero_fun]
  have hRone : powerFamily (logDerivRight (-F) S) (1 : ℂ) =
      PowerSeries.C q⁻¹ * (PowerSeries.C q - S) := by
    rw [powerFamily_one (S := PowerSeries.C q⁻¹ * (PowerSeries.C q - S))]
    · rw [Algebra.algebraMap_self, PowerSeries.map_id]
      rfl
    · simp [h0, hq0]
    · rw [logDerivRight, ← hq, Derivation.leibniz, PowerSeries.derivative_C, map_sub,
        PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, zero_sub]
      linear_combination (PowerSeries.C q⁻¹ * PowerSeries.derivative ℂ S) *
        PowerSeries.inv_mul_cancel _ hcc
  have hP : taylorSeries (pull τ framedDy) =
      PowerSeries.C ((1 - F) / F) * framedDifferential (-F) S (0 : ℂ) (-1) := by
    have hneg : powerFamily (logDerivRight (-F) S) (-1 : ℂ) *
        (PowerSeries.C q⁻¹ * (PowerSeries.C q - S)) = 1 := by
      rw [← hRone, ← powerFamily_add, neg_add_cancel]
      ext n
      simp [powerFamily, SymmetricFunction.coeff_completeSeries, PowerSeries.coeff_one,
        SymmetricFunction.completeOfPowerSum_zero_fun]
    have hne' : (PowerSeries.C q - S) ≠ 0 := fun h => hcc (by rw [h, map_zero])
    refine mul_left_cancel₀ hne' ?_
    rw [framedDifferential, hmap, hL, one_mul]
    have hcst : (PowerSeries.C ((1 - F) / F) : PowerSeries ℂ) = -PowerSeries.C q⁻¹ := by
      rw [← map_neg, hq, inv_div, show (1 : ℂ) + -F = 1 - F by ring]
      congr 1
      field_simp
    rw [hcst]
    rw [map_neg, map_one] at hT
    linear_combination hT + PowerSeries.derivative ℂ S * hneg
  have hk := congrArg (PowerSeries.coeff J) (hσ.framedTransform_eq (0 : ℂ) (-1))
  rw [framedTransform, coeff_gauss, PowerSeries.coeff_C_mul, framedStirling_zero_neg_one, h1,
    one_mul, Algebra.algebraMap_self, RingHom.id_apply] at hk
  rw [taylorCoeff_zero_eq, hP, PowerSeries.coeff_C_mul, frameSeries, ← hk, modeNum_neg, inv_pow,
    neg_pow (curveScale F)]
  have hdf : (((2 * J - 1)‼ : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have hm : ((-1 : ℂ) ^ J) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- **The propagator**: the pull-back of the bidifferential with one point at `a` is `ζ⁻²` plus a
germ with the coefficients of the moved mode `0`. -/
theorem exists_regularPart :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
      (∀ᶠ u in 𝓝[≠] (0 : ℂ),
        deriv τ 0 * deriv τ u / (τ u - (1 - F)⁻¹) ^ 2 = (u ^ 2)⁻¹ + h u) ∧
      ∀ k : ℕ, taylorCoeff 0 (2 * k) h = frameSeries F (k + 1) * modeNum (-1 - k) := by
  have hσ := isFramedCoordinate hτ hτ1 hF hF1
  obtain ⟨han, h0, h1, hd⟩ := taylorSeries_sub_facts hτ hτ1
  have hD := curveScale_ne_zero hF hF1
  have hspec := hσ.regularPart_spec
  have hprop := hσ.X_mul_gauss_regularPart
  set S := taylorSeries fun u => τ u - (1 - F)⁻¹ with hS
  set reg := regularPart S
  have hid : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
  set t := dslope (fun u => τ u - (1 - F)⁻¹) 0 with htdef
  have ht : AnalyticAt ℂ t 0 := analyticAt_dslope_self han
  have ht0 : t 0 = 1 := by simp [htdef, dslope_same, hτ1]
  have htu : ∀ u, τ u - (1 - F)⁻¹ = u * t u := fun u => by
    simpa [htdef, hτ.inv_zero, framedBranchPoint_eq] using (sub_smul_dslope (fun u => τ u - (1 - F)⁻¹) 0 u).symm
  set N := fun u => deriv τ 0 * deriv τ u / t u ^ 2 with hN
  have hNa : AnalyticAt ℂ N 0 :=
    (analyticAt_const.fun_mul hτ.analyticAt_inv.deriv).fun_div (ht.fun_pow 2) (by simp [ht0])
  have hST : S = PowerSeries.X * taylorSeries t := by
    rw [hS, ← taylorSeries_id, ← taylorSeries_mul hid ht]
    exact taylorSeries_congr (Eventually.of_forall htu)
  have hNt : (fun u => N u * (t u * t u)) =ᶠ[𝓝 0] fun u => deriv τ 0 * deriv τ u := by
    filter_upwards [ht.continuousAt.eventually_ne (show t 0 ≠ 0 by simp [ht0])] with u hu
    simp only [hN]
    field_simp
  have hNs := taylorSeries_congr hNt
  rw [taylorSeries_mul hNa (ht.fun_mul ht), taylorSeries_mul ht ht,
    taylorSeries_mul analyticAt_const hτ.analyticAt_inv.deriv, taylorSeries_const, ← hd, hτ1]
    at hNs
  rw [h1] at hspec
  have hNT : taylorSeries N = 1 + PowerSeries.X ^ 2 * reg := by
    have hne : (taylorSeries t * taylorSeries t : PowerSeries ℂ) ≠ 0 := fun h => by
      have := congrArg PowerSeries.constantCoeff h
      simp [ht0] at this
    refine mul_right_cancel₀ hne (hNs.trans (mul_left_cancel₀
      (pow_ne_zero 2 (PowerSeries.X_ne_zero (R := ℂ))) ?_))
    rw [hST] at hspec ⊢
    linear_combination hspec
  have hN0 : N 0 = 1 := by
    rw [← constantCoeff_taylorSeries N, hNT]
    simp
  set M := dslope N 0 with hM
  have hMa : AnalyticAt ℂ M 0 := analyticAt_dslope_self hNa
  have hM0 : M 0 = 0 := by
    have h := congrArg (PowerSeries.coeff 1) hNT
    simp [taylorSeries, iteratedDeriv_one, PowerSeries.coeff_X_pow_mul'] at h
    simp [hM, dslope_same, h]
  set h := dslope M 0 with hh
  have hha : AnalyticAt ℂ h 0 := analyticAt_dslope_self hMa
  have hexp : ∀ u, N u = 1 + u * (u * h u) := fun u => by
    have e1 : N u - 1 = u * M u := by
      simpa [hM, hN0] using (sub_smul_dslope N 0 u).symm
    have e2 : M u = u * h u := by
      simpa [hh, hM0] using (sub_smul_dslope M 0 u).symm
    rw [e2] at e1
    linear_combination e1
  refine ⟨h, hha, ?_, fun k => ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ht.continuousAt.eventually_ne (show t 0 ≠ 0 by simp [ht0]))]
      with u (hu : u ≠ 0) htu'
    have e := hexp u
    simp only [hN] at e
    rw [htu u, mul_pow]
    field_simp at e ⊢
    linear_combination e
  · have hTh : taylorSeries h = reg := by
      have e := taylorSeries_congr (Eventually.of_forall hexp : ∀ᶠ u in 𝓝 (0 : ℂ), N u = _)
      rw [hNT, taylorSeries_add analyticAt_const (hid.fun_mul (hid.fun_mul hha)),
        taylorSeries_mul hid (hid.fun_mul hha),
        taylorSeries_mul hid hha, taylorSeries_id, taylorSeries_const, map_one,
        add_right_inj, ← mul_assoc, ← pow_two] at e
      exact (mul_left_cancel₀ (pow_ne_zero 2 (PowerSeries.X_ne_zero (R := ℂ))) e).symm
    have hk := congrArg (PowerSeries.coeff (k + 1)) hprop
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_gauss, map_sub,
      PowerSeries.coeff_one, if_neg k.succ_ne_zero, zero_sub] at hk
    rw [taylorCoeff_zero_eq, hTh, frameSeries, modeNum_neg, ← neg_eq_iff_eq_neg.2 hk, inv_pow,
      neg_pow (curveScale F), pow_succ]
    have hdf : (((2 * k - 1)‼ : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
    have hm : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp

end Frame

end TopologicalVertex.OneLeg
