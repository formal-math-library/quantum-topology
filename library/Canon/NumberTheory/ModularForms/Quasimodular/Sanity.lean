import Canon.Lemmas.ComplementaryLemmas.ModularForms.SlashGrowth
import Canon.NumberTheory.ModularForms.Quasimodular
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.NormTrace

noncomputable section

open UpperHalfPlane hiding I
open ComplementaryLemmas Complex Filter Asymptotics EisensteinSeries
open Matrix.SpecialLinearGroup (toGL)
open scoped Real Manifold MatrixGroups DirectSum Derivative Topology ArithmeticFunction.sigma
open scoped Pointwise

namespace ModularForm

/-- `Γ₁ = SL(2, ℤ)` as a subgroup of `SL(2, ℝ)`. -/
abbrev levelOneSL : Subgroup SL(2, ℝ) := (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ)).range

lemma levelOneSL_smul (g : SL(2, ℤ)) (z : ℍ) :
    Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) g • z = g • z := by
  ext1
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [Matrix.SpecialLinearGroup.map_apply_coe]

lemma levelOneSL_denom (g : SL(2, ℤ)) (z : ℍ) :
    denom (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) g : GL (Fin 2) ℝ) z = denom g z := rfl

lemma levelOneSL_entry (g : SL(2, ℤ)) :
    (((Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) g) 1 0 : ℝ) : ℂ) = (g 1 0 : ℂ) := by
  simp [Matrix.SpecialLinearGroup.map_apply_coe]

/-- `E₂(γz) = (cz + d)² E₂(z) - 6ic(cz + d)/π` (Mathlib's `E2_slash_action`, solved). -/
lemma E2_smul (g : SL(2, ℤ)) (z : ℍ) :
    E2 (g • z) = denom g z ^ 2 * E2 z - 6 * I * g 1 0 * denom g z / π := by
  have h := congr_fun (E2_slash_action g) z
  rw [ModularForm.SL_slash_apply] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2, riemannZeta_two] at h
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd : denom g z ≠ 0 := denom_ne_zero _ _
  rw [zpow_neg, zpow_two, ← sq] at h
  have hw : E2 (g • z) = denom g z ^ 2 * (E2 (g • z) * (denom g z ^ 2)⁻¹) := by
    rw [mul_comm (E2 _), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hd), one_mul]
  rw [hw, h]
  field_simp

/-- `E₂*(γz) = (cz + d)² E₂*(z)` on `SL(2, ℤ)` (`Im(γz) = y/|cz + d|²`). -/
lemma E2Star_smul (g : SL(2, ℤ)) (z : ℍ) : E2Star (g • z) = denom g z ^ 2 * E2Star z := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  have hd : denom g z ≠ 0 := denom_ne_zero _ _
  have hw : (starRingEnd ℂ) (z : ℂ) = z - 2 * z.im * I := by
    apply Complex.ext <;> simp
    ring
  have hconj : (starRingEnd ℂ) (denom g z) = denom g z - 2 * (g 1 0 : ℂ) * z.im * I := by
    simp only [ModularGroup.denom_apply, map_add, map_mul, map_intCast, hw]
    ring
  have hc : denom g z - 2 * (g 1 0 : ℂ) * z.im * I ≠ 0 := by
    rw [← hconj]
    exact (map_ne_zero _).mpr hd
  have him : (((g • z).im : ℝ) : ℂ) =
      z.im / (denom g z * (denom g z - 2 * (g 1 0 : ℂ) * z.im * I)) := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.ofReal_div, ← Complex.mul_conj, hconj]
  simp only [E2Star, him, E2_smul]
  field_simp
  ring

lemma almostHolomorphicSum_zero_apply (v : Fin 1 → holomorphicSubexpGrowth) (z : ℍ) :
    almostHolomorphicSum 0 v z = (v 0 : ℍ → ℂ) z := by
  simp [almostHolomorphicSum]

/-- A holomorphic `f` with `|f(z)| ≤ K (1 + |x| + y + 1/y)^N` on `ℍ` is in `Hol₀(ℍ)`. -/
lemma mem_holomorphicSubexpGrowth_of_bound {f : ℍ → ℂ} (hf : MDiff f) (K : ℝ) (N : ℕ)
    (hb : ∀ z : ℍ, ‖f z‖ ≤ K * (1 + |z.re| + z.im + z.im⁻¹) ^ N) :
    f ∈ holomorphicSubexpGrowth := by
  have hK : 0 ≤ K := by
    have := UpperHalfPlane.I.im_pos
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb UpperHalfPlane.I)) (by positivity)
  refine ⟨hf, fun C hC R ↦ ?_⟩
  have key {t : ℝ} (ht : 1 ≤ t) {z : ℍ} (hz : |z.re| ≤ R) (h1 : z.im + z.im⁻¹ ≤ 2 * t) :
      ‖f z‖ ≤ K * (3 + |R|) ^ N * (N.factorial / C ^ N) * ‖Real.exp (C * t)‖ := by
    have hy := z.im_pos
    have h2 : (C * t) ^ N / N.factorial ≤ Real.exp (C * t) :=
      Real.pow_div_factorial_le_exp _ (by positivity) N
    have h3 : 1 + |z.re| + z.im + z.im⁻¹ ≤ (3 + |R|) * t := by
      nlinarith [hz.trans (le_abs_self R), abs_nonneg R]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖f z‖ ≤ K * (1 + |z.re| + z.im + z.im⁻¹) ^ N := hb z
      _ ≤ K * ((3 + |R|) * t) ^ N := by gcongr
      _ = K * (3 + |R|) ^ N * (N.factorial / C ^ N) * ((C * t) ^ N / N.factorial) := by
        have : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
        rw [mul_pow, mul_pow]
        field_simp
      _ ≤ K * (3 + |R|) ^ N * (N.factorial / C ^ N) * Real.exp (C * t) := by gcongr
  constructor <;> refine IsBigO.of_bound (K * (3 + |R|) ^ N * (N.factorial / C ^ N)) ?_
  · filter_upwards [mem_inf_of_left ((eventually_ge_atTop (1 : ℝ)).comap UpperHalfPlane.im),
      mem_inf_of_right (mem_principal_self _)] with z hz hx
    exact key hz hx (by linarith [inv_le_one_of_one_le₀ hz])
  · filter_upwards [mem_inf_of_left ((eventually_mem_set.mpr
      (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).comap UpperHalfPlane.im),
      mem_inf_of_right (mem_principal_self _)] with z hz hx
    have : 1 ≤ z.im⁻¹ := one_le_inv₀ hz.1 |>.mpr hz.2
    exact key this hx (by linarith [hz.2])

/-- `|E₂(z)| ≤ 97 (1 + y + 1/y)³`, from the `q`-expansion and `σ₁(n) ≤ n²`. -/
lemma norm_E2_le (z : ℍ) : ‖E2 z‖ ≤ 97 * (1 + z.im + z.im⁻¹) ^ 3 := by
  have hy : 0 < z.im := z.im_pos
  set ε := π * z.im with hε_def
  have hε : 0 < ε := by positivity
  set s := Real.exp (-ε) with hs_def
  have hs0 : 0 ≤ s := (Real.exp_pos _).le
  have hs1 : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set A := 1 + 96 / ε ^ 2 with hA
  have hA1 : 1 ≤ A := by have : 0 ≤ 96 / ε ^ 2 := by positivity
                         linarith
  have hq : ‖cexp (2 * π * I * z)‖ = s ^ 2 := by
    rw [Complex.norm_exp, hs_def, ← Real.exp_nat_mul]
    congr 1
    simp [hε_def]
    ring
  have hterm (m : ℕ) : ‖(if m = 0 then 1 else -24 * σ 1 m : ℂ) • cexp (2 * π * I * z) ^ m‖ ≤
      A * s ^ m := by
    rw [norm_smul, norm_pow, hq, ← pow_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hA1
    rw [if_neg hm.ne']
    set t := ε * m / 2 with ht_def
    have ht0 : 0 ≤ t := by positivity
    have ht : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hsm : s ^ m * Real.exp t ^ 2 = 1 := by
      rw [hs_def, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ht_def]
      rw [show (m : ℝ) * -ε + (2 : ℕ) * (ε * m / 2) = 0 by push_cast; ring, Real.exp_zero]
    have hσ : (σ 1 m : ℝ) ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 m
    have hnorm : ‖(-24 * σ 1 m : ℂ)‖ = 24 * σ 1 m := by
      rw [norm_mul, norm_neg]
      simp
    have hmain : (m : ℝ) ^ 2 * s ^ m * ε ^ 2 ≤ 4 := by
      have h1 : ((m : ℝ) * ε) ^ 2 = 4 * t ^ 2 := by rw [ht_def]; ring
      have h2 : t ^ 2 ≤ Real.exp t ^ 2 := pow_le_pow_left₀ ht0 ht 2
      calc (m : ℝ) ^ 2 * s ^ m * ε ^ 2
        _ = 4 * (t ^ 2 * s ^ m) := by rw [ht_def]; ring
        _ ≤ 4 * (Real.exp t ^ 2 * s ^ m) := by gcongr
        _ = 4 := by rw [mul_comm (Real.exp t ^ 2), hsm, mul_one]
    have hsm' : s ^ (2 * m) = s ^ m * s ^ m := by rw [two_mul, pow_add]
    rw [hnorm, hsm']
    have hsm0 : 0 ≤ s ^ m := pow_nonneg hs0 m
    have h4 : (m : ℝ) ^ 2 * s ^ m ≤ 4 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact hmain
    calc 24 * (σ 1 m : ℝ) * (s ^ m * s ^ m) ≤ 24 * (m : ℝ) ^ 2 * (s ^ m * s ^ m) := by
          gcongr
      _ = 24 * ((m : ℝ) ^ 2 * s ^ m) * s ^ m := by ring
      _ ≤ 24 * (4 / ε ^ 2) * s ^ m := by gcongr
      _ ≤ A * s ^ m := by
          apply mul_le_mul_of_nonneg_right _ hsm0
          rw [hA]; linarith [show 24 * (4 / ε ^ 2) = 96 / ε ^ 2 by ring]
  have hle := (hasSum_qExpansion_E2 z).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one hs0 hs1).mul_left A) hterm
  refine hle.trans ?_
  have hes : s * Real.exp ε = 1 := by rw [hs_def, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
  set u := ε⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr hε
  have hus : 1 ≤ (1 + u) * (1 - s) := by
    have : s * (1 + ε) ≤ 1 := by nlinarith
    have hεu : ε * u = 1 := mul_inv_cancel₀ hε.ne'
    nlinarith
  have huw : u ≤ z.im⁻¹ := by
    rw [hu, hε_def]
    exact inv_anti₀ hy (le_mul_of_one_le_left hy.le (by linarith [Real.one_le_pi_div_two]))
  have hA' : A = 1 + 96 * u ^ 2 := by rw [hA, hu, inv_pow, div_eq_mul_inv]
  have h1s : 0 < 1 - s := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ h1s, hA']
  have hw : 1 + u ≤ 1 + z.im + z.im⁻¹ := by linarith
  have hcube : (1 + u) ^ 3 ≤ (1 + z.im + z.im⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) hw 3
  have : 1 + 96 * u ^ 2 ≤ 97 * (1 + u) ^ 2 := by nlinarith
  calc 1 + 96 * u ^ 2 ≤ 97 * (1 + u) ^ 2 := this
    _ ≤ 97 * (1 + u) ^ 2 * ((1 + u) * (1 - s)) := le_mul_of_one_le_right (by positivity) hus
    _ = 97 * (1 + u) ^ 3 * (1 - s) := by ring
    _ ≤ 97 * (1 + z.im + z.im⁻¹) ^ 3 * (1 - s) := by gcongr

lemma E2_mem_holomorphicSubexpGrowth : E2 ∈ holomorphicSubexpGrowth := by
  refine mem_holomorphicSubexpGrowth_of_bound E2_mdifferentiable 97 3 fun z ↦ (norm_E2_le z).trans ?_
  have := z.im_pos
  gcongr
  linarith [abs_nonneg z.re]

lemma const_mem_holomorphicSubexpGrowth (c : ℂ) : (fun _ ↦ c) ∈ holomorphicSubexpGrowth :=
  mem_holomorphicSubexpGrowth_of_bound mdifferentiable_const ‖c‖ 0 fun _ ↦ by simp

lemma one_mem_holomorphicSubexpGrowth : (fun _ ↦ (1 : ℂ)) ∈ holomorphicSubexpGrowth :=
  const_mem_holomorphicSubexpGrowth 1

/-- For `φ = E₂/12`, `ϑ_φ` is Mathlib's Serre derivative `ϑ_k = D - (k/12) E₂`. -/
theorem serreDerivativeWith_E2_div_twelve (k : ℂ) (f : ℍ → ℂ) :
    Derivative.serreDerivativeWith (fun z ↦ E2 z / 12) k f = Derivative.serreDerivative k f := by
  funext z
  simp only [Derivative.serreDerivativeWith, Derivative.serreDerivative_apply]
  ring

/-- In weight `0`, `ϑ_φ = D` for every `φ`. -/
theorem serreDerivativeWith_weight_zero (φ f : ℍ → ℂ) :
    Derivative.serreDerivativeWith φ 0 f = D f := by
  funext z
  simp only [Derivative.serreDerivativeWith, zero_mul, sub_zero]

/-- `E₂/12` is a Serre function of `SL(2, ℤ)`: `φ(γz) = (cz + d)² φ(z) + c(cz + d)/(2πi)`.
The source's own case `Γ = Γ₁`, `φ = E₂/12` (Zagier, §5.2, pp. 55-56): a closed instance of
`Derivative.IsSerreFunction`, no binders or hypotheses, at the full modular group. -/
theorem isSerreFunction_E2_div_twelve :
    Derivative.IsSerreFunction levelOneSL (fun z ↦ E2 z / 12) := by
  refine ⟨?_, ?_⟩
  · have h : MDiff (fun z ↦ E2 z / 12) := by
      have h := E2_mdifferentiable.const_smul (12⁻¹ : ℂ)
      convert h using 1
      funext z
      simp [div_eq_inv_mul]
    exact ((UpperHalfPlane.mdifferentiable_iff.mp h).analyticOnNhd
      isOpen_upperHalfPlaneSet).meromorphicOn
  · rintro _ ⟨g, rfl⟩ z -
    rw [levelOneSL_smul, levelOneSL_denom, levelOneSL_entry, E2_smul,
      div_eq_mul_inv _ (2 * π * I : ℂ), mul_inv, inv_I]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring

/-- `0` is not a Serre function of `SL(2, ℤ)`: the correction term `c(cz + d)/(2πi)` is there. -/
theorem not_isSerreFunction_zero : ¬ Derivative.IsSerreFunction levelOneSL 0 := by
  intro h
  have h1 := h.smul_eq _ ⟨ModularGroup.S, rfl⟩ UpperHalfPlane.I analyticAt_const
  rw [levelOneSL_denom, levelOneSL_entry, ModularGroup.denom_S] at h1
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp [ModularGroup.S] at h1
  rw [eq_comm, div_eq_zero_iff] at h1
  simp [hπ] at h1

/-- `ω = D φ - φ²` of the constant `φ = 1` is `-1` (it is `Dφ - φ²`, not `φ - φ²`). -/
theorem serreOmega_one :
    Derivative.serreOmega (fun _ ↦ 1) = fun _ ↦ -1 := by
  funext z
  simp [Derivative.serreOmega]

/-- `ω = D φ - φ²` of a constant `φ = c` is `-c²`. -/
theorem serreOmega_const (c : ℂ) :
    Derivative.serreOmega (fun _ ↦ c) = fun _ ↦ -c ^ 2 := by
  funext z
  simp only [Derivative.serreOmega, Derivative.normalizedDerivOfComplex_const, Pi.zero_apply,
    zero_sub]

lemma wirtinger_of_mdiff {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    (fderiv ℝ (f ∘ ofComplex) z 1 - I * fderiv ℝ (f ∘ ofComplex) z I) / 2 =
      deriv (f ∘ ofComplex) z := by
  have h := (UpperHalfPlane.mdifferentiableAt_iff.mp (hf z)).hasDerivAt
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  linear_combination (-(deriv (f ∘ ofComplex) z) / 2) * I_sq

/-- On holomorphic `f`, `∂_k f = ϑ_k f + (k/12) E₂* f` (`E₂* = E₂ - 3/(πy)`). -/
theorem maassShimura_eq_serreDerivative_add {f : ℍ → ℂ} (hf : MDiff f) (k : ℂ) :
    Derivative.maassShimura k f =
      fun z ↦ Derivative.serreDerivative k f z + k / 12 * E2Star z * f z := by
  funext z
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  simp only [Derivative.maassShimura, wirtinger_of_mdiff hf z, Derivative.serreDerivative_apply,
    Derivative.normalizedDerivOfComplex, E2Star]
  field_simp
  ring

lemma fderiv_im_comp (z : ℍ) :
    fderiv ℝ ((fun w : ℍ ↦ (w.im : ℂ)) ∘ ofComplex) z = ofRealCLM.comp imCLM := by
  have h : ((fun w : ℍ ↦ (w.im : ℂ)) ∘ ofComplex) =ᶠ[nhds (z : ℂ)] fun w ↦ (w.im : ℂ) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    rfl
  rw [h.fderiv_eq]
  exact (ofRealCLM.comp imCLM).fderiv

/-- `∂_k` on the non-holomorphic `y = Im z`: `∂_k y = -(1 + k)/(4π)` (Wirtinger `∂y/∂z = -i/2`). -/
theorem maassShimura_im (k : ℂ) :
    Derivative.maassShimura k (fun z ↦ (z.im : ℂ)) = fun _ ↦ -(1 + k) / (4 * π) := by
  funext z
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  simp only [Derivative.maassShimura, fderiv_im_comp]
  simp
  field_simp
  linear_combination 4 * I_sq

/-- `∂² y = ∂_{k+2} ∂_k y = (k + 2)(k + 1)/(16π² y)`: the second step has weight `k + 2`. -/
theorem maassShimuraIter_two_im (k : ℂ) (z : ℍ) :
    Derivative.maassShimuraIter k 2 (fun z ↦ (z.im : ℂ)) z =
      (k + 2) * (1 + k) / (16 * π ^ 2 * z.im) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  simp only [Derivative.maassShimuraIter, maassShimura_im]
  simp [Derivative.maassShimura, Function.comp_def]
  field_simp
  ring

/-- For `ℝ`-linear `L : ℂ → ℂ`, `L c - i L(c i) = c (L 1 - i L i)` (the Wirtinger part of
`L ∘ (c • ·)`). -/
lemma wirtinger_comp_mul (L : ℂ →L[ℝ] ℂ) (c : ℂ) :
    L c - I * L (c * I) = c * (L 1 - I * L I) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, c = a + b * I := ⟨c.re, c.im, (Complex.re_add_im c).symm⟩
  have e2 : (a + b * I : ℂ) * I = a • I + b • (-1 : ℂ) := by
    rw [Complex.real_smul, Complex.real_smul]
    linear_combination (b : ℂ) * I_sq
  have e1 : (a + b * I : ℂ) = a • (1 : ℂ) + b • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one]
  rw [e2, e1, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_neg,
    Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul,
    Complex.real_smul, Complex.real_smul]
  linear_combination ((b : ℂ) * L I) * I_sq

/-- For a real-differentiable (not necessarily holomorphic) `f` with
`f(γz) = (cz + d)^k f(z)` on `Γ`, `∂_k f` satisfies the weight-`(k + 2)` law on `Γ`. -/
theorem maassShimura_mem_weightInvariant {Γ : Subgroup SL(2, ℝ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : ∀ z : ℍ, DifferentiableAt ℝ (f ∘ ofComplex) z) (h : f ∈ weightInvariant Γ k) :
    Derivative.maassShimura k f ∈ weightInvariant Γ (k + 2) := by
  intro γ hγ z
  set g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.toGL γ with hg_def
  have hdet : 0 < g.val.det := by simp [g]
  have hdet1 : (g.val.det : ℂ) = 1 := by simp [g]
  set F : ℂ → ℂ := f ∘ ofComplex with hF_def
  set m : ℂ → ℂ := fun w ↦ ↑(g • ofComplex w) with hm_def
  have hsmul : γ • z = g • z := rfl
  have hmz : m z = ↑(γ • z) := by simp [m, hsmul]
  have hd : denom g z ≠ 0 := denom_ne_zero g z
  have hm : HasDerivAt m (g.val.det / denom g z ^ 2) z := (hasStrictDerivAt_smul hdet z).hasDerivAt
  have hFm : HasFDerivAt F (fderiv ℝ F (m z)) (m z) := by
    rw [hmz]; exact (hf (γ • z)).hasFDerivAt
  have hcomp := hFm.comp (z : ℂ) (hm.hasFDerivAt.restrictScalars ℝ)
  have hev : F ∘ m =ᶠ[𝓝 (z : ℂ)] fun w ↦ denom g w ^ k * F w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply, F, m, ofComplex_apply, ofComplex_apply_of_im_pos hw]
    exact h γ hγ ⟨w, hw⟩
  have hh := hasDerivAt_denom_zpow g k z
  have hprod := (hh.hasFDerivAt.restrictScalars ℝ).mul (hf z).hasFDerivAt
  have heqL := (hcomp.congr_of_eventuallyEq hev.symm).unique hprod
  have key := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1 - I * L I) heqL
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.coe_restrictScalars', smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply] at key
  have hW := wirtinger_comp_mul (fderiv ℝ F (m z)) ((g.val.det : ℂ) / denom g z ^ 2)
  rw [mul_comm _ I] at hW
  rw [one_mul, hW, hdet1] at key
  have hfz : f (γ • z) = denom g z ^ k * f z := h γ hγ z
  have hFz : F z = f z := by simp [F]
  have hw : (starRingEnd ℂ) (z : ℂ) = z - 2 * z.im * I := by
    apply Complex.ext <;> simp
    ring
  have hconj : (starRingEnd ℂ) (denom g z) = denom g z - 2 * (g 1 0 : ℂ) * z.im * I := by
    simp only [denom, map_add, map_mul, Complex.conj_ofReal, hw]
    ring
  have hc : denom g z - 2 * (g 1 0 : ℂ) * z.im * I ≠ 0 := by
    rw [← hconj]
    exact (map_ne_zero _).mpr hd
  have him : (((γ • z).im : ℝ) : ℂ) =
      z.im / (denom g z * (denom g z - 2 * (g 1 0 : ℂ) * z.im * I)) := by
    rw [hsmul, UpperHalfPlane.im_smul_eq_div_normSq]
    have h1 : |(g.det).val| = 1 := by simp [g]
    rw [h1, one_mul, Complex.ofReal_div, ← Complex.mul_conj, hconj]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  unfold Derivative.maassShimura
  rw [← hmz, hfz, him, ← hFz]
  rw [zpow_sub_one₀ hd] at key
  rw [zpow_add₀ hd]
  generalize denom g z ^ k = P at key ⊢
  field_simp at key ⊢
  rw [← hF_def]
  linear_combination (4 * (z.im : ℂ)) * key +
    (4 * (z.im : ℂ) * denom g z * P * F z * k * (g 1 0 : ℂ)) * I_sq

/-- `weightInvariant Γ k` is Mathlib's slash invariance `F ∣[k] γ = F` on `Γ` (through
`SL(2, ℝ) → GL(2, ℝ)`): it is the carrier of `SlashInvariantForm (Γ.map toGL) k`. -/
theorem mem_weightInvariant_iff_slash (Γ : Subgroup SL(2, ℝ)) (k : ℤ) (F : ℍ → ℂ) :
    F ∈ weightInvariant Γ k ↔ ∀ γ ∈ Γ, F ∣[k] (Matrix.SpecialLinearGroup.toGL γ) = F := by
  have key (γ : SL(2, ℝ)) (z : ℍ) : (F ∣[k] (Matrix.SpecialLinearGroup.toGL γ)) z =
      F (γ • z) * denom γ z ^ (-k) := by
    rw [slash_apply]
    simp [UpperHalfPlane.σ]
    left
    rfl
  refine forall₂_congr fun γ _ ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun z ↦ ?_
  have hd : denom γ z ^ k ≠ 0 := zpow_ne_zero k (denom_ne_zero _ z)
  rw [key, zpow_neg, ← div_eq_mul_inv, div_eq_iff hd, mul_comm]

/-- On functions with a real period, uniform growth (`holomorphicModerateGrowth`) is the source's
growth condition. -/
theorem mem_holomorphicModerateGrowth_iff_of_periodic {f : ℍ → ℂ} {w : ℝ} (hw : 0 < w)
    (hper : ∀ z : ℍ, f (w +ᵥ z) = f z) :
    f ∈ holomorphicModerateGrowth ↔ f ∈ holomorphicSubexpGrowth :=
  ⟨fun hf ↦ ⟨hf.1, fun C hC _ ↦
      ⟨(hf.2 C hC).1.mono inf_le_left, (hf.2 C hC).2.mono inf_le_left⟩⟩,
    fun hf ↦ ⟨hf.1, fun C hC ↦
      ⟨isBigO_of_periodic hw hper (φ := fun y ↦ Real.exp (C * y)) (hf.2 C hC w).1,
        isBigO_of_periodic hw hper (φ := fun y ↦ Real.exp (C / y)) (hf.2 C hC w).2⟩⟩⟩

/-- In depth `0` an almost holomorphic modular form is its own constant term. -/
theorem almostHolomorphicModularForms_zero (Γ : Subgroup SL(2, ℝ)) (k : ℤ) :
    almostHolomorphicModularForms Γ k 0 = quasimodularForms Γ k 0 := by
  have h (v : Fin 1 → holomorphicSubexpGrowth) : almostHolomorphicSum 0 v = (v 0 : ℍ → ℂ) :=
    funext (almostHolomorphicSum_zero_apply v)
  ext F
  constructor
  · rintro ⟨⟨v, rfl⟩, hF⟩
    exact ⟨v, hF, (h v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, h v⟩, by simpa [h v] using hv⟩

/-- Quasimodular forms of depth `0` on any `Γ` are modular forms in Mathlib's sense: the growth
condition makes them bounded at every cusp of `Γ`. -/
theorem exists_modularForm_of_mem_quasimodularForms {Γ : Subgroup SL(2, ℝ)} {k : ℤ} {F : ℍ → ℂ}
    (hF : F ∈ quasimodularForms Γ k 0) : ∃ f : ModularForm (Γ.map toGL) k, ⇑f = F := by
  obtain ⟨v, hv, rfl⟩ := hF
  have h : almostHolomorphicSum 0 v = (v 0 : ℍ → ℂ) := funext (almostHolomorphicSum_zero_apply v)
  have hinv := (mem_weightInvariant_iff_slash Γ k _).mp hv
  rw [h] at hinv
  exact ⟨{ toFun := v 0
           slash_action_eq' := by
             rintro _ ⟨γ, hγ, rfl⟩
             exact hinv γ hγ
           holo' := (v 0).2.1
           bdd_at_cusps' := isBoundedAt_of_isBigO (v 0).2.1 hinv (v 0).2.2 }, rfl⟩

/-- Modular forms on a conjugate of an arithmetic group `𝒢`, or on a subgroup `Γ ≤ g⁻¹𝒢g`, are
quasimodular of depth `0`, also where `∞` is not a cusp. -/
theorem slash_mem_quasimodularForms {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] {k : ℤ}
    (f : ModularForm 𝒢 k) (g : SL(2, ℝ)) {Γ : Subgroup SL(2, ℝ)}
    (hΓ : ∀ γ ∈ Γ, toGL (g * γ * g⁻¹) ∈ 𝒢) : ⇑f ∣[k] toGL g ∈ quasimodularForms Γ k 0 := by
  rcases lt_or_ge k 0 with hk | hk
  · simp [ModularForm.isZero_of_neg_weight hk f]
  lift k to ℕ using hk
  obtain ⟨C, hC⟩ := ModularFormClass.exists_bound (Int.natCast_nonneg k) f
  obtain ⟨K, hK⟩ := exists_norm_slash_le (by simpa using hC) g
  have hmem : ⇑f ∣[(k : ℤ)] toGL g ∈ holomorphicSubexpGrowth :=
    mem_holomorphicSubexpGrowth_of_bound ((ModularFormClass.holo f).slash _ _) K _ hK
  refine ⟨fun _ ↦ ⟨_, hmem⟩, ?_, rfl⟩
  have h : almostHolomorphicSum 0 (fun _ ↦ ⟨_, hmem⟩) = ⇑f ∣[(k : ℤ)] toGL g :=
    funext (almostHolomorphicSum_zero_apply _)
  rw [SetLike.mem_coe, Submodule.mem_comap, h, mem_weightInvariant_iff_slash]
  intro γ hγ
  rw [← SlashAction.slash_mul, ← map_mul, ← inv_mul_cancel_right (g * γ) g, map_mul,
    SlashAction.slash_mul, SlashInvariantForm.slash_action_eqn f _ (hΓ γ hγ)]

/-- `M_k^{(≤0)}(g⁻¹Γ₁g)` consists of the `f|_k g`, `f` a modular form of weight `k` on `Γ₁`. -/
theorem mem_quasimodularForms_conj_iff (g : SL(2, ℝ)) (k : ℤ) (F : ℍ → ℂ) :
    F ∈ quasimodularForms (MulAut.conj g⁻¹ • levelOneSL) k 0 ↔
      ∃ f : ModularForm 𝒮ℒ k, ⇑f ∣[k] toGL g = F := by
  constructor
  · intro hF
    obtain ⟨f, rfl⟩ := exists_modularForm_of_mem_quasimodularForms hF
    have hG : ConjAct.toConjAct (toGL g⁻¹)⁻¹ • (MulAut.conj g⁻¹ • levelOneSL).map toGL = 𝒮ℒ := by
      ext x
      rw [Subgroup.mem_smul_pointwise_iff_exists]
      constructor
      · rintro ⟨_, ⟨_, ⟨_, ⟨δ, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨δ, ?_⟩
        simp [ConjAct.smul_def, mul_assoc]
        rfl
      · rintro ⟨δ, rfl⟩
        refine ⟨_, ⟨_, ⟨_, ⟨δ, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        simp [ConjAct.smul_def, mul_assoc]
        rfl
    obtain ⟨f', hf'⟩ : ∃ f' : ModularForm 𝒮ℒ k, ⇑f' = ⇑f ∣[k] toGL g⁻¹ := by
      rw [← hG]
      exact ⟨ModularForm.translate f (toGL g⁻¹), rfl⟩
    refine ⟨f', ?_⟩
    rw [hf', ← SlashAction.slash_mul, ← map_mul, inv_mul_cancel, map_one, SlashAction.slash_one]
  · rintro ⟨f, rfl⟩
    refine slash_mem_quasimodularForms f g ?_
    rintro _ ⟨_, ⟨δ, rfl⟩, rfl⟩
    refine ⟨δ, ?_⟩
    simp [mul_assoc]
    rfl

/-- The growth condition may not be asked uniformly in `x`: for `g = (√2, -1; 1, 0)` the form
`E₄|₄ g` on `g⁻¹Γ₁g` is in `Hol₀(ℍ)`, but unbounded on every horizontal line. -/
theorem slash_not_mem_holomorphicModerateGrowth :
    ⇑E₄ ∣[(4 : ℤ)] toGL (inftyTo √2) ∈ holomorphicSubexpGrowth ∧
      ⇑E₄ ∣[(4 : ℤ)] toGL (inftyTo √2) ∉ holomorphicModerateGrowth := by
  constructor
  · obtain ⟨v, -, hv⟩ := (mem_quasimodularForms_conj_iff (inftyTo √2) 4 _).mpr ⟨E₄, rfl⟩
    exact hv ▸ (v 0).2
  · rintro ⟨-, h⟩
    obtain ⟨c, hc⟩ := (h 1 one_pos).1.bound
    obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hc
    obtain ⟨z, hz, hlt⟩ := exists_lt_norm_slash irrational_sqrt_two
      (zero_lt_one.trans_le (le_max_right A 1)) (c * ‖Real.exp (1 * max A 1)‖)
    exact hlt.not_ge (hz ▸ hA z (hz ▸ le_max_left _ _))

/-- The depth-1 coefficient is multiplied by `(-4πy)⁻¹`. -/
theorem almostHolomorphicSum_single_one :
    almostHolomorphicSum 1 (Pi.single 1 ⟨_, one_mem_holomorphicSubexpGrowth⟩) =
      fun z ↦ -(4 * π * z.im : ℂ)⁻¹ := by
  funext z
  simp [almostHolomorphicSum, Fin.sum_univ_two]

/-- Constants are quasimodular of weight `0`, every depth, on every `Γ`. -/
theorem one_mem_quasimodularForms (Γ : Subgroup SL(2, ℝ)) (p : ℕ) :
    (fun _ ↦ (1 : ℂ)) ∈ quasimodularForms Γ 0 p := by
  refine ⟨Pi.single 0 ⟨_, one_mem_holomorphicSubexpGrowth⟩, ?_, by simp⟩
  intro γ _ z
  simp [almostHolomorphicSum, Fin.sum_univ_succ]

/-- Constants are almost holomorphic modular forms of weight `0` on every `Γ`. -/
theorem one_mem_almostHolomorphicModularForms (Γ : Subgroup SL(2, ℝ)) :
    (fun _ ↦ (1 : ℂ)) ∈ almostHolomorphicModularForms Γ 0 0 := by
  refine ⟨⟨fun _ ↦ ⟨_, one_mem_holomorphicSubexpGrowth⟩, ?_⟩, ?_⟩
  · funext z
    simp [almostHolomorphicSum_zero_apply]
  · intro γ _ z
    simp

/-- The constant `1` is not an almost holomorphic modular form of weight `2` on `SL(2, ℤ)`. -/
theorem one_not_mem_almostHolomorphicModularForms_two :
    (fun _ ↦ (1 : ℂ)) ∉ almostHolomorphicModularForms levelOneSL 2 0 := by
  rintro ⟨-, h⟩
  have h2 := h _ ⟨ModularGroup.S, rfl⟩ UpperHalfPlane.I
  rw [levelOneSL_denom, ModularGroup.denom_S] at h2
  norm_num [zpow_two] at h2

/-- `E₂` is not modular: it is not quasimodular of weight 2 and depth `0` on `SL(2, ℤ)`. -/
theorem E2_not_mem_quasimodularForms_zero : E2 ∉ quasimodularForms levelOneSL 2 0 := by
  rintro ⟨v, hv, hv0⟩
  have hsum (w : ℍ) : almostHolomorphicSum 0 v w = E2 w := by
    rw [almostHolomorphicSum_zero_apply]
    simpa using congr_fun hv0 w
  let z : ℍ := ⟨2 * I, by simp⟩
  have h1 := hv _ ⟨ModularGroup.S, rfl⟩ z
  have hS : ((ModularGroup.S 1 0 : ℤ) : ℂ) = 1 := by simp [ModularGroup.S]
  rw [hsum, hsum, levelOneSL_smul, levelOneSL_denom, E2_smul, ModularGroup.denom_S, hS,
    zpow_two] at h1
  have h3 : (6 * I * (z : ℂ) / π : ℂ) = 0 := by linear_combination -h1
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (z : ℂ) = 2 * I from rfl, show (6 * I * (2 * I) : ℂ) = 12 * (I * I) by ring,
    I_mul_I] at h3
  simp [hπ] at h3

/-- `q⁻¹ = e^{-2πiz}` is not of subexponential growth (`|q⁻¹| = e^{2πy}` is not `O(e^y)`), so not
almost holomorphic even for `Γ = 1`. -/
theorem qInv_not_mem_almostHolomorphicModularForms :
    (fun z : ℍ ↦ cexp (-2 * π * I * z)) ∉ almostHolomorphicModularForms ⊥ 0 0 := by
  rintro ⟨⟨v, hv⟩, -⟩
  have hval (w : ℍ) : (v 0 : ℍ → ℂ) w = cexp (-2 * π * I * w) := by
    rw [← almostHolomorphicSum_zero_apply, hv]
  obtain ⟨c, hc⟩ := ((v 0).2.2 1 one_pos 0).1.bound
  rw [eventually_inf_principal] at hc
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hc
  set t : ℝ := max A 1 + |c| + 1 with ht_def
  have ht0 : 0 < t := by positivity
  let w : ℍ := ⟨(t : ℂ) * I, by simpa using ht0⟩
  have hwim : w.im = t := by simp [w, UpperHalfPlane.im]
  have h : ‖(v 0 : ℍ → ℂ) w‖ ≤ c * ‖Real.exp (1 * w.im)‖ :=
    hA w (by rw [hwim]; linarith [le_max_left A 1, abs_nonneg c])
      (show |((t : ℂ) * I).re| ≤ 0 by simp)
  have he : -2 * π * I * (w : ℂ) = ((2 * π * t : ℝ) : ℂ) := by
    push_cast
    linear_combination (-2 * π * t) * I_sq
  rw [hval, he, Complex.norm_exp_ofReal, hwim, one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le] at h
  have h2 : Real.exp (2 * π * t) = Real.exp ((2 * π - 1) * t) * Real.exp t := by
    rw [← Real.exp_add]
    ring_nf
  have h3 := Real.add_one_le_exp ((2 * π - 1) * t)
  have hπ : 1 ≤ 2 * π - 1 := by linarith [Real.one_le_pi_div_two]
  have h4 : t ≤ (2 * π - 1) * t := le_mul_of_one_le_left ht0.le hπ
  have h5 : c < Real.exp ((2 * π - 1) * t) := by
    linarith [le_abs_self c, le_max_right A 1]
  rw [h2] at h
  nlinarith [Real.exp_pos t]

/-- `E₂* = E₂ + 12 (-4πy)⁻¹`, the sum of the coefficient family `(f₀, f₁) = (E₂, 12)`. -/
lemma almostHolomorphicSum_E2_twelve :
    almostHolomorphicSum 1 ![⟨E2, E2_mem_holomorphicSubexpGrowth⟩,
      ⟨_, const_mem_holomorphicSubexpGrowth 12⟩] = E2Star := by
  funext z
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_pos.ne'
  simp [almostHolomorphicSum, Fin.sum_univ_two, E2Star]
  field_simp
  ring

lemma E2Star_mem_weightInvariant : E2Star ∈ weightInvariant levelOneSL 2 := by
  rintro _ ⟨g, rfl⟩ z
  rw [levelOneSL_smul, levelOneSL_denom, E2Star_smul, zpow_two, sq]

/-- `E₂ ∈ M_2^{(≤1)}(Γ₁)`: `E₂` is the constant term of `E₂* = E₂ + 12 (-4πy)⁻¹ ∈ M#_2^{(≤1)}(Γ₁)`
(`F = E₂*`, `(f₀, f₁) = (E₂, 12)`). -/
theorem E2_mem_quasimodularForms_one : E2 ∈ quasimodularForms levelOneSL 2 1 := by
  refine ⟨![⟨E2, E2_mem_holomorphicSubexpGrowth⟩, ⟨_, const_mem_holomorphicSubexpGrowth 12⟩],
    ?_, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, almostHolomorphicSum_E2_twelve]
  exact E2Star_mem_weightInvariant

/-- The source's example `E₂* ∈ M#_2^{(≤1)}(Γ₁)` (Zagier, §5.3, p. 58): `E₂* = E₂ + 12 (-4πy)⁻¹`
with `E₂, 12 ∈ Hol₀(ℍ)`, of weight `2` on `SL(2, ℤ)`. -/
theorem E2Star_mem_almostHolomorphicModularForms :
    E2Star ∈ almostHolomorphicModularForms levelOneSL 2 1 :=
  ⟨⟨_, almostHolomorphicSum_E2_twelve⟩, E2Star_mem_weightInvariant⟩

/-- `M_k^{(≤p)}(Γ) ⊆ M_k(Γ)`. -/
theorem quasimodularForms_le_ofWeight (Γ : Subgroup SL(2, ℝ)) (k : ℤ) (p : ℕ) :
    quasimodularForms Γ k p ≤ quasimodularFormsOfWeight Γ k :=
  le_iSup (quasimodularForms Γ k ·) p

/-- `M#_k^{(≤p)}(Γ) ⊆ M#_k(Γ)`. -/
theorem almostHolomorphicModularForms_le_ofWeight (Γ : Subgroup SL(2, ℝ)) (k : ℤ) (p : ℕ) :
    almostHolomorphicModularForms Γ k p ≤ almostHolomorphicModularFormsOfWeight Γ k :=
  le_iSup (almostHolomorphicModularForms Γ k ·) p

/-- The coefficient `f₀` of a quasimodular form `f` is `f` itself. -/
theorem quasimodularCoeff_zero {Γ : Subgroup SL(2, ℝ)} {k : ℤ} {p : ℕ} {f : ℍ → ℂ}
    (hf : f ∈ quasimodularForms Γ k p) : quasimodularCoeff Γ k p 0 f = f := by
  obtain ⟨v, hv, rfl⟩ := hf
  have h : ∃ w ∈ (weightInvariant Γ k).comap (almostHolomorphicSum p), (w 0 : ℍ → ℂ) =
      (holomorphicSubexpGrowth.subtype ∘ₗ LinearMap.proj 0) v := ⟨v, hv, rfl⟩
  rw [quasimodularCoeff, dif_pos h, dif_pos (Nat.succ_pos p)]
  simpa [Fin.zero_eta] using h.choose_spec.2

/-- In depth `0` the lowering operator vanishes: `δ f = f₁ = 0`. -/
theorem lowering_depth_zero (Γ : Subgroup SL(2, ℝ)) (k : ℤ) (f : ℍ → ℂ) :
    lowering Γ k 0 f = 0 := by
  unfold lowering quasimodularCoeff
  split_ifs with h hr
  · exact absurd hr (by norm_num)
  all_goals rfl

/-- The choice-independent specification of `δ` in depth `1`: for `f ∈ M_k^{(≤1)}(Γ)`,
`f + δ f · (-4πy)⁻¹ ∈ M#_k^{(≤1)}(Γ)` satisfies the weight-`k` law on `Γ`. -/
theorem add_lowering_mul_mem_weightInvariant {Γ : Subgroup SL(2, ℝ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : f ∈ quasimodularForms Γ k 1) :
    (fun z ↦ f z + lowering Γ k 1 f z * (-4 * π * z.im : ℂ)⁻¹) ∈ weightInvariant Γ k := by
  obtain ⟨v, hv, rfl⟩ := hf
  have h : ∃ w ∈ (weightInvariant Γ k).comap (almostHolomorphicSum 1), (w 0 : ℍ → ℂ) =
      (holomorphicSubexpGrowth.subtype ∘ₗ LinearMap.proj 0) v := ⟨v, hv, rfl⟩
  have heq : (fun z ↦ (holomorphicSubexpGrowth.subtype ∘ₗ LinearMap.proj 0) v z +
      lowering Γ k 1 ((holomorphicSubexpGrowth.subtype ∘ₗ LinearMap.proj 0) v) z *
        (-4 * π * z.im : ℂ)⁻¹) = almostHolomorphicSum 1 h.choose := by
    funext z
    rw [lowering, quasimodularCoeff, dif_pos h, dif_pos (by norm_num)]
    have h0 := h.choose_spec.2
    generalize h.choose = w at h0 ⊢
    rw [← h0]
    simp [almostHolomorphicSum, Fin.sum_univ_two]
    ring
  rw [heq]
  exact h.choose_spec.1

/-- The weight operator multiplies `M_k(Γ)` by `k`. -/
theorem weightOperator_of (Γ : Subgroup SL(2, ℝ)) (k : ℤ) (x : quasimodularFormsOfWeight Γ k) :
    weightOperator Γ (DirectSum.of (fun k ↦ quasimodularFormsOfWeight Γ k) k x) =
      DirectSum.of (fun k ↦ quasimodularFormsOfWeight Γ k) k ((k : ℂ) • x) := by
  simp [weightOperator]

/-- `E₂ ∈ M̃_*(Γ₁)`. -/
theorem E2_mem_levelOneQuasimodularForms : E2 ∈ levelOneQuasimodularForms :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

/-- `E₄ ∈ M̃_*(Γ₁)`. -/
theorem E4_mem_levelOneQuasimodularForms : ⇑E₄ ∈ levelOneQuasimodularForms :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨4, E₄, rfl⟩)

/-- Every element of `M̃_*(Γ₁)` is holomorphic on `ℍ`. -/
theorem mdifferentiable_of_mem_levelOneQuasimodularForms {f : ℍ → ℂ}
    (hf : f ∈ levelOneQuasimodularForms) : MDiff f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨k, F, rfl⟩
    · exact E2_mdifferentiable
    · exact ModularFormClass.holo F
  | algebraMap r => exact mdifferentiable_const
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

/-- `y = Im z` is not holomorphic (`∂y/∂x = 0` but `∂y/∂y = 1`). -/
lemma not_mdifferentiable_im : ¬ MDiff (fun w : ℍ ↦ (w.im : ℂ)) := by
  intro h
  have hd := (UpperHalfPlane.mdifferentiableAt_iff.mp (h UpperHalfPlane.I)).hasDerivAt
  have hL := (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [fderiv_im_comp] at hL
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hL
  have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L I) hL
  simp at h1 h2
  rw [← h1] at h2
  simp at h2

/-- The non-holomorphic `E₂* = E₂ - 3/(πy)` is not in `M̃_*(Γ₁)`: the ring adjoins `E₂`, not
`E₂*`. -/
theorem E2Star_not_mem_levelOneQuasimodularForms : E2Star ∉ levelOneQuasimodularForms := by
  intro h
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : MDiff (fun w : ℍ ↦ 3 / (π * w.im : ℂ)) := by
    have := E2_mdifferentiable.sub (mdifferentiable_of_mem_levelOneQuasimodularForms h)
    convert this using 1
    funext w
    simp [E2Star]
  have hne (w : ℍ) : 3 / (π * w.im : ℂ) ≠ 0 := by
    have hy : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.im_pos.ne'
    simp [hπ, hy]
  refine not_mdifferentiable_im ?_
  have e : (fun w : ℍ ↦ (w.im : ℂ)) = (3 / π : ℂ) • (fun w : ℍ ↦ 3 / (π * w.im : ℂ))⁻¹ := by
    funext w
    simp only [Pi.smul_apply, Pi.inv_apply, smul_eq_mul, inv_div]
    field_simp
  rw [e]
  exact (hs.inv hne).const_smul (3 / π : ℂ)

lemma coeff_one_aux {R : Type*} [CommRing R] (a b : R) :
    PowerSeries.coeff 1 ((1 - PowerSeries.X ^ (2 * 1)) * ((1 - PowerSeries.C a *
      PowerSeries.X ^ 1) * (1 - PowerSeries.C b * PowerSeries.X ^ 1))) = -(a + b) := by
  have hP : (1 - PowerSeries.X ^ (2 * 1)) * ((1 - PowerSeries.C a * PowerSeries.X ^ 1) *
      (1 - PowerSeries.C b * PowerSeries.X ^ 1)) = 1 - PowerSeries.C (a + b) * PowerSeries.X +
        PowerSeries.C (a * b - 1) * PowerSeries.X ^ 2 +
        (PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X) * PowerSeries.X ^ 3 := by
    simp only [map_add, map_mul, map_sub, map_one]
    ring
  rw [hP]
  simp [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]

lemma coeff_two_aux {R : Type*} [CommRing R] (a b : R) :
    PowerSeries.coeff 2 ((1 - PowerSeries.X ^ (2 * 1)) * ((1 - PowerSeries.C a *
      PowerSeries.X ^ 1) * (1 - PowerSeries.C b * PowerSeries.X ^ 1)) *
      ((1 - PowerSeries.X ^ (2 * 2)) * 1)) = a * b - 1 := by
  have hP : (1 - PowerSeries.X ^ (2 * 1)) * ((1 - PowerSeries.C a * PowerSeries.X ^ 1) *
      (1 - PowerSeries.C b * PowerSeries.X ^ 1)) * ((1 - PowerSeries.X ^ (2 * 2)) * 1) =
        1 - PowerSeries.C (a + b) * PowerSeries.X + PowerSeries.C (a * b - 1) * PowerSeries.X ^ 2 +
        ((PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X) -
          (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.C (a + b) * PowerSeries.X +
            PowerSeries.C (a * b) * PowerSeries.X ^ 2) * PowerSeries.X) * PowerSeries.X ^ 3 := by
    simp only [map_add, map_mul, map_sub, map_one]
    ring
  rw [hP]
  simp [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one]

lemma theta_pair (n : ℕ) :
    LaurentPolynomial.C (PowerSeries.rescale ((n : ℚ) ^ 2 / 8) (PowerSeries.exp ℚ)) *
      LaurentPolynomial.T 1 * (LaurentPolynomial.C (PowerSeries.rescale (-(n : ℚ) ^ 2 / 8)
        (PowerSeries.exp ℚ)) * LaurentPolynomial.T (-1)) = 1 := by
  rw [mul_mul_mul_comm, ← map_mul, PowerSeries.exp_mul_exp_eq_exp_add, ← LaurentPolynomial.T_add,
    show (n : ℚ) ^ 2 / 8 + -(n : ℚ) ^ 2 / 8 = 0 by ring, PowerSeries.rescale_zero_apply]
  simp

/-- `Θ = 1 + O(q^{1/2})`. -/
theorem coeff_zero_torusCoveringTheta :
    PowerSeries.coeff 0 torusCoveringTheta = 1 := by
  simp [torusCoveringTheta]

/-- The `q^{1/2}` coefficient of `Θ` is `-(e^{X/8} ζ + e^{-X/8} ζ⁻¹)`. -/
theorem coeff_one_torusCoveringTheta : PowerSeries.coeff 1 torusCoveringTheta =
    -(LaurentPolynomial.C (PowerSeries.rescale (1 / 8 : ℚ) (PowerSeries.exp ℚ)) *
        LaurentPolynomial.T 1 +
      LaurentPolynomial.C (PowerSeries.rescale (-1 / 8 : ℚ) (PowerSeries.exp ℚ)) *
        LaurentPolynomial.T (-1)) := by
  rw [torusCoveringTheta, PowerSeries.coeff_mk, Finset.Icc_self, Finset.prod_singleton,
    if_pos (by decide : 1 % 2 = 1), coeff_one_aux,
    show ((1 : ℕ) : ℚ) ^ 2 / 8 = 1 / 8 by norm_num,
    show -((1 : ℕ) : ℚ) ^ 2 / 8 = -1 / 8 by norm_num]

/-- The `q` coefficient of `Θ` vanishes: only odd `n` carry `ζ^{±1}`, with opposite exponents. -/
theorem coeff_two_torusCoveringTheta : PowerSeries.coeff 2 torusCoveringTheta = 0 := by
  rw [torusCoveringTheta, PowerSeries.coeff_mk, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.prod_pair (by norm_num), if_pos (by decide : 1 % 2 = 1),
    if_neg (by decide : ¬ 2 % 2 = 1), coeff_two_aux, theta_pair, sub_self]

/-- `A₀ = 1 + O(q^{1/2})`: the `ζ⁰`, `X⁰` part of `Θ` starts with `1`. -/
theorem coeff_zero_torusCoveringA_zero : PowerSeries.coeff 0 (torusCoveringA 0) = 1 := by
  rw [torusCoveringA, torusCoveringThetaZero, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    coeff_zero_torusCoveringTheta, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, PowerSeries.coeff_one, if_pos rfl]

/-- `F₀ = 0`: `log Θ₀` has no `X⁰` term. -/
theorem torusCoveringF_zero :
    torusCoveringF 0 = 0 := by
  simp [torusCoveringF]

section TorusCoefficients

open PowerSeries

lemma coeff_mul_one_sub_X_pow' {R : Type*} [CommRing R] (f : PowerSeries R) (n m : ℕ) :
    coeff n (f * (1 - X ^ m)) = coeff n f - if m ≤ n then coeff (n - m) f else 0 := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']

lemma coeff_mul_one_sub_C_mul_X_pow' {R : Type*} [CommRing R] (f : PowerSeries R) (c : R)
    (n m : ℕ) : coeff n (f * (1 - C c * X ^ m)) =
      coeff n f - if m ≤ n then c * coeff (n - m) f else 0 := by
  rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm f (C c), mul_assoc, coeff_C_mul,
    coeff_mul_X_pow']
  split_ifs <;> simp

lemma coeff_mul_one_sub_C_mul_X' {R : Type*} [CommRing R] (f : PowerSeries R) (c : R) (n : ℕ) :
    coeff n (f * (1 - C c * X)) = coeff n f - if 1 ≤ n then c * coeff (n - 1) f else 0 := by
  simpa using coeff_mul_one_sub_C_mul_X_pow' f c n 1

/-- The `t³` coefficient of the first three factors of `Θ`, over any commutative ring. -/
lemma coeff_three_aux {R : Type*} [CommRing R] (a b c d : R) :
    coeff 3 ((1 - X ^ (2 * 1)) * ((1 - C a * X ^ 1) * (1 - C b * X ^ 1)) *
      (((1 - X ^ (2 * 2)) * 1) * ((1 - X ^ (2 * 3)) *
        ((1 - C c * X ^ 3) * (1 - C d * X ^ 3))))) = a + b - (c + d) := by
  have e : (1 - X ^ (2 * 1)) * ((1 - C a * X ^ 1) * (1 - C b * X ^ 1)) *
      (((1 - X ^ (2 * 2)) * 1) * ((1 - X ^ (2 * 3)) *
        ((1 - C c * X ^ 3) * (1 - C d * X ^ 3)))) =
      1 * (1 - X ^ 2) * (1 - C a * X) * (1 - C b * X) * (1 - X ^ 4) * (1 - X ^ 6) *
        (1 - C c * X ^ 3) * (1 - C d * X ^ 3) := by ring
  rw [e]
  simp only [coeff_mul_one_sub_X_pow', coeff_mul_one_sub_C_mul_X_pow',
    coeff_mul_one_sub_C_mul_X']
  simp [coeff_one]
  ring

/-- The `t⁴` coefficient of the first four factors of `Θ`, over any commutative ring. -/
lemma coeff_four_aux {R : Type*} [CommRing R] (a b c d : R) :
    coeff 4 ((1 - X ^ (2 * 1)) * ((1 - C a * X ^ 1) * (1 - C b * X ^ 1)) *
      (((1 - X ^ (2 * 2)) * 1) * (((1 - X ^ (2 * 3)) *
        ((1 - C c * X ^ 3) * (1 - C d * X ^ 3))) * ((1 - X ^ (2 * 4)) * 1)))) =
      (a + b) * (c + d) - a * b - 1 := by
  have e : (1 - X ^ (2 * 1)) * ((1 - C a * X ^ 1) * (1 - C b * X ^ 1)) *
      (((1 - X ^ (2 * 2)) * 1) * (((1 - X ^ (2 * 3)) *
        ((1 - C c * X ^ 3) * (1 - C d * X ^ 3))) * ((1 - X ^ (2 * 4)) * 1))) =
      1 * (1 - X ^ 2) * (1 - C a * X) * (1 - C b * X) * (1 - X ^ 4) * (1 - X ^ 6) *
        (1 - C c * X ^ 3) * (1 - C d * X ^ 3) * (1 - X ^ 8) := by ring
  rw [e]
  simp only [coeff_mul_one_sub_X_pow', coeff_mul_one_sub_C_mul_X_pow',
    coeff_mul_one_sub_C_mul_X']
  simp [coeff_one]
  ring

/-- The `q^{3/2}` coefficient of `Θ`: `e^{X/8} ζ + e^{-X/8} ζ⁻¹ - e^{9X/8} ζ - e^{-9X/8} ζ⁻¹`. -/
theorem coeff_three_torusCoveringTheta : coeff 3 torusCoveringTheta =
    LaurentPolynomial.C (rescale ((1 : ℕ) ^ 2 / 8 : ℚ) (exp ℚ)) * LaurentPolynomial.T 1 +
      LaurentPolynomial.C (rescale (-((1 : ℕ) : ℚ) ^ 2 / 8) (exp ℚ)) * LaurentPolynomial.T (-1) -
    (LaurentPolynomial.C (rescale ((3 : ℕ) ^ 2 / 8 : ℚ) (exp ℚ)) * LaurentPolynomial.T 1 +
      LaurentPolynomial.C (rescale (-((3 : ℕ) : ℚ) ^ 2 / 8) (exp ℚ)) *
        LaurentPolynomial.T (-1)) := by
  rw [torusCoveringTheta, coeff_mk, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.prod_insert (by decide), Finset.prod_pair (by norm_num),
    if_pos (by decide : 1 % 2 = 1), if_neg (by decide : ¬ 2 % 2 = 1),
    if_pos (by decide : 3 % 2 = 1), coeff_three_aux]

lemma coeff_zero_C_mul_T (x : PowerSeries ℚ) (n : ℤ) :
    (LaurentPolynomial.C x * LaurentPolynomial.T n).coeff 0 = if n = 0 then x else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma C_mul_T_mul_C_mul_T (x y : PowerSeries ℚ) (m n : ℤ) :
    LaurentPolynomial.C x * LaurentPolynomial.T m *
      (LaurentPolynomial.C y * LaurentPolynomial.T n) =
      LaurentPolynomial.C (x * y) * LaurentPolynomial.T (m + n) := by
  rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add]

lemma coeff_torusCoveringThetaZero (m j : ℕ) :
    coeff m (coeff j torusCoveringThetaZero) = coeff j ((coeff m torusCoveringTheta).coeff 0) := by
  rw [torusCoveringThetaZero, coeff_mk, coeff_mk]

lemma coeff_rescale_exp (c : ℚ) (j : ℕ) : coeff j (rescale c (exp ℚ)) = c ^ j / j.factorial := by
  rw [coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

/-- The `ζ⁰` part of the `q²` coefficient of `Θ` is `e^{-X} + e^{X} - 2`. -/
lemma coeff_four_torusCoveringTheta_coeff_zero :
    (coeff 4 torusCoveringTheta).coeff 0 = rescale (-1) (exp ℚ) + rescale 1 (exp ℚ) - 1 - 1 := by
  rw [torusCoveringTheta, coeff_mk, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by norm_num),
    if_pos (by decide : 1 % 2 = 1), if_neg (by decide : ¬ 2 % 2 = 1),
    if_pos (by decide : 3 % 2 = 1), if_neg (by decide : ¬ 4 % 2 = 1), coeff_four_aux,
    theta_pair, add_mul, mul_add, mul_add, C_mul_T_mul_C_mul_T, C_mul_T_mul_C_mul_T,
    C_mul_T_mul_C_mul_T, C_mul_T_mul_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
    Finsupp.sub_apply, coeff_zero_C_mul_T, exp_mul_exp_eq_exp_add]
  norm_num

/-- `A₁ = q² + O(q^{5/2})`: the `t⁴` coefficient of `A₁` is `1`. -/
theorem coeff_four_torusCoveringA_one : coeff 4 (torusCoveringA 1) = 1 := by
  rw [torusCoveringA, coeff_torusCoveringThetaZero, coeff_four_torusCoveringTheta_coeff_zero]
  simp [coeff_one]
  norm_num

lemma coeff_zero_coeff_torusCoveringTheta (m : ℕ) (hm : m ≤ 4) :
    (coeff m torusCoveringTheta).coeff 0 = if m = 0 then 1 else if m = 4 then
      rescale (-1) (exp ℚ) + rescale 1 (exp ℚ) - 1 - 1 else 0 := by
  interval_cases m
  · rw [coeff_zero_torusCoveringTheta, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, if_pos rfl]
  · rw [coeff_one_torusCoveringTheta]
    simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg, coeff_zero_C_mul_T]
  · rw [coeff_two_torusCoveringTheta]
    simp
  · rw [coeff_three_torusCoveringTheta]
    simp [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, coeff_zero_C_mul_T]
  · rw [coeff_four_torusCoveringTheta_coeff_zero]
    simp

/-- `F₁ = q² + O(q^{5/2})` (`F₁ = A₁` to this order, `log Θ₀ = A₁ X² + ⋯`). -/
theorem coeff_four_torusCoveringF_one : coeff 4 (torusCoveringF 1) = 1 := by
  have hc1 (i : ℕ) (hi : i ≤ 4) : coeff i (coeff 1 torusCoveringThetaZero) = 0 := by
    rw [coeff_torusCoveringThetaZero, coeff_zero_coeff_torusCoveringTheta i hi]
    interval_cases i <;> simp [coeff_one]
  have hA1 (i : ℕ) (hi : i < 4) : coeff i (coeff 2 torusCoveringThetaZero) = 0 := by
    rw [coeff_torusCoveringThetaZero, coeff_zero_coeff_torusCoveringTheta i hi.le]
    interval_cases i <;> simp [coeff_one]
  have hA14 : coeff 4 (coeff 2 torusCoveringThetaZero) = 1 := coeff_four_torusCoveringA_one
  have hA0 : coeff 0 (coeff 0 torusCoveringThetaZero) = 1 := coeff_zero_torusCoveringA_zero
  have hunit : IsUnit torusCoveringThetaZero := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, hA0]
    exact isUnit_one
  have hU : torusCoveringThetaZero * Ring.inverse torusCoveringThetaZero = 1 :=
    Ring.mul_inverse_cancel _ hunit
  have hU0 : coeff 0 (coeff 0 (Ring.inverse torusCoveringThetaZero)) = 1 := by
    have h := congrArg (fun f ↦ constantCoeff (constantCoeff f)) hU
    simp only [map_mul, map_one, ← coeff_zero_eq_constantCoeff_apply, hA0, one_mul] at h
    exact h
  rw [torusCoveringF, coeff_smul, show 2 * 1 - 1 = 1 from rfl, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_derivative,
    Nat.sub_self, Nat.sub_zero]
  have e : ∀ a b c d : PowerSeries ℚ, a * ((0 : ℕ) + 1 : PowerSeries ℚ) * b +
      c * ((1 : ℕ) + 1 : PowerSeries ℚ) * d = a * b + C (2 : ℚ) * (c * d) := by
    intro a b c d
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, mul_one, map_ofNat]
    ring
  rw [e, map_add, coeff_C_mul, coeff_mul, coeff_mul]
  rw [Finset.sum_eq_zero fun p hp ↦ by
    rw [hc1 p.1 (by have := Finset.mem_antidiagonal.mp hp; omega), zero_mul]]
  simp only [Nat.reduceAdd]
  rw [Finset.sum_eq_single_of_mem (4, 0) (by simp : ((4, 0) : ℕ × ℕ) ∈ Finset.antidiagonal 4)
    (fun p hp hne ↦ by
      have h := Finset.mem_antidiagonal.mp hp
      rw [hA1 p.1 (by
        rcases p with ⟨i, j⟩
        simp only [ne_eq, Prod.mk.injEq] at hne h ⊢
        omega), zero_mul]), hA14, hU0]
  norm_num

end TorusCoefficients

/-- The `q^{1/2}`-expansion `t` evaluates to `e^{πiz}`. -/
theorem halfQExpansionEval_X (z : ℍ) : halfQExpansionEval PowerSeries.X z = cexp (π * I * z) := by
  rw [halfQExpansionEval, tsum_eq_single 1]
  · simp
  · intro m hm
    simp [PowerSeries.coeff_X, hm]

end ModularForm

end
