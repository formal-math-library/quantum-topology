/-
The Euler-Lagrange equation of the perturbed energy at a limit with two derivatives.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.CriticalCoefficients
import Canon.Lemmas.Riemannian.Surgery.Width.JetGrowth
import Canon.Lemmas.Riemannian.Surgery.Width.StressIdentity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The Euler-Lagrange equation at a limit with two derivatives

For a smooth map the variation of the perturbed energy along a test map is, up to a divergence,
the pairing of the test map with `-W (τ + 2 ε / (1 + 2 e) Σ (∂ₐ e) uₐ)`, `W` the weight and `τ` the
tension.  So where a limit with two derivatives has no first variation this vector vanishes
almost everywhere, and the tension is small against the defects.

## Main definitions

* `Riemannian.Width.eulerTension`.

## Main results

* `Riemannian.Width.integral_variation_add_eulerTension`: the identity for smooth maps.
* `Riemannian.Width.IsJetLimit.ae_tensionSq_le`: the inequality at a critical limit.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ} {ε r : ℝ}

/-- The tension plus the term of the weight: at a critical map it vanishes. -/
def eulerTension (G : E → E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) (z : ℂ) (x : E) (P : ℂ →L[ℝ] E)
    (H : ℂ →L[ℝ] ℂ →L[ℝ] E) : E :=
  jetTension G x P H + (2 * ε / (1 + 2 * jetEnergy G z x P)) •
    (jetEnergyDeriv G z x P H 1 • P 1 + jetEnergyDeriv G z x P H I • P I)

omit [FiniteDimensional ℝ E] in
/-- The weight is a power of the energy density. -/
theorem weight_eq_jetEnergy (z : ℂ) (x : E) (P : ℂ →L[ℝ] E) :
    weight (roundDensity z) ε (pairForm (G x) (derivPair P) (derivPair P)) =
      (1 + 2 * jetEnergy G z x P) ^ ε := by
  simp only [weight, pairForm, derivPair, jetEnergy]
  ring_nf

omit [FiniteDimensional ℝ E] in
/-- A smooth metric of the space is smooth. -/
theorem IsMetricOn.contDiff (hG : IsMetricOn G univ) : ContDiff ℝ ∞ G :=
  contDiff_iff_contDiffAt.2 fun x => hG.contDiffAt (mem_univ x)

/-- **The identity for smooth maps.** -/
theorem integral_variation_add_eulerTension (hG : IsMetricOn G univ) {u ξ : ℂ → E}
    (hu : ContDiff ℝ ∞ u) (hξ : ContDiff ℝ ∞ ξ) (hc : HasCompactSupport ξ) :
    ∫ z, (variation G (fderiv ℝ G) (roundDensity z) ε (u z) (derivPair (fderiv ℝ u z)) (ξ z)
        (derivPair (fderiv ℝ ξ z)) +
      weight (roundDensity z) ε
          (pairForm (G (u z)) (derivPair (fderiv ℝ u z)) (derivPair (fderiv ℝ u z))) *
        G (u z) (eulerTension G ε z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) (ξ z)) = 0 := by
  have hG1 : ContDiff ℝ 1 G := (IsMetricOn.contDiff hG).of_le (WithTop.coe_le_coe.2 le_top)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.2 le_top)
  have he0 : ∀ z, 0 < 1 + 2 * roundEnergyDensity G u z := fun z => by
    have h : 0 ≤ jetEnergy G z (u z) (fderiv ℝ u z) := jetEnergy_nonneg fun w => by
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · exact (hG.pos _ (mem_univ (u z)) w hw).le
    rw [jetEnergy_eq] at h
    linarith
  set J : ℂ → ℂ → ℝ := fun a z =>
    (1 + 2 * roundEnergyDensity G u z) ^ ε * G (u z) (fderiv ℝ u z a) (ξ z)
  have hJ : ∀ a, ContDiff ℝ 1 (J a) := fun a =>
    ((contDiff_const.add (contDiff_const.mul (contDiff_roundEnergyDensity hG1 hu2))).rpow_const_of_ne
        fun z => (he0 z).ne').mul
      (((hG1.comp (hu2.of_le one_le_two)).clm_apply
        ((hu2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)).clm_apply
          (hξ.of_le (WithTop.coe_le_coe.2 le_top)))
  have hJc : ∀ a, HasCompactSupport (J a) := fun a => hc.mono fun z hz h => hz (by simp [J, h])
  have hint : ∀ a, Integrable fun z => fderiv ℝ (J a) z a := fun a =>
    (((hJ a).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hJc a).fderiv_apply ℝ a)
  have h0 : ∀ a, ∫ z, fderiv ℝ (J a) z a = 0 := fun a => by
    simpa using integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
      (f := fun _ : ℂ => (1 : ℝ)) (g := J a) (v := a) (by simp) (by simpa using hint a)
      (by simpa using (hJ a).continuous.integrable_of_hasCompactSupport (hJc a))
      (fun _ _ => differentiableAt_const _) fun x _ => (hJ a).differentiable one_ne_zero x
  suffices h : ∀ z, variation G (fderiv ℝ G) (roundDensity z) ε (u z) (derivPair (fderiv ℝ u z))
        (ξ z) (derivPair (fderiv ℝ ξ z)) +
      weight (roundDensity z) ε
          (pairForm (G (u z)) (derivPair (fderiv ℝ u z)) (derivPair (fderiv ℝ u z))) *
        G (u z) (eulerTension G ε z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) (ξ z) =
      fderiv ℝ (J 1) z 1 + fderiv ℝ (J I) z I by
    rw [integral_congr_ae (Eventually.of_forall h), integral_add (hint 1) (hint I), h0, h0, add_zero]
  intro z
  obtain ⟨hud, hAd, -⟩ := hasFDerivAt_jet (hu.contDiffAt (x := z))
  obtain ⟨L, hL, hLr⟩ := hasFDerivAt_roundEnergyDensity hG (mem_univ (u z)) hu.contDiffAt
  have hξd : HasFDerivAt ξ (fderiv ℝ ξ z) z := (hξ.differentiable (by simp) z).hasFDerivAt
  have hW := ((hL.const_mul 2).const_add 1).rpow_const (p := ε) (Or.inl (he0 z).ne')
  obtain ⟨M₁, h₁, hM₁⟩ := exists_hasFDerivAt_pairing hG (mem_univ (u z)) hud.differentiableAt
    (hAd.clm_apply (hasFDerivAt_const (1 : ℂ) z)) hξd
  obtain ⟨M₂, h₂, hM₂⟩ := exists_hasFDerivAt_pairing hG (mem_univ (u z)) hud.differentiableAt
    (hAd.clm_apply (hasFDerivAt_const I z)) hξd
  have hd := fun a b : ℂ => fderiv_eq_christoffel hG.symm (hG.isInvertible (mem_univ (u z))) (ξ z)
    (fderiv ℝ u z a) (fderiv ℝ u z b)
  rw [show fderiv ℝ (J 1) z = _ from (hW.mul h₁).fderiv,
    show fderiv ℝ (J I) z = _ from (hW.mul h₂).fderiv]
  have hne : 1 + 2 * jetEnergy G z (u z) (fderiv ℝ u z) ≠ 0 := by
    rw [jetEnergy_eq]
    exact (he0 z).ne'
  simp only [variation, weight_eq_jetEnergy, smul_apply, add_apply, hLr, ← jetEnergy_eq,
    Real.rpow_sub_one hne]
  simp only [eulerTension, jetTension, jetHessian, pairForm, derivPair, smul_eq_mul, hM₁, hM₂, hd,
    map_add, map_smul, add_apply, smul_apply, christoffelCLM_apply,
    christoffel_comm hG.symm (u z) (ξ z)]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, hG.symm (u z) (fderiv ℝ u z 1),
    hG.symm (u z) (fderiv ℝ u z I)]
  ring

/-- Growth of the two parts of the identity. -/
theorem exists_euler_bound (hG : IsMetricOn G univ) {K : Set E} (hK : IsCompact K) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ ball (0 : ℂ) r, ∀ x ∈ K, ∀ (P R : ℂ →L[ℝ] E) (H : ℂ →L[ℝ] ℂ →L[ℝ] E)
      (ξ : E), |variation G (fderiv ℝ G) (roundDensity z) ε x (derivPair P) ξ (derivPair R)| ≤
          C * (1 + ‖P‖ ^ 4 + ‖H‖ ^ 2) * (‖ξ‖ + ‖R‖) ∧
        |weight (roundDensity z) ε (pairForm (G x) (derivPair P) (derivPair P)) *
          G x (eulerTension G ε z x P H) ξ| ≤ C * (1 + ‖P‖ ^ 4 + ‖H‖ ^ 2) * ‖ξ‖ := by
  have hGs := IsMetricOn.contDiff hG
  have hpos : ∀ x v, v ≠ 0 → 0 < G x v v := fun x v hv => hG.pos x (mem_univ x) v hv
  obtain ⟨c, hc, B, hB1, hb⟩ := exists_field_bounds hGs hK hpos
  obtain ⟨C₀, hC₀, hC⟩ := exists_connection_bound hG hK
  obtain ⟨s, hs0, _, _, hr⟩ := exists_roundDensity_bounds r
  have hB : 0 ≤ B := by linarith
  obtain ⟨κ, -, A, hA, hwt⟩ := exists_weight_bounds (ε := ε) hc hB (fun x hx => (hb x hx).1)
    (fun x hx => (hb x hx).2.1) (fun x hx y hy => ((hb x hx).2.2.2 y hy).1) hε (by linarith) r
  set C₁ : ℝ := 2 * C₀ + 4 + 2 * ε * (4 * B / s * (1 + C₀) * (8 / c) + 2)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨2 * A * B * 12 * (1 + C₁), by positivity, fun z hz x hx P R H ξ => ?_⟩
  obtain ⟨hlow, hGx, hDx, -⟩ := hb x hx
  set p := ‖P‖
  set h := ‖H‖
  have hp : 0 ≤ p := norm_nonneg P
  have hh : 0 ≤ h := norm_nonneg H
  set W := weight (roundDensity z) ε (pairForm (G x) (derivPair P) (derivPair P))
  have hρ := roundDensity_pos z
  set S := pairForm (G x) (derivPair P) (derivPair P)
  have hSc := le_pairForm_derivPair hc.le hlow P
  have hS0 : 0 ≤ S := le_trans (by positivity) hSc
  have hW0 : 0 ≤ W := Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg hS0 hρ.le)) _
  have hW : W ≤ A * (1 + 2 * p) := by
    refine (hwt z hz z hz x hx x hx P P).2.1.trans (mul_le_mul_of_nonneg_left ?_ hA)
    refine (Real.rpow_le_self_of_one_le (by linarith) (by linarith)).trans_eq ?_
    ring
  have hpoly : (1 + 2 * p) * (h + p ^ 2 + p + 1) ≤ 12 * (1 + p ^ 4 + h ^ 2) := by
    nlinarith [sq_nonneg (h - (1 + 2 * p)), sq_nonneg (p ^ 2 - 1), sq_nonneg (p - 1),
      sq_nonneg (p ^ 2 - p), mul_nonneg hp (sq_nonneg (p - 1))]
  have hvec : 0 ≤ ‖ξ‖ ∧ 0 ≤ ‖R‖ := ⟨norm_nonneg ξ, norm_nonneg R⟩
  constructor
  · have h1 := abs_pairForm_derivPair_le hGx P R
    have h2 := abs_pairForm_derivPair_le ((ContinuousLinearMap.le_opNorm _ ξ).trans
      (mul_le_mul_of_nonneg_right hDx (norm_nonneg ξ))) P P
    have h3 : |pairForm (G x) (derivPair P) (derivPair R) +
        pairForm (fderiv ℝ G x ξ) (derivPair P) (derivPair P) / 2| ≤
          2 * B * (h + p ^ 2 + p + 1) * (‖ξ‖ + ‖R‖) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two]
      have e1 : 2 * B * (p * ‖R‖) ≤ 2 * B * (h + p ^ 2 + p + 1) * ‖R‖ := by
        rw [← mul_assoc]; gcongr; nlinarith
      have e2 : 2 * (B * ‖ξ‖) * (p * p) / 2 ≤ 2 * B * (h + p ^ 2 + p + 1) * ‖ξ‖ := by
        have : 0 ≤ B * ‖ξ‖ * (2 * h + p ^ 2 + 2 * p + 2) := by positivity
        linarith
      linarith
    rw [variation, abs_mul, abs_of_nonneg hW0]
    calc W * _ ≤ A * (1 + 2 * p) * (2 * B * (h + p ^ 2 + p + 1) * (‖ξ‖ + ‖R‖)) :=
          mul_le_mul hW h3 (abs_nonneg _) (by positivity)
      _ = 2 * A * B * ((1 + 2 * p) * (h + p ^ 2 + p + 1)) * (‖ξ‖ + ‖R‖) := by ring
      _ ≤ 2 * A * B * (12 * (1 + p ^ 4 + h ^ 2)) * (‖ξ‖ + ‖R‖) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ 2 * A * B * 12 * C₁ * (1 + p ^ 4 + h ^ 2) * (‖ξ‖ + ‖R‖) := by positivity
          linarith
  · have hhess : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖jetHessian G x P H a b‖ ≤ h + C₀ * p ^ 2 := by
      intro a b ha hb'
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa [ha, hb'] using H.le_opNorm₂ a b
      · refine ((christoffelCLM G x).le_opNorm₂ (P a) (P b)).trans ?_
        calc ‖christoffelCLM G x‖ * ‖P a‖ * ‖P b‖ ≤ C₀ * p * p := by
              gcongr
              · exact (hC x hx).2.1
              · simpa [ha] using P.le_opNorm a
              · simpa [hb'] using P.le_opNorm b
          _ = _ := by ring
    set e := jetEnergy G z x P
    have he : 0 ≤ e := div_nonneg (div_nonneg hS0 two_pos.le) hρ.le
    have he1 : 0 < 1 + 2 * e := by linarith
    have heP : c / 8 * p ^ 2 ≤ 1 + 2 * e := by
      have h4 : roundDensity z ≤ 4 :=
        div_le_self (by norm_num) (one_le_pow₀ (le_add_of_nonneg_right (normSq_nonneg z)))
      have : c / 2 * p ^ 2 / 4 ≤ S / roundDensity z := div_le_div₀ hS0 hSc hρ h4
      have e2 : 2 * e = S / roundDensity z := by
        simp only [e, jetEnergy, S, pairForm, derivPair]; ring
      linarith
    have hde : ∀ a : ℂ, ‖a‖ = 1 → |jetEnergyDeriv G z x P H a| * p / (1 + 2 * e) ≤
        2 * B / s * (h + C₀ * p ^ 2) * (8 / c) + p := by
      intro a ha
      have hG' : ∀ b : ℂ, ‖b‖ = 1 →
          |G x (jetHessian G x P H a b) (P b)| ≤ B * ((h + C₀ * p ^ 2) * p) := fun b hb' =>
        (abs_apply_le_norm_mul _ hGx _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul
          (hhess a b ha hb') (by simpa [hb'] using P.le_opNorm b) (norm_nonneg _) (by positivity)) hB)
      have h1 : |jetEnergyDeriv G z x P H a| ≤
          2 * B * ((h + C₀ * p ^ 2) * p) / s + 2 * e := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_of_pos hρ]
          refine div_le_div₀ (by positivity) ((abs_add_le _ _).trans ?_) hs0 (hr z hz).1
          linarith [hG' 1 norm_one, hG' I Complex.norm_I]
        · rw [abs_mul, abs_of_nonneg he]
          refine mul_le_mul_of_nonneg_right ((abs_roundLogDeriv_le z a).trans_eq ?_) he
          rw [ha, mul_one]
      rw [div_le_iff₀ he1]
      calc |jetEnergyDeriv G z x P H a| * p
          ≤ (2 * B * ((h + C₀ * p ^ 2) * p) / s + 2 * e) * p :=
            mul_le_mul_of_nonneg_right h1 hp
        _ = 2 * B / s * (h + C₀ * p ^ 2) * (8 / c) * (c / 8 * p ^ 2) + p * (2 * e) := by
            field_simp
        _ ≤ 2 * B / s * (h + C₀ * p ^ 2) * (8 / c) * (1 + 2 * e) + p * (1 + 2 * e) := by
            gcongr
            linarith
        _ = _ := by ring
    have hT : ‖eulerTension G ε z x P H‖ ≤ C₁ * (h + p ^ 2 + p + 1) := by
      have h1 : ‖jetTension G x P H‖ ≤ 2 * (h + C₀ * p ^ 2) + 4 * p :=
        ((norm_defects_le (by linarith) (hC x hx).2.1 z P H).1)
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add h1 (d := 2 * ε * (2 * (2 * B / s * (h + C₀ * p ^ 2) * (8 / c) + p)))
        ?_).trans ?_
      · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (by linarith : 0 ≤ 2 * ε),
          abs_of_pos he1, div_mul_eq_mul_div, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add
          (b := |jetEnergyDeriv G z x P H 1| * p) (d := |jetEnergyDeriv G z x P H I| * p) ?_ ?_))
            he1.le).trans ?_
        · rw [norm_smul, Real.norm_eq_abs]; gcongr; simpa using P.le_opNorm 1
        · rw [norm_smul, Real.norm_eq_abs]; gcongr; simpa using P.le_opNorm I
        · rw [add_div]; linarith [hde 1 norm_one, hde I Complex.norm_I]
      · have e1 : h + C₀ * p ^ 2 ≤ (1 + C₀) * (h + p ^ 2 + p + 1) := by
          have : 0 ≤ C₀ * (h + p + 1) + (p ^ 2 + p + 1) := by positivity
          linarith
        have e2 : p ≤ h + p ^ 2 + p + 1 := by nlinarith
        have e3 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 2 * ε * (4 * B / s * (8 / c)) by positivity)
        have e4 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 2 * ε * 2 by positivity)
        have e6 : 2 * (h + C₀ * p ^ 2) + 4 * p ≤ (2 * C₀ + 4) * (h + p ^ 2 + p + 1) := by
          nlinarith
        simp only [C₁]
        linear_combination e6 + e3 + e4
    rw [abs_mul, abs_of_nonneg hW0]
    calc W * _ ≤ A * (1 + 2 * p) * (B * (C₁ * (h + p ^ 2 + p + 1) * ‖ξ‖)) :=
          mul_le_mul hW ((abs_apply_le_norm_mul _ hGx _ _).trans (by gcongr)) (abs_nonneg _)
            (by positivity)
      _ = A * B * C₁ * ((1 + 2 * p) * (h + p ^ 2 + p + 1)) * ‖ξ‖ := by ring
      _ ≤ A * B * C₁ * (12 * (1 + p ^ 4 + h ^ 2)) * ‖ξ‖ := by gcongr
      _ ≤ _ := by
          have : 0 ≤ A * B * 12 * (2 + C₁) * (1 + p ^ 4 + h ^ 2) * ‖ξ‖ := by positivity
          linarith

/-- The two parts of the identity are continuous. -/
theorem continuous_euler_terms (hG : IsMetricOn G univ) (hε : 0 ≤ ε) {ξ : ℂ → E}
    (hξ : ContDiff ℝ ∞ ξ) :
    (Continuous fun q : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      variation G (fderiv ℝ G) (roundDensity q.1) ε q.2.1 (derivPair q.2.2.1) (ξ q.1)
        (derivPair (fderiv ℝ ξ q.1))) ∧
    (Continuous fun q : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      weight (roundDensity q.1) ε (pairForm (G q.2.1) (derivPair q.2.2.1) (derivPair q.2.2.1)) *
        G q.2.1 (eulerTension G ε q.1 q.2.1 q.2.2.1 q.2.2.2) (ξ q.1)) := by
  have hGs := IsMetricOn.contDiff hG
  have hGc := hGs.continuous
  have hDc := hGs.continuous_fderiv (by simp)
  have hΓ : Continuous (christoffelCLM G) :=
    continuousOn_univ.1 hG.contDiffOn_christoffelCLM.continuousOn
  have hξc := hξ.continuous
  have hξd := hξ.continuous_fderiv (by simp)
  have hn : Continuous fun z : ℂ => 1 + normSq z := continuous_const.add continuous_normSq
  have hρ := continuous_roundDensity
  have he : Continuous fun q : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      jetEnergy G q.1 q.2.1 q.2.2.1 := by
    simp only [jetEnergy]
    exact Continuous.div₀ (by fun_prop) (by fun_prop) fun q => (roundDensity_pos _).ne'
  have he0 : ∀ q : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E),
      1 + 2 * jetEnergy G q.1 q.2.1 q.2.2.1 ≠ 0 := fun q => by
    have : 0 ≤ jetEnergy G q.1 q.2.1 q.2.2.1 := jetEnergy_nonneg fun w => by
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · exact (hG.pos _ (mem_univ q.2.1) w hw).le
    positivity
  have hw : Continuous fun q : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      weight (roundDensity q.1) ε (pairForm (G q.2.1) (derivPair q.2.2.1) (derivPair q.2.2.1)) := by
    simp only [weight_eq_jetEnergy]
    exact (continuous_const.add (continuous_const.mul he)).rpow_const fun q => Or.inr hε
  have hl : ∀ v, Continuous fun q : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      jetEnergyDeriv G q.1 q.2.1 q.2.2.1 q.2.2.2 v := fun v => by
    simp only [jetEnergyDeriv, jetHessian, roundLogDeriv]
    refine (Continuous.div₀ (by fun_prop) (by fun_prop) fun q => (roundDensity_pos _).ne').sub
      ((Continuous.div₀ (by fun_prop) (by fun_prop) fun q => ?_).mul he)
    linarith [normSq_nonneg q.1]
  refine ⟨?_, hw.mul ?_⟩
  · simp only [variation]
    refine hw.mul ?_
    simp only [pairForm, derivPair]
    fun_prop
  · have := hl 1
    have := hl I
    have hT : Continuous fun q : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
        eulerTension G ε q.1 q.2.1 q.2.2.1 q.2.2.2 := by
      simp only [eulerTension, jetTension, jetHessian]
      exact (by fun_prop : Continuous fun q : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
          q.2.2.2 1 1 + christoffelCLM G q.2.1 (q.2.2.1 1) (q.2.2.1 1) +
            (q.2.2.2 I I + christoffelCLM G q.2.1 (q.2.2.1 I) (q.2.2.1 I))).add
        ((continuous_const.div₀ (continuous_const.add (continuous_const.mul he)) he0).smul
          (by fun_prop))
    fun_prop

variable {v : ℕ → ℂ → E} {f : ℂ → E} {P : ℂ → ℂ →L[ℝ] E} {H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E}

/-- The second derivative of the limit is symmetric almost everywhere. -/
theorem IsJetLimit.ae_symm (h : IsJetLimit r v f P H) :
    ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r), ∀ a b, H z a b = H z b a := by
  have hm : ∀ n, AEStronglyMeasurable (fderiv ℝ (fderiv ℝ (v n)))
      (volume.restrict (ball (0 : ℂ) r)) := fun n =>
    (((h.contDiff n).fderiv_right (m := ∞) (by simp)).continuous_fderiv
      (by simp)).aestronglyMeasurable
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hm
    h.memLp_snd.aestronglyMeasurable h.tendsto_snd).exists_seq_tendsto_ae
  filter_upwards [hns] with z hz a b
  refine tendsto_nhds_unique (((continuous_eval_const b).comp (continuous_eval_const a)).tendsto _
    |>.comp hz) ((((continuous_eval_const a).comp (continuous_eval_const b)).tendsto _ |>.comp
      hz).congr fun n => ?_)
  exact (((h.contDiff (ns n)).of_le (WithTop.coe_le_coe.2 le_top) :
    ContDiff ℝ 2 (v (ns n))).contDiffAt.isSymmSndFDerivAt (by simp)).eq b a

/-- **The equation at the limit**: without first variation on the disc, the vector of the identity
vanishes almost everywhere. -/
theorem IsJetLimit.ae_eulerTension_eq_zero (h : IsJetLimit r v f P H) (hG : IsMetricOn G univ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hcrit : ∀ ξ : ℂ → E, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ ball 0 r →
      ∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (f z) (derivPair (P z)) (ξ z)
        (derivPair (fderiv ℝ ξ z)) = 0) :
    ∀ᵐ z, z ∈ ball (0 : ℂ) r → eulerTension G ε z (f z) (P z) (H z) = 0 := by
  set Φ : E → ℂ → ℝ := fun w z =>
    weight (roundDensity z) ε (pairForm (G (f z)) (derivPair (P z)) (derivPair (P z))) *
      G (f z) (eulerTension G ε z (f z) (P z) (H z)) w
  have hgrow : ∀ ξ : ℂ → E, ∀ N : ℝ, (∀ z, ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ N) →
      (∀ K : Set E, IsCompact K → ∃ C, ∀ z ∈ ball (0 : ℂ) r, ∀ x ∈ K, ∀ (p : ℂ →L[ℝ] E) (q : ℂ →L[ℝ] ℂ →L[ℝ] E),
        |variation G (fderiv ℝ G) (roundDensity z) ε x (derivPair p) (ξ z)
          (derivPair (fderiv ℝ ξ z))| ≤ C * (1 + ‖p‖ ^ 4 + ‖q‖ ^ 2)) ∧
      (∀ K : Set E, IsCompact K → ∃ C, ∀ z ∈ ball (0 : ℂ) r, ∀ x ∈ K, ∀ (p : ℂ →L[ℝ] E) (q : ℂ →L[ℝ] ℂ →L[ℝ] E),
        |weight (roundDensity z) ε (pairForm (G x) (derivPair p) (derivPair p)) *
          G x (eulerTension G ε z x p q) (ξ z)| ≤ C * (1 + ‖p‖ ^ 4 + ‖q‖ ^ 2)) := by
    intro ξ N hN
    constructor <;> intro K hK <;> obtain ⟨C, hC0, hC⟩ := exists_euler_bound hG hK hε hε1 r <;>
      refine ⟨C * N, fun z hz x hx p q => ?_⟩ <;> rw [mul_right_comm]
    · exact ((hC z hz x hx p _ q _).1).trans (mul_le_mul_of_nonneg_left (hN z) (by positivity))
    · exact ((hC z hz x hx p 0 q _).2).trans (mul_le_mul_of_nonneg_left
        (le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hN z)) (by positivity))
  have hint : ∀ w, IntegrableOn (Φ w) (ball 0 r) := fun w =>
    (h.tendsto_integral (continuous_euler_terms (ξ := fun _ => w) hG hε contDiff_const).2
      (hgrow (fun _ => w) ‖w‖ fun z => by simp).2).1
  have hzero : ∀ w, ∀ g : ℂ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ ball 0 r →
      ∫ z, g z • Φ w z = 0 := by
    intro w g hg hgc hgs
    set ξ : ℂ → E := fun z => g z • w
    have hξ : ContDiff ℝ ∞ ξ := hg.smul contDiff_const
    have hξc : HasCompactSupport ξ := hgc.smul_right
    have hξs : tsupport ξ ⊆ ball 0 r := (tsupport_smul_subset_left g fun _ => w).trans hgs
    obtain ⟨N₁, hN₁⟩ := hξc.exists_bound_of_continuous hξ.continuous
    obtain ⟨N₂, hN₂⟩ := (hξc.fderiv ℝ).exists_bound_of_continuous (hξ.continuous_fderiv (by simp))
    have hgr := hgrow ξ (N₁ + N₂) fun z => add_le_add (hN₁ z) (hN₂ z)
    obtain ⟨hc1, hc2⟩ := continuous_euler_terms (ε := ε) hG hε hξ
    have hsum := h.tendsto_integral (hc1.add hc2) fun K hK => by
      obtain ⟨C₁, hC₁⟩ := hgr.1 K hK
      obtain ⟨C₂, hC₂⟩ := hgr.2 K hK
      exact ⟨C₁ + C₂, fun z hz x hx p q => (abs_add_le _ _).trans
        ((add_le_add (hC₁ z hz x hx p q) (hC₂ z hz x hx p q)).trans_eq (by ring))⟩
    have hoff : ∀ z ∉ ball (0 : ℂ) r, ξ z = 0 ∧ fderiv ℝ ξ z = 0 := fun z hz =>
      ⟨image_eq_zero_of_notMem_tsupport fun h => hz (hξs h),
        fderiv_of_notMem_tsupport ℝ fun h => hz (hξs h)⟩
    have hvn : ∀ n, ∫ z in ball (0 : ℂ) r, (variation G (fderiv ℝ G) (roundDensity z) ε (v n z)
        (derivPair (fderiv ℝ (v n) z)) (ξ z) (derivPair (fderiv ℝ ξ z)) +
        weight (roundDensity z) ε (pairForm (G (v n z)) (derivPair (fderiv ℝ (v n) z))
          (derivPair (fderiv ℝ (v n) z))) * G (v n z) (eulerTension G ε z (v n z)
            (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z)) (ξ z)) = 0 := fun n => by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        simp [hoff z hz, variation, pairForm, derivPair]]
      exact integral_variation_add_eulerTension hG (h.contDiff n) hξ hξc
    have hsum0 : ∫ z in ball (0 : ℂ) r, (variation G (fderiv ℝ G) (roundDensity z) ε (f z)
        (derivPair (P z)) (ξ z) (derivPair (fderiv ℝ ξ z)) +
        weight (roundDensity z) ε (pairForm (G (f z)) (derivPair (P z)) (derivPair (P z))) *
          G (f z) (eulerTension G ε z (f z) (P z) (H z)) (ξ z)) = 0 :=
      tendsto_nhds_unique hsum.2 (tendsto_const_nhds.congr fun n => (hvn n).symm)
    rw [integral_add (h.tendsto_integral hc1 hgr.1).1 (h.tendsto_integral hc2 hgr.2).1,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        simp [hoff z hz, variation, pairForm, derivPair]), hcrit ξ hξ hξc hξs, zero_add,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [hoff z hz])] at hsum0
    rw [← hsum0]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp [ξ, Φ]; ring)
  set b := Module.finBasis ℝ E
  have hall : ∀ᵐ z, ∀ i, z ∈ ball (0 : ℂ) r → Φ (b i) z = 0 := ae_all_iff.2 fun i =>
    isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hint (b i)).locallyIntegrableOn
      (hzero (b i))
  filter_upwards [hall] with z hz hzr
  set T := eulerTension G ε z (f z) (P z) (H z)
  by_contra hT
  have hWpos : 0 < weight (roundDensity z) ε
      (pairForm (G (f z)) (derivPair (P z)) (derivPair (P z))) := by
    have hp : ∀ w, 0 ≤ G (f z) w w := fun w => by
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · exact (hG.pos _ (mem_univ (f z)) w hw).le
    exact Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (add_nonneg (hp _) (hp _)) (roundDensity_pos z).le)) _
  have hzero' : (G (f z) T : E →ₗ[ℝ] ℝ) = 0 := b.ext fun i =>
    (mul_eq_zero.1 (hz i hzr)).resolve_left hWpos.ne'
  exact (hG.pos _ (mem_univ (f z)) T hT).ne' (LinearMap.congr_fun hzero' T)

/-- **The tension of a critical limit is small against its defects.** -/
theorem IsJetLimit.ae_tensionSq_le (h : IsJetLimit r v f P H) (hG : IsMetricOn G univ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hcrit : ∀ ξ : ℂ → E, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ ball 0 r →
      ∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (f z) (derivPair (P z)) (ξ z)
        (derivPair (fderiv ℝ ξ z)) = 0) :
    ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r), (∀ a b, H z a b = H z b a) ∧
      tensionSq G (f z) (P z) (H z) ≤ 4 * ε ^ 2 * defectSq G z (f z) (P z) (H z) := by
  filter_upwards [h.ae_symm, ae_restrict_of_ae (h.ae_eulerTension_eq_zero hG hε hε1 hcrit),
    ae_restrict_mem measurableSet_ball] with z hs hT hz
  refine ⟨hs, tensionSq_le_of_eq hG.symm (fun w => ?_) hs (by nlinarith)
    (eq_neg_of_add_eq_zero_left (hT hz))⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · exact (hG.pos _ (mem_univ (f z)) w hw).le

end Riemannian.Width
