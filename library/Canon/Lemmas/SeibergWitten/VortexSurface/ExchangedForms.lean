/-
The form of the terms which an exchange adds to the linearised equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangeRest
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTransition

/-!
# The form of an exchange

Over one of two exchanged copies of a three-manifold, the terms of the linearised equations that
are not complex linear are small as a form far from the curve. Here we take them at the pair of this
copy and compare with the pairs between both copies. Where both copies are mixed, the exchange adds
further terms, and variations are small there far from the curve.

## Main results

* `SeibergWitten.VortexSurface.norm_antilinearTerm_sub_le`: the terms that are not complex linear
  depend on the spinor alone.
* `SeibergWitten.VortexSurface.CurveCopy.IsExchangeable.eventually_abs_integral_antilinearTerm_le`:
  the form of these terms is small.
* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.eventually_abs_integral_rest_le`: **the form
  of all terms of an exchange is small.**
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- The constants. -/
private theorem mul_le_of_le_div {K D S x y ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (hS : 0 ≤ S)
    (hx : x ≤ ε / (4 * (K + 1) * (|D| + 1)) * y) (hy : y ≤ D * S) : K * x ≤ ε / 4 * S := by
  have h1 : y ≤ (|D| + 1) * S := hy.trans (by nlinarith [le_abs_self D])
  have h2 : x ≤ ε / (4 * (K + 1)) * S := by
    refine (hx.trans (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq ?_
    field_simp
  refine (mul_le_mul_of_nonneg_left h2 hK).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hS
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The sum of both forms. -/
private theorem abs_le_of_eq_add {a b c ε v w v' w' x y n : ℝ} (h : a = b + c)
    (hb : |b| ≤ ε * (v + w) * (x + y)) (hc : |c| ≤ n * x) (hn : n ≤ ε / 2 * (v' + w'))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v') (hw : 0 ≤ w') (hε : 0 < ε) :
    |a| ≤ ε * (v + w + v' + w') * (x + y) := by
  have h1 : |c| ≤ ε * (v' + w') * (x + y) :=
    hc.trans (mul_le_mul (hn.trans (by nlinarith)) (by linarith) hx (by positivity))
  rw [h]
  linarith [abs_add_le b c]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The terms that are not complex linear depend on the spinor alone. -/
theorem norm_antilinearTerm_sub_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {v : ℝ → Y → Fin 3 → ℝ}
    {t : ℝ} {y : Y} (hv : v t y ⬝ᵥ v t y = 1) (s : ℝ) (A φ A' φ' : ℝ → Y → ℍ[ℝ])
    (V : ℝ → Y → SpinorPair) :
    ‖antilinearTerm he u v s A φ V t y - antilinearTerm he u v s A' φ' V t y‖ ≤
      ‖φ t y - φ' t y‖ * ‖V t y‖ := by
  have h1 : antilinearTerm he u v s A φ V t y - antilinearTerm he u v s A' φ' V t y =
      antilinearTerm he u (fun _ _ => v t y) s A φ (fun _ _ => V t y) t y -
        antilinearTerm he u (fun _ _ => v t y) s A' φ' (fun _ _ => V t y) t y := by
    have h1 (V W : SpinorPair) : turnPair (v t y) (direction he u y) (V + W) =
        turnPair (v t y) (direction he u y) V + turnPair (v t y) (direction he u y) W :=
      WithLp.ofLp_injective 2 (Prod.ext (add_mul _ _ _) (add_mul _ _ _))
    simp only [antilinearTerm, pathHessian_eq_add A' φ' A φ, h1]
    module
  rw [h1, antilinearTerm_eq contMDiff_const (fun _ _ => hv) hu hu0 s A φ mdifferentiableAt_const,
    antilinearTerm_eq contMDiff_const (fun _ _ => hv) hu hu0 s A' φ' mdifferentiableAt_const,
    add_sub_add_left_eq_sub, ← sub_apply, ← map_sub, ← sub_mul, norm_massTerm, norm_mul,
    norm_imQ (dotProduct_direction_self he u (hu0 y)), mul_one]
  have h3 : betaPart (v t y) (direction he u y) (φ t y) - betaPart (v t y) (direction he u y)
      (φ' t y) = betaPart (v t y) (direction he u y) (φ t y - φ' t y) := by
    simp only [betaPart, mul_sub, sub_mul]
    module
  rw [h3]
  exact mul_le_mul_of_nonneg_right (norm_betaPart_le hv (dotProduct_direction_self he u (hu0 y)) _)
    (norm_nonneg _)

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {g m : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {P : CurveCopy Y g}

/-- **The terms that are not complex linear are small as a form**, where the fields are turned, also
in the norms of the pairs between both copies. -/
theorem CurveCopy.IsExchangeable.eventually_abs_integral_antilinearTerm_le
    (hP : P.IsExchangeable Z f G)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, P.field x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, P.field x ≠ 0)
    (hθ : HasBoundedDerivs P.frame P.weight) (hθ1 : ∀ t y, P.weight t y ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ρ in atTop, ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ V X : ℝ → Y → SpinorPair,
      IsTestField univ V → IsTestField univ X →
        |∫ p : ℝ × Y, (1 - P.weight p.1 p.2) * (2 * P.sine p.2 ^ 2) *
            ⟪antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ) (P.spinor ρ) V p.1 p.2,
              X p.1 p.2⟫ ∂(volume.prod (frameVolume P.frame))| ≤
          ε * (pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V)) *
            (pathMean P.frame X + pathMean P.frame (P.hessian 1 r ρ X)) := by
  obtain ⟨Z₀, b, Start, C, h1, -, -, h2, h3⟩ := hP.exists_start
  obtain ⟨δ, ρ₀, hδ, h4⟩ := h2.exists_abs_integral_le (χ := fun y => 2 * P.sine y ^ 2)
    (contMDiff_const.mul (hP.contMDiff_sine.pow 2)) (fun y hy => by simp [hy]) (half_pos hε)
  filter_upwards [h3, hP.eventually_norm_sub_le (ε := ε / 2) (by positivity),
    eventually_ge_atTop ρ₀, eventually_ge_atTop (C / δ), eventually_gt_atTop 0]
    with ρ h5 h6 h7 h8 h9 r hr V X hV hX'
  have h10 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) :
      Start δ ρ (P.mixedForm r ρ) (P.mixedSpinor r ρ) :=
    h1.mono (h5 r hr) ((div_le_comm₀ h9 hδ).2 h8)
  have h11 := h4 ρ _ _ V X h7 (h10 hr) hV hX'
  have h12 := h1.isNear (h10 hr)
  have h13 : P.mixedForm 0 ρ = P.form ρ ∧ P.mixedSpinor 0 ρ = P.spinor ρ := by
    constructor <;> ext t y : 2 <;> simp [CurveCopy.mixedForm, CurveCopy.mixedSpinor]
  have h14 := h1.isNear (h10 (r := 0) (by norm_num))
  rw [h13.1, h13.2] at h14
  set E := antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ) (P.spinor ρ) V
  set E' := antilinearTerm P.isFrame P.field P.turn (-1) (P.mixedForm r ρ) (P.mixedSpinor r ρ) V
  have hE : IsCompactPath E := isCompactPath_antilinearTerm hu hu0 hP.isSteady_turn.contMDiff
    h14.contMDiff_form h14.contMDiff_spinor hV (-1)
  have hE' : IsCompactPath E' := isCompactPath_antilinearTerm hu hu0 hP.isSteady_turn.contMDiff
    h12.contMDiff_form h12.contMDiff_spinor hV (-1)
  let c (t : ℝ) (y : Y) : ℝ := (1 - P.weight t y) * (2 * P.sine y ^ 2)
  have hc : Continuous fun p : ℝ × Y => c p.1 p.2 :=
    (continuous_const.sub hθ.contMDiff.continuous).mul (continuous_const.mul
      ((hP.contMDiff_sine.continuous.comp continuous_snd).pow 2))
  have hcE {E : ℝ → Y → SpinorPair} (hE : IsCompactPath E) :
      IsCompactPath fun t y => c t y • E t y :=
    hE.of_eq_zero (hc.smul hE.1) fun t y h => by rw [h, smul_zero]
  have h15 : pathMean P.frame (fun t y => c t y • (E t y - E' t y)) ≤
      ε / 2 * pathMean P.frame V := by
    refine hV.isCompactPath.pathMean_le_mul P.isFrame (by positivity) fun t y => ?_
    by_cases h0 : P.sine y = 0
    · simp only [c, h0, zero_pow two_ne_zero, mul_zero, zero_smul, norm_zero]
      positivity
    have k1 := norm_antilinearTerm_sub_le (he := P.isFrame) hu hu0 (hP.dotProduct_self h0 t).2 (-1)
      (P.form ρ) (P.spinor ρ) (P.mixedForm r ρ) (P.mixedSpinor r ρ) V
    have k2 := hP.sq_add_sq y
    have k3 := hθ1 t y
    have k4 : |c t y| * ‖P.spinor ρ t y - P.mixedSpinor r ρ t y‖ ≤ ε / 2 := by
      have k5 : |c t y| * ‖P.spinor ρ t y - P.mixedSpinor r ρ t y‖ =
          (1 - P.weight t y) * (2 * r) * (P.sine y * P.cosine y) ^ 2 *
            ‖P.spinor' ρ t y - P.spinor ρ t y‖ := by
        rw [CurveCopy.mixedSpinor, sub_add_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hr.1 (sq_nonneg _)),
          abs_of_nonneg (mul_nonneg (sub_nonneg.2 k3.2) (by positivity))]
        ring
      rw [k5]
      by_cases h1 : P.cosine y = 0
      · rw [h1, mul_zero, zero_pow two_ne_zero, mul_zero, zero_mul]
        positivity
      · refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (mul_le_one₀ (by linarith [k3.1])
          (by linarith [hr.1]) (by linarith [hr.2])) (sq_nonneg _) ?_)).trans (h6 t y h1 h0).2
        nlinarith [sq_nonneg (P.sine y ^ 2 - P.cosine y ^ 2), sq_nonneg (P.sine y * P.cosine y)]
    rw [norm_smul, Real.norm_eq_abs]
    calc |c t y| * ‖E t y - E' t y‖ ≤
        |c t y| * (‖P.spinor ρ t y - P.mixedSpinor r ρ t y‖ * ‖V t y‖) :=
          mul_le_mul_of_nonneg_left k1 (abs_nonneg _)
      _ ≤ ε / 2 * ‖V t y‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right k4 (norm_nonneg _)
  have h16 := (hcE (hE.sub hE')).abs_integral_inner_le P.isFrame hX'.isCompactPath
  have h17 : ∫ p : ℝ × Y, c p.1 p.2 * ⟪E p.1 p.2, X p.1 p.2⟫ ∂(volume.prod (frameVolume P.frame)) =
      (∫ p : ℝ × Y, c p.1 p.2 * ⟪E' p.1 p.2, X p.1 p.2⟫ ∂(volume.prod (frameVolume P.frame))) +
        ∫ p : ℝ × Y, ⟪c p.1 p.2 • (E p.1 p.2 - E' p.1 p.2), X p.1 p.2⟫
          ∂(volume.prod (frameVolume P.frame)) := by
    have h18 := (hcE hE').integrable_inner P.isFrame hX'.isCompactPath
    simp only [real_inner_smul_left] at h18
    rw [← integral_add h18 ((hcE (hE.sub hE')).integrable_inner P.isFrame hX'.isCompactPath)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [real_inner_smul_left, inner_sub_left]
    ring
  have h18 := mul_le_mul_of_nonneg_right h15 (pathMean_nonneg (e := P.frame) (f := X))
  have h19 := pathMean_nonneg (e := P.frame) (f := V)
  have h20 := pathMean_nonneg (e := P.frame) (f := X)
  have h21 := pathMean_nonneg (e := P.frame) (f := P.hessian (-1) r ρ V)
  have h22 := pathMean_nonneg (e := P.frame) (f := P.hessian 1 r ρ X)
  refine (congrArg abs h17).trans_le <| (abs_add_le _ _).trans <|
    (add_le_add h11 (h16.trans h18)).trans ?_
  change ε / 2 * (pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V)) *
    (pathMean P.frame X + pathMean P.frame (P.hessian 1 r ρ X)) + _ ≤ _
  have h23 : pathMean P.frame V * pathMean P.frame X ≤
    (pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V)) *
      (pathMean P.frame X + pathMean P.frame (P.hessian 1 r ρ X)) := by gcongr <;> linarith
  nlinarith

namespace CurveCopy

/-- A cut-off function for the places where both copies are mixed. -/
private theorem IsExchangeable.exists_cutoff (hP : P.IsExchangeable Z f G) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K, 0 ≤ K ∧ ∀ ε > 0, ∃ χ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧
      (∀ y, P.cosine y * P.sine y = 0 → χ y = 0) ∧
      ∀ y, C * (P.cosine y * P.sine y) + ‖P.angleGradient y‖ ≤ K * χ y ^ 2 + ε := by
  obtain ⟨K, hK⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn
    hP.contMDiff_angleGradient.continuous.continuousOn
  refine ⟨C + |K|, by positivity, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h1⟩ := hP.exists_norm_angleGradient_le (ε := ε / (C + 1)) (by positivity)
  refine ⟨fun y => Real.smoothTransition (2 * (P.cosine y * P.sine y) / δ - 1),
    ?_, fun y hy => ?_, fun y => ?_⟩
  · exact Real.smoothTransition.contDiff.contMDiff.comp (((contMDiff_const.mul
      (hP.contMDiff_cosine.mul hP.contMDiff_sine)).div_const δ).sub contMDiff_const)
  · exact Real.smoothTransition.zero_of_nonpos (by rw [hy]; norm_num)
  · have h2 := hP.cosine_mul_sine_nonneg y
    have h3 := hP.sq_add_sq y
    by_cases h4 : P.cosine y * P.sine y < δ
    · obtain ⟨h5, h6⟩ := h1 y h4
      have h7 : C * (P.cosine y * P.sine y) + ‖P.angleGradient y‖ ≤ ε := by
        refine (add_le_add (mul_le_mul_of_nonneg_left h5 hC) h6).trans_eq ?_
        field_simp
      exact h7.trans (le_add_of_nonneg_left (by positivity))
    · beta_reduce
      rw [Real.smoothTransition.one_of_one_le]
      · have h5 : P.cosine y * P.sine y ≤ 1 := by nlinarith [sq_nonneg (P.cosine y - P.sine y)]
        have h6 := (hK y (mem_univ _)).trans (le_abs_self K)
        nlinarith [mul_le_mul_of_nonneg_left h5 hC]
      · rw [le_sub_iff_add_le, le_div_iff₀ hδ]
        linarith

variable [T2Space Y] {m' : ℕ} {G' : Fin m' → ℝ → ℝ → Y → SpinorPair} {P' : CurveCopy Y g}

/-- **What an exchange adds to the linearised equations is small as a form**, off the curve. -/
theorem AreExchanged.eventually_abs_integral_rest_le (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {K : ℝ} {E : Fin g → Set ℂ} (hθ : P.curve.IsInner P.isFrame P.field K E P.weight)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ρ in atTop, ∀ B, P.Mixes B →
      ∀ V V' U U' F : ℝ → Y → SpinorPair, IsTestField univ V → IsTestField univ V' →
      (∀ t, P.Turns P' B t (V t) (V' t) (U t)) →
      (∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t)) →
      (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) →
      ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ X, IsTestField univ X →
        |∫ p : ℝ × Y, (1 - P.weight p.1 p.2) * ⟪P.rest ρ V F p.1 p.2, X p.1 p.2⟫
            ∂(volume.prod (frameVolume P.frame))| ≤
          ε * (pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) +
            pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r ρ V')) *
              (pathMean P.frame X + pathMean P.frame (P.hessian 1 r ρ X)) := by
  have hS := hX.isCurveSetting
  obtain ⟨C, hC, h1⟩ := h.exists_norm_rest_sub_le hP hP' hX hX'
  obtain ⟨K₁, hK₁, h2⟩ := hP.exists_cutoff hC
  obtain ⟨χ, hχ, hχ0, h3⟩ := h2 (ε / 4) (by positivity)
  obtain ⟨D, h4⟩ := h.exists_pathMean_smul_le hP hP' hX hX' hχ hχ0
  filter_upwards [h1, h4, hP.eventually_pathMean_le hχ hχ0
      (ε := ε / (4 * (K₁ + 1) * (|D| + 1))) (by positivity),
    hP.eventually_abs_integral_antilinearTerm_le hS.contMDiff_field hS.field_ne_zero
      hθ.hasBoundedDerivs hθ.mem_Icc hε, h.eventually_isTestField_rest hP hP' hX hX',
    hP.eventually_isCompactPath_antilinearTerm hX]
    with ρ h1 h4 h5 h6 h7 h8 B hB V V' U U' F hV hV' hU hU' hF r hr X hX''
  have k1 := h1 B hB V V' U U' F hV hV' hU hU' hF
  obtain ⟨k2, k3⟩ := h4 B hB V' hV'
  have k4 := h5 r hr _ k2
  have k5 := k3 r hr r hr
  have k6 := h6 r hr V X hV hX''
  have k7 := h7 B hB V V' U U' F hV hV' hU hU' hF
  have k8 := h8 0 (by norm_num) V hV
  simp only [mixedForm_zero, mixedSpinor_zero] at k8
  set L := antilinearTerm P.isFrame P.field P.turn (-1) (P.form ρ) (P.spinor ρ) V
  set W := P.exchangedField P' B V'
  set T := P.rest ρ V F
  let c (t : ℝ) (y : Y) : ℝ := 1 - P.weight t y
  have hc : Continuous fun p : ℝ × Y => c p.1 p.2 :=
    continuous_const.sub hθ.hasBoundedDerivs.contMDiff.continuous
  have hc1 (t : ℝ) (y : Y) : |c t y| ≤ 1 := by
    have := hθ.mem_Icc t y
    exact abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩
  have hmul (b : ℝ → Y → ℝ) (hb : Continuous fun p : ℝ × Y => b p.1 p.2) {F : ℝ → Y → SpinorPair}
      (hF : IsCompactPath F) : IsCompactPath fun t y => b t y • F t y :=
    hF.of_eq_zero (hb.smul hF.1) fun t y h => by rw [h, smul_zero]
  have hs : Continuous fun p : ℝ × Y => 2 * P.sine p.2 ^ 2 :=
    continuous_const.mul ((hP.contMDiff_sine.continuous.comp continuous_snd).pow 2)
  -- the terms of the other copy
  obtain ⟨R, hR⟩ : ∃ R : ℝ → Y → SpinorPair, R = fun t y => T t y - (2 * P.sine y ^ 2) • L t y :=
    ⟨_, rfl⟩
  have hRc : IsCompactPath R := hR ▸ k7.isCompactPath.sub (hmul (fun _ y => 2 * P.sine y ^ 2) hs k8)
  have hRW (t : ℝ) (y : Y) : ‖R t y‖ ≤ (K₁ * χ y ^ 2 + ε / 4) * ‖W t y‖ :=
    hR ▸ (k1 t y).trans (mul_le_mul_of_nonneg_right (h3 y) (norm_nonneg _))
  have hχ' := hχ.continuous.comp (continuous_snd (X := ℝ) (Y := Y))
  have n0 (y : Y) : 0 < K₁ * χ y ^ 2 + ε / 4 := by positivity
  have hdiv {b : Y → ℝ} (hb : Continuous b) : Continuous fun p : ℝ × Y =>
      c p.1 p.2 * (b p.2 / (K₁ * χ p.2 ^ 2 + ε / 4)) :=
    hc.mul ((hb.comp continuous_snd).div₀ ((continuous_const.mul (hχ'.pow 2)).add continuous_const)
      fun p => (n0 p.2).ne')
  have hRd {b : ℝ} (hb : 0 ≤ b) (t : ℝ) (y : Y) :
      ‖(c t y * (b / (K₁ * χ y ^ 2 + ε / 4))) • R t y‖ ≤ |c t y| * b * ‖W t y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hb (n0 y).le), mul_assoc,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ (n0 y), mul_assoc, mul_comm ‖W t y‖]
    exact mul_le_mul_of_nonneg_left (hRW t y) hb
  have n1 : pathMean P.frame
      (fun t y => (c t y * (K₁ * χ y ^ 2 / (K₁ * χ y ^ 2 + ε / 4))) • R t y) ≤
        K₁ * pathMean P.frame fun t y => ((1 - P.weight t y) * χ y) • χ y • W t y := by
    refine (hmul (fun t y => c t y * χ y) (hc.mul hχ') k2.isCompactPath).pathMean_le_mul P.isFrame
      hK₁ fun t y => (hRd (by positivity) t y).trans_eq ?_
    rw [norm_smul, norm_smul, norm_mul, ← sq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    ring
  have n2 : pathMean P.frame (fun t y => (c t y * (ε / 4 / (K₁ * χ y ^ 2 + ε / 4))) • R t y) ≤
      ε / 4 * pathMean P'.frame V' := by
    exact (h.hasCommonCores hP hP' hX hX' hB).pathMean_le_mul hV'.isCompactPath (by positivity)
      fun t y => (hRd (by positivity) t y).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) (hc1 t y)) (norm_nonneg _))
  have n3 : pathMean P.frame (fun t y => c t y • R t y) ≤ ε / 2 *
      (pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r ρ V')) := by
    have m1 := (hmul (fun t y => c t y * (K₁ * χ y ^ 2 / (K₁ * χ y ^ 2 + ε / 4)))
      (hdiv (continuous_const.mul (hχ.continuous.pow 2))) hRc).pathMean_add_le P.isFrame
        (hmul (fun t y => c t y * (ε / 4 / (K₁ * χ y ^ 2 + ε / 4))) (hdiv continuous_const) hRc)
    have m2 (t : ℝ) (y : Y) : (c t y * (K₁ * χ y ^ 2 / (K₁ * χ y ^ 2 + ε / 4))) • R t y +
        (c t y * (ε / 4 / (K₁ * χ y ^ 2 + ε / 4))) • R t y = c t y • R t y := by
      rw [← add_smul, ← mul_add, ← add_div, div_self (n0 y).ne', mul_one]
    simp only [m2] at m1
    have q3 := pathMean_nonneg (e := P'.frame) (f := V')
    have q4 := pathMean_nonneg (e := P'.frame) (f := P'.hessian (-1) r ρ V')
    have m3 := mul_le_of_le_div hK₁ hε (add_nonneg q3 q4) k4 k5
    nlinarith
  have n4 : ∫ p : ℝ × Y, (1 - P.weight p.1 p.2) * ⟪T p.1 p.2, X p.1 p.2⟫
      ∂(volume.prod (frameVolume P.frame)) =
      (∫ p : ℝ × Y, (1 - P.weight p.1 p.2) * (2 * P.sine p.2 ^ 2) * ⟪L p.1 p.2, X p.1 p.2⟫
        ∂(volume.prod (frameVolume P.frame))) +
      ∫ p : ℝ × Y, ⟪c p.1 p.2 • R p.1 p.2, X p.1 p.2⟫ ∂(volume.prod (frameVolume P.frame)) := by
    have m1 := (hmul (fun t y => c t y * (2 * P.sine y ^ 2)) (hc.mul hs) k8).integrable_inner
      P.isFrame hX''.isCompactPath
    simp only [real_inner_smul_left] at m1
    have m2 := (hmul c hc hRc).integrable_inner P.isFrame hX''.isCompactPath
    rw [← integral_add m1 m2]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [hR, real_inner_smul_left, inner_sub_left, c]
    ring
  have n5 := (hmul c hc hRc).abs_integral_inner_le P.isFrame hX''.isCompactPath
  exact abs_le_of_eq_add n4 k6 n5 n3 (pathMean_nonneg _) (pathMean_nonneg _) (pathMean_nonneg _)
    (pathMean_nonneg _) hε

end CurveCopy

end SeibergWitten.VortexSurface
