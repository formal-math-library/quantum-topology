/-
The Bochner inequality for the energy density of maps of the sphere.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.BochnerJet

/-!
# The Bochner inequality for the energy density against the round area

For a smooth map of the plane into a metric `G` the energy density `e` against the round density
`ρ` satisfies `Δe - div J = (|α|² + |β|² - |τ|²) / (2 ρ) + 2 ρ e - 2 K / ρ`, where `J` pairs the
tension with the derivative, `α`, `β` are the defects and `K` is the curvature on the derivative.
Nothing is assumed about the map.  For `k ≤ 1` this bounds the divergence of the Bochner flux of
`(e + δ)^k / k` below by the margin.

## Main results

* `Riemannian.Width.hasFDerivAt_roundEnergyDensity`: the derivative of `e`.
* `Riemannian.Width.bochner`: the identity.
* `Riemannian.Width.bochnerMargin_le_div_flux`: the inequality.
* `Riemannian.Width.contDiffOn_bochnerFlux`: the flux is continuously differentiable.
-/

open Complex Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

/-- The reciprocal of the round density `ρ` has the derivative `-roundLogDeriv / ρ`. -/
theorem hasFDerivAt_inv_roundDensity (z : ℂ) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w => (roundDensity w)⁻¹) L z ∧
      ∀ r, L r = -(roundLogDeriv z r / roundDensity z) := by
  have he : (fun w => (roundDensity w)⁻¹) =
      fun w : ℂ => (1 + (w.re * w.re + w.im * w.im)) ^ 2 / 4 := funext fun w => by
    rw [roundDensity, inv_div, normSq_apply]
  have hd := (((reCLM.hasFDerivAt (x := z)).mul reCLM.hasFDerivAt).add
    ((imCLM.hasFDerivAt (x := z)).mul imCLM.hasFDerivAt)).const_add (1 : ℝ) |>.pow 2
    |>.mul_const (4 : ℝ)⁻¹
  refine ⟨_, hd.congr_of_eventuallyEq (Eventually.of_forall fun w => by
    simp [congrFun he w, div_eq_mul_inv]), fun r => ?_⟩
  have hn : (0 : ℝ) < 1 + (z.re * z.re + z.im * z.im) := by
    nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  simp [roundLogDeriv, roundDensity, normSq_apply]
  field_simp
  ring

/-- The derivative of `roundLogDeriv` in one direction. -/
theorem hasFDerivAt_roundLogDeriv (z v : ℂ) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w => roundLogDeriv w v) L z ∧
      ∀ r, L r = -4 * (r.re * v.re + r.im * v.im) / (1 + normSq z) +
        8 * (z.re * v.re + z.im * v.im) * (z.re * r.re + z.im * r.im) / (1 + normSq z) ^ 2 := by
  have he : (fun w => roundLogDeriv w v) = fun w : ℂ =>
      -4 * (w.re * v.re + w.im * v.im) * (1 + (w.re * w.re + w.im * w.im))⁻¹ := funext fun w => by
    rw [roundLogDeriv, normSq_apply, div_eq_mul_inv]
  have hn : (0 : ℝ) < 1 + (z.re * z.re + z.im * z.im) := by
    nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have hden := (((reCLM.hasFDerivAt (x := z)).mul reCLM.hasFDerivAt).add
    ((imCLM.hasFDerivAt (x := z)).mul imCLM.hasFDerivAt)).const_add (1 : ℝ)
  have hnum := (((reCLM.hasFDerivAt (x := z)).mul_const v.re).add
    ((imCLM.hasFDerivAt (x := z)).mul_const v.im)).const_mul (-4 : ℝ)
  refine ⟨_, (hnum.mul ((hasDerivAt_inv hn.ne').comp_hasFDerivAt z hden)).congr_of_eventuallyEq
    (Eventually.of_forall fun w => by simp [congrFun he w]), fun r => ?_⟩
  simp [normSq_apply]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {u : ℂ → E} {z : ℂ}

/-- The derivative of the pairing of two fields along a map: the connection is compatible with
the metric. -/
theorem exists_hasFDerivAt_pairing (hG : IsMetricOn G U) (hy : u z ∈ U)
    (hu : DifferentiableAt ℝ u z) {W W' : ℂ → E} {L L' : ℂ →L[ℝ] E} (hW : HasFDerivAt W L z)
    (hW' : HasFDerivAt W' L' z) :
    ∃ M : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w => G (u w) (W w) (W' w)) M z ∧ ∀ r, M r =
      G (u z) (L r + christoffelCLM G (u z) (fderiv ℝ u z r) (W z)) (W' z) +
        G (u z) (W z) (L' r + christoffelCLM G (u z) (fderiv ℝ u z r) (W' z)) := by
  have hGd : HasFDerivAt G (fderiv ℝ G (u z)) (u z) :=
    ((hG.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, ((hGd.comp z hu.hasFDerivAt).clm_apply hW).clm_apply hW', fun r => ?_⟩
  simp [fderiv_eq_christoffel hG.symm (hG.isInvertible hy)]
  ring

omit [FiniteDimensional ℝ E] in
/-- The derivatives of a smooth map that the proofs use. -/
theorem hasFDerivAt_jet (hu : ContDiffAt ℝ ∞ u z) :
    HasFDerivAt u (fderiv ℝ u z) z ∧
      HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z ∧
      HasFDerivAt (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z) z := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ u) z := hu.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ u)) z := h1.fderiv_right (by simp)
  exact ⟨(hu.differentiableAt (by simp)).hasFDerivAt, (h1.differentiableAt (by simp)).hasFDerivAt,
    (h2.differentiableAt (by simp)).hasFDerivAt⟩

/-- The covariant second derivative of a map has covariant derivatives; exchanging their first
two arguments costs the curvature. -/
theorem exists_hasFDerivAt_jetHessian (hG : IsMetricOn G U) (hy : u z ∈ U)
    (hu : ContDiffAt ℝ ∞ u z) :
    ∃ T : ℂ → ℂ → ℂ →L[ℝ] E,
      (∀ p q, HasFDerivAt
        (fun w => jetHessian G (u w) (fderiv ℝ u w) (fderiv ℝ (fderiv ℝ u) w) p q) (T p q) z) ∧
      (∀ r p q, T p q r = T q p r) ∧
      ∀ r p q,
        (T p q r + christoffelCLM G (u z) (fderiv ℝ u z r)
            (jetHessian G (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) p q)) -
          (T r q p + christoffelCLM G (u z) (fderiv ℝ u z p)
            (jetHessian G (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) r q)) =
        curvature G (u z) (fderiv ℝ u z r) (fderiv ℝ u z p) (fderiv ℝ u z q) := by
  obtain ⟨hud, hAd, hBd⟩ := hasFDerivAt_jet hu
  have hCd : HasFDerivAt (christoffelCLM G) (fderiv ℝ (christoffelCLM G) (u z)) (u z) :=
    (hG.differentiableAt_christoffelCLM hy).hasFDerivAt
  have hd := fun p q => ((hBd.clm_apply (hasFDerivAt_const p z)).clm_apply
    (hasFDerivAt_const q z)).add (((hCd.comp z hud).clm_apply
      (hAd.clm_apply (hasFDerivAt_const p z))).clm_apply (hAd.clm_apply (hasFDerivAt_const q z)))
  refine ⟨_, hd, fun r p q => ?_, fun r p q => ?_⟩
  · have hsym : (fun w => jetHessian G (u w) (fderiv ℝ u w) (fderiv ℝ (fderiv ℝ u) w) p q) =ᶠ[𝓝 z]
        fun w => jetHessian G (u w) (fderiv ℝ u w) (fderiv ℝ (fderiv ℝ u) w) q p := by
      filter_upwards [(hu.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)]
        with w hw
      exact jetHessian_comm hG.symm (fun a b => (hw.isSymmSndFDerivAt (by simp)).eq a b) p q
    exact congrArg (fun L : ℂ →L[ℝ] E => L r) ((hd p q).unique ((hd q p).congr_of_eventuallyEq hsym))
  · have hTs : ∀ a b c, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z a b c =
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) z b a c := fun a b c =>
      congrArg (fun L : ℂ →L[ℝ] E => L c) (((hu.fderiv_right (m := ∞) (by simp)).of_le (m := 2)
        (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp) |>.eq a b)
    have hBs : ∀ a b, fderiv ℝ (fderiv ℝ u) z a b = fderiv ℝ (fderiv ℝ u) z b a := fun a b =>
      ((hu.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq a b
    simp [-christoffelCLM_apply, hG.curvature_eq hy, jetHessian, hTs p r q, hBs p r]
    abel

/-- The derivative of the energy density against the round area is that of the jet. -/
theorem hasFDerivAt_roundEnergyDensity (hG : IsMetricOn G U) (hy : u z ∈ U)
    (hu : ContDiffAt ℝ ∞ u z) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (roundEnergyDensity G u) L z ∧
      ∀ r, L r = jetEnergyDeriv G z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) r := by
  obtain ⟨hud, hAd, -⟩ := hasFDerivAt_jet hu
  obtain ⟨M₁, h₁, hM₁⟩ := exists_hasFDerivAt_pairing hG hy hud.differentiableAt
    (hAd.clm_apply (hasFDerivAt_const (1 : ℂ) z)) (hAd.clm_apply (hasFDerivAt_const (1 : ℂ) z))
  obtain ⟨M₂, h₂, hM₂⟩ := exists_hasFDerivAt_pairing hG hy hud.differentiableAt
    (hAd.clm_apply (hasFDerivAt_const I z)) (hAd.clm_apply (hasFDerivAt_const I z))
  obtain ⟨L, hL, hLr⟩ := hasFDerivAt_inv_roundDensity z
  refine ⟨_, (((h₁.add h₂).mul_const (2 : ℝ)⁻¹).mul hL).congr_of_eventuallyEq
    (Eventually.of_forall fun w => by
      simp [roundEnergyDensity, meanDensity, div_eq_mul_inv]), fun r => ?_⟩
  simp [hM₁, hM₂, hLr, jetEnergyDeriv, jetEnergy, jetHessian, hG.symm (u z) (fderiv ℝ u z 1),
    hG.symm (u z) (fderiv ℝ u z I)]
  ring

/-- The curvature terms that appear when two covariant derivatives are exchanged. -/
theorem curvature_exchange (hG : IsMetricOn G U) {y : E} (hy : y ∈ U) (X Y : E) :
    G y (curvature G y X Y X) Y = -G y (curvature G y X Y Y) X ∧
      G y (curvature G y Y X Y) X = -G y (curvature G y X Y Y) X := by
  refine ⟨hG.apply_curvature_swap hy X Y X Y, ?_⟩
  rw [← neg_apply, ← map_neg]
  congr 2
  simp only [hG.curvature_eq hy]
  abel

/-- **The Bochner identity** for the energy density against the round area of a smooth map. -/
theorem bochner (hG : IsMetricOn G U) (hy : u z ∈ U) (hu : ContDiffAt ℝ ∞ u z) :
    ∃ L : ℂ → ℂ →L[ℝ] ℝ,
      (∀ v, HasFDerivAt (fun w =>
        jetEnergyDeriv G w (u w) (fderiv ℝ u w) (fderiv ℝ (fderiv ℝ u) w) v -
          jetCurrent G w (u w) (fderiv ℝ u w) (fderiv ℝ (fderiv ℝ u) w) v) (L v) z) ∧
      L 1 1 + L I I =
        (defectSq G z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) -
            tensionSq G (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z)) / (2 * roundDensity z) +
          2 * roundDensity z * jetEnergy G z (u z) (fderiv ℝ u z) -
          2 * jetCurvature G (u z) (fderiv ℝ u z) / roundDensity z := by
  obtain ⟨hud, hAd, -⟩ := hasFDerivAt_jet hu
  obtain ⟨T, hT, hTs, hTR⟩ := exists_hasFDerivAt_jetHessian hG hy hu
  obtain ⟨Le, hLe, hLer⟩ := hasFDerivAt_roundEnergyDensity hG hy hu
  obtain ⟨Ls, hLs, hLsr⟩ := hasFDerivAt_inv_roundDensity z
  choose Lp hLp hLpr using hasFDerivAt_roundLogDeriv z
  have hA := fun a => hAd.clm_apply (hasFDerivAt_const a z)
  choose M hM hMr using fun p q : ℂ =>
    exists_hasFDerivAt_pairing hG hy hud.differentiableAt (hT p q) (hA q)
  choose N hN hNr using fun v : ℂ =>
    exists_hasFDerivAt_pairing hG hy hud.differentiableAt ((hT 1 1).add (hT I I)) (hA v)
  refine ⟨_, fun v => (((((hM v 1).add (hM v I)).mul hLs).sub ((hLp v).mul hLe)).sub
    ((hN v).mul hLs)).congr_of_eventuallyEq (Eventually.of_forall fun w => by
      simp [jetEnergyDeriv, jetCurrent, jetTension, jetEnergy_eq, div_eq_mul_inv]), ?_⟩
  have hr := (roundDensity_pos z).ne'
  have hn : (0 : ℝ) < 1 + normSq z := by linarith [normSq_nonneg z]
  have hHs : ∀ p q, jetHessian G (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) p q =
      jetHessian G (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) q p :=
    jetHessian_comm hG.symm fun a b => ((hu.of_le (m := 2)
      (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq a b
  set h := jetHessian G (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) with hh
  set X := fderiv ℝ u z 1 with hX
  set Y := fderiv ℝ u z I with hY
  have hA' : ∀ a r, fderiv ℝ (fderiv ℝ u) z r a + christoffelCLM G (u z) (fderiv ℝ u z r)
      (fderiv ℝ u z a) = h r a := fun a r => rfl
  -- the covariant derivatives of the covariant second derivative
  set D := fun r p q => T p q r + christoffelCLM G (u z) (fderiv ℝ u z r) (h p q) with hD
  have hD' : ∀ r p q, T p q r + christoffelCLM G (u z) (fderiv ℝ u z r) (h p q) = D r p q :=
    fun r p q => rfl
  have e1 : G (u z) (D 1 1 I) Y = G (u z) (D I 1 1) Y +
      G (u z) (curvature G (u z) X Y X) Y := by
    rw [← hTR 1 I 1, map_sub, sub_apply, hD' 1 I 1, hD' I 1 1,
      show D 1 I 1 = D 1 1 I by simp only [hD, hTs 1 I 1, hHs I 1]]
    ring
  have e2 : G (u z) (D I I 1) X = G (u z) (D 1 I I) X +
      G (u z) (curvature G (u z) Y X Y) X := by
    rw [← hTR I 1 I, map_sub, sub_apply, hD' I 1 I, hD' 1 I I,
      show D I 1 I = D I I 1 by simp only [hD, hTs I 1 I, hHs 1 I]]
    ring
  obtain ⟨c1, c2⟩ := curvature_exchange hG hy X Y
  rw [c1] at e1
  rw [c2] at e2
  have hN' : ∀ v r, N v r = G (u z) (D r 1 1 + D r I I) (fderiv ℝ u z v) +
      G (u z) (h 1 1 + h I I) (h r v) := fun v r => by
    rw [hNr]
    simp only [hD, ← hA', ← hh, map_add, add_apply, Pi.add_apply, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.flip_apply, zero_add]
    ring
  have hM' : ∀ p q r, M p q r = G (u z) (D r p q) (fderiv ℝ u z q) +
      G (u z) (h p q) (h r q) := fun p q r => by
    rw [hMr]
    simp only [hD, ← hA', map_add, add_apply, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.flip_apply, zero_add]
  simp only [add_apply, sub_apply, smul_apply, Pi.add_apply, smul_eq_mul, hM', hN', hLer, hLsr,
    hLpr, ← hX, ← hY, ← hh, jetCurvature, defectSq, tensionSq, defectFst, defectSnd, jetTension,
    jetEnergyDeriv, jetEnergy, roundEnergyDensity, meanDensity, one_re, one_im, I_re, I_im,
    map_add, map_sub, map_smul, hHs I 1, e1, e2, hG.symm (u z) Y X,
    hG.symm (u z) (h I I) (h 1 1), hG.symm (u z) X (h 1 1), hG.symm (u z) X (h I I),
    hG.symm (u z) X (h 1 I), hG.symm (u z) Y (h 1 1), hG.symm (u z) Y (h I I),
    hG.symm (u z) Y (h 1 I)]
  simp only [roundLogDeriv, roundDensity, one_re, one_im, I_re, I_im]
  rw [normSq_apply] at hn ⊢
  field_simp
  ring

/-- **The Bochner inequality.**  The divergence of the flux is at least the margin. -/
theorem bochnerMargin_le_div_flux (hG : IsMetricOn G U) (hy : u z ∈ U) (hu : ContDiffAt ℝ ∞ u z)
    {k δ : ℝ} (hk : k ≤ 1) (hδ : 0 < δ) :
    bochnerMargin G k δ z (u z) (fderiv ℝ u z) (fderiv ℝ (fderiv ℝ u) z) ≤
      fderiv ℝ (fun w =>
          bochnerFlux G k δ w (u w) (fderiv ℝ u w) (fderiv ℝ (fderiv ℝ u) w) 1) z 1 +
        fderiv ℝ (fun w =>
          bochnerFlux G k δ w (u w) (fderiv ℝ u w) (fderiv ℝ (fderiv ℝ u) w) I) z I := by
  have hp : ∀ v, 0 ≤ G (u z) v v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hG.pos _ hy v hv).le
  obtain ⟨Le, hLe, hLer⟩ := hasFDerivAt_roundEnergyDensity hG hy hu
  obtain ⟨L, hL, hLsum⟩ := bochner hG hy hu
  set P := fderiv ℝ u z with hP
  set H := fderiv ℝ (fderiv ℝ u) z with hH
  have hq : 0 < jetEnergy G z (u z) P + δ := by linarith [jetEnergy_nonneg (z := z) (P := P) hp]
  have hd : ∀ v, HasFDerivAt
      (fun w => bochnerFlux G k δ w (u w) (fderiv ℝ u w) (fderiv ℝ (fderiv ℝ u) w) v) _ z :=
    fun v => (((hLe.add_const δ).rpow_const (p := k - 1) (Or.inl hq.ne')).mul (hL v))
  rw [(hd 1).fderiv, (hd I).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hLer, ← jetEnergy_eq, ← hP, ← hH]
  have hS := deriv_mul_sub_current_le (z := z) (P := P) hG.symm hp (H := H)
    (fun a b => ((hu.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt
      (by simp)).eq a b)
  have hA : 0 ≤ defectSq G z (u z) P H := add_nonneg (hp _) (hp _)
  set e := jetEnergy G z (u z) P
  set q := e + δ
  have hpw : q ^ (k - 1) = q ^ (k - 1 - 1) * q := by
    rw [Real.rpow_sub_one hq.ne' (k - 1), div_mul_cancel₀ _ hq.ne']
  have hr := roundDensity_pos z
  set d1 := jetEnergyDeriv G z (u z) P H 1
  set d2 := jetEnergyDeriv G z (u z) P H I
  set j1 := jetCurrent G z (u z) P H 1
  set j2 := jetCurrent G z (u z) P H I
  set A := defectSq G z (u z) P H
  set T := tensionSq G (u z) P H
  set ρ := roundDensity z
  have hc : (k - 1) * q ^ (k - 1 - 1) * (q * (A / (2 * ρ))) ≤
      (k - 1) * q ^ (k - 1 - 1) * (d1 * (d1 - j1) + d2 * (d2 - j2)) := by
    refine mul_le_mul_of_nonpos_left (hS.trans ?_)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hq.le _))
    rw [mul_div_assoc]
    gcongr
    linarith
  calc bochnerMargin G k δ z (u z) P H
      = q ^ (k - 1) * (L 1 1 + L I I) + (k - 1) * q ^ (k - 1 - 1) * (q * (A / (2 * ρ))) := by
        rw [hLsum, bochnerMargin]
        rw [show (k - 1) * q ^ (k - 1 - 1) * (q * (A / (2 * ρ))) =
          (k - 1) * (q ^ (k - 1 - 1) * q) * (A / (2 * ρ)) by ring, ← hpw]
        ring
    _ ≤ _ := by nlinarith

/-- The flux of a smooth map is continuously differentiable. -/
theorem contDiffOn_bochnerFlux (hG : IsMetricOn G U) {V : Set ℂ} (hV : IsOpen V)
    (hu : ContDiffOn ℝ ∞ u V) (hUV : MapsTo u V U) {k δ : ℝ} (hδ : 0 < δ) (v : ℂ) :
    ContDiffOn ℝ 1 (fun w => bochnerFlux G k δ w (u w) (fderiv ℝ u w)
      (fderiv ℝ (fderiv ℝ u) w) v) V := by
  intro z hz
  have hy : u z ∈ U := hUV hz
  have hu' : ContDiffAt ℝ ∞ u z := hu.contDiffAt (hV.mem_nhds hz)
  have h2 : ContDiffAt ℝ 2 u z := hu'.of_le (WithTop.coe_le_coe.2 le_top)
  have hA : ContDiffAt ℝ 1 (fderiv ℝ u) z := h2.fderiv_right le_rfl
  have hB : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ u)) z :=
    ((hu'.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hu1 : ContDiffAt ℝ 1 u z := h2.of_le one_le_two
  have hGu : ContDiffAt ℝ 1 (fun w => G (u w)) z :=
    ((hG.contDiffAt hy).of_le (WithTop.coe_le_coe.2 le_top)).comp z hu1
  have hCu : ContDiffAt ℝ 1 (fun w => christoffelCLM G (u w)) z :=
    ((hG.contDiffOn_christoffelCLM.contDiffAt (hG.isOpen.mem_nhds hy)).of_le
      (WithTop.coe_le_coe.2 le_top)).comp z hu1
  have hs : ContDiffAt ℝ 1 (fun w => (roundDensity w)⁻¹) z := by
    rw [show (fun w => (roundDensity w)⁻¹) =
      fun w : ℂ => (1 + (w.re * w.re + w.im * w.im)) ^ 2 / 4 from funext fun w => by
      rw [roundDensity, inv_div, normSq_apply]]
    exact ((contDiffAt_const.add ((reCLM.contDiff.mul reCLM.contDiff).add
      (imCLM.contDiff.mul imCLM.contDiff)).contDiffAt).pow 2).div_const 4
  have hp : ContDiffAt ℝ 1 (fun w => roundLogDeriv w v) z := by
    have hn : ∀ w : ℂ, (1 : ℝ) + (w.re * w.re + w.im * w.im) ≠ 0 := fun w => by
      nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
    rw [show (fun w => roundLogDeriv w v) = fun w : ℂ =>
      -4 * (w.re * v.re + w.im * v.im) / (1 + (w.re * w.re + w.im * w.im)) from funext fun w => by
      rw [roundLogDeriv, normSq_apply]]
    exact ((contDiff_const.mul ((reCLM.contDiff.mul contDiff_const).add
      (imCLM.contDiff.mul contDiff_const))).div (contDiff_const.add
      ((reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff))) hn).contDiffAt
  have hX : ∀ a, ContDiffAt ℝ 1 (fun w => fderiv ℝ u w a) z := fun a =>
    hA.clm_apply contDiffAt_const
  have hH : ∀ a b, ContDiffAt ℝ 1
      (fun w => jetHessian G (u w) (fderiv ℝ u w) (fderiv ℝ (fderiv ℝ u) w) a b) z := fun a b =>
    ((hB.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add
      ((hCu.clm_apply (hX a)).clm_apply (hX b))
  have hpair : ∀ {W W' : ℂ → E}, ContDiffAt ℝ 1 W z → ContDiffAt ℝ 1 W' z →
      ContDiffAt ℝ 1 (fun w => G (u w) (W w) (W' w)) z := fun hW hW' =>
    (hGu.clm_apply hW).clm_apply hW'
  have he : ContDiffAt ℝ 1 (fun w => jetEnergy G w (u w) (fderiv ℝ u w)) z :=
    (((hpair (hX 1) (hX 1)).add (hpair (hX I) (hX I))).div_const 2).mul hs |>.congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [jetEnergy, div_eq_mul_inv])
  have hpos : 0 < jetEnergy G z (u z) (fderiv ℝ u z) + δ := by
    have : 0 ≤ jetEnergy G z (u z) (fderiv ℝ u z) := jetEnergy_nonneg fun w => by
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · exact (hG.pos _ hy w hw).le
    linarith
  refine (((he.add contDiffAt_const).rpow_const_of_ne (p := k - 1) hpos.ne').mul
    (((((hpair (hH v 1) (hX 1)).add (hpair (hH v I) (hX I))).mul hs).sub (hp.mul he)).sub
      ((hpair ((hH 1 1).add (hH I I)) (hX v)).mul hs))).contDiffWithinAt.congr
    (fun w _ => ?_) ?_ <;>
    simp [bochnerFlux, jetEnergyDeriv, jetCurrent, jetTension, div_eq_mul_inv]

end Riemannian.Width
