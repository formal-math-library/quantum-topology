/-
The derivatives of the perturbed energy at a limit of maps of the sphere.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Selection
import Canon.Lemmas.Riemannian.Surgery.Width.SphereLimit

/-!
# The derivatives of the perturbed energy at a limit

At a limit of maps of the sphere, given by the map and its derivative, the derivatives of the
perturbed energy in time and in the parameter are integrals of the pointwise expressions.  The
first passes to strong limits; the second does not increase.

## Main definitions

* `Riemannian.Width.limitTimeDeriv`, `Riemannian.Width.limitEntropy`.

## Main results

* `Riemannian.Width.IsStrongLimit.tendsto_perturbedTimeDeriv`.
* `Riemannian.Width.IsStrongLimit.limitEntropy_le`: semicontinuity, also for moving fields.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time derivative of the perturbed energy at a map with given derivative. -/
def limitTimeDeriv (G G' : E → E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) (f : ℂ → E) (P : ℂ → ℂ →L[ℝ] E) : ℝ :=
  ∫ z, weight (roundDensity z) ε (pairForm (G (f z)) (derivPair (P z)) (derivPair (P z))) *
    (pairForm (G' (f z)) (derivPair (P z)) (derivPair (P z)) / 2)

/-- The density of the derivative in the parameter at a map with given derivative. -/
def entropyDensity (G : E → E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) (f : ℂ → E) (P : ℂ → ℂ →L[ℝ] E) (z : ℂ) :
    ℝ :=
  roundDensity z * perturbDeriv (1 + ε)
    (pairForm (G (f z)) (derivPair (P z)) (derivPair (P z)) / 2 / roundDensity z)

/-- The derivative of the perturbed energy in the parameter at a map with given derivative. -/
def limitEntropy (G : E → E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) (f : ℂ → E) (P : ℂ → ℂ →L[ℝ] E) : ℝ :=
  ∫ z, entropyDensity G ε f P z

variable {G G' : E → E →L[ℝ] E →L[ℝ] ℝ} {ε : ℝ} {u : ℕ → ℂ → E} {f : ℂ → E}
  {P : ℂ → ℂ →L[ℝ] E}

/-- At a smooth map the time derivative is the pointwise expression. -/
theorem perturbedTimeDeriv_eq_limitTimeDeriv (w : ℂ → E) :
    perturbedTimeDeriv G G' (1 + ε) w = limitTimeDeriv G G' ε w (fderiv ℝ w) := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have he : (2 : ℝ) * roundEnergyDensity G w z =
      pairForm (G (w z)) (derivPair (fderiv ℝ w z)) (derivPair (fderiv ℝ w z)) / roundDensity z := by
    simp only [roundEnergyDensity, meanDensity, pairForm, derivPair]
    ring
  simp only [weight, he, add_sub_cancel_left, meanDensity, pairForm, derivPair]

/-- At a smooth map the derivative in the parameter is the pointwise expression. -/
theorem perturbedEntropy_eq_limitEntropy (w : ℂ → E) :
    perturbedEntropy G (1 + ε) w = limitEntropy G ε w (fderiv ℝ w) :=
  rfl

/-- **The time derivative passes to strong limits.** -/
theorem IsStrongLimit.tendsto_perturbedTimeDeriv {D : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {K : Set E}
    {c L : ℝ} (h : IsStrongLimit ε u f P) (hB : IsBoundedForm G D K c L) (hK : IsClosed K)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hG : Continuous G) (hG' : Continuous G') {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x ∈ K, ∀ v, |G' x v v| ≤ C * G x v v) (hu : ∀ k, ContDiff ℝ 1 (u k))
    (huK : ∀ k z, u k z ∈ K) :
    Tendsto (fun k => perturbedTimeDeriv G G' (1 + ε) (u k)) atTop
      (𝓝 (limitTimeDeriv G G' ε f P)) := by
  obtain ⟨g, hgi, hg0, hg, hgP⟩ := h.exists_majorant
  simp only [perturbedTimeDeriv_eq_limitTimeDeriv]
  have hfK : ∀ z, f z ∈ K := fun z =>
    hK.mem_of_tendsto (h.tendstoUniformly.tendsto_at z) (Eventually.of_forall fun k => huK k z)
  have hc : Continuous fun q : E × E × E =>
      G q.1 q.2.1 q.2.1 + G q.1 q.2.2 q.2.2 := by
    exact (((hG.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_fst.comp continuous_snd)).add (((hG.comp continuous_fst).clm_apply
      (continuous_snd.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd))
  have hc' : Continuous fun q : E × E × E =>
      G' q.1 q.2.1 q.2.1 + G' q.1 q.2.2 q.2.2 := by
    exact (((hG'.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_fst.comp continuous_snd)).add (((hG'.comp continuous_fst).clm_apply
      (continuous_snd.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd))
  have hbound : ∀ (z : ℂ) (x : E), x ∈ K → ∀ T : ℂ →L[ℝ] E,
      |weight (roundDensity z) ε (pairForm (G x) (derivPair T) (derivPair T)) *
        (pairForm (G' x) (derivPair T) (derivPair T) / 2)| ≤
      C * ((1 + ε) * ((1 + L) ^ 2 * growth (roundDensity z) ε (pairSq (derivPair T))) +
        ε / 2 * roundDensity z) := by
    intro z x hx T
    have hσ := roundDensity_pos z
    set S := pairForm (G x) (derivPair T) (derivPair T)
    have hS : 0 ≤ S := hB.pairForm_nonneg hx _
    have h1 : |pairForm (G' x) (derivPair T) (derivPair T)| ≤ C * S := by
      refine (abs_add_le _ _).trans ((add_le_add (hb x hx _) (hb x hx _)).trans_eq ?_)
      simp only [S, pairForm]
      ring
    have h2 : weight (roundDensity z) ε S * (S / 2) ≤
        (1 + ε) * perturbedDensity (roundDensity z) ε S + ε / 2 * roundDensity z := by
      have h3 := mul_le_mul_of_nonneg_left (rpow_mul_sub_perturb_le (a := 1 + ε)
        (e := S / 2 / roundDensity z) (by linarith) (by positivity)) hσ.le
      rw [show 1 + 2 * (S / 2 / roundDensity z) = 1 + S / roundDensity z by ring,
        add_sub_cancel_left] at h3
      have hid : roundDensity z * ((1 + S / roundDensity z) ^ ε * (S / 2 / roundDensity z)) =
          weight (roundDensity z) ε S * (S / 2) := by
        rw [weight]
        field_simp
      simp only [perturbedDensity]
      linarith
    have hw : 0 ≤ weight (roundDensity z) ε S := Real.rpow_nonneg (by positivity) _
    have h4 := hB.abs_perturbedDensity_le hσ hε hε1 hx (derivPair T)
    rw [abs_mul, abs_of_nonneg hw, abs_div, abs_two]
    calc weight (roundDensity z) ε S * (|pairForm (G' x) (derivPair T) (derivPair T)| / 2)
        ≤ weight (roundDensity z) ε S * (C * S / 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 two_pos.le) hw
      _ = C * (weight (roundDensity z) ε S * (S / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans (add_le_add (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans h4) (by linarith)) le_rfl)) hC
  refine tendsto_integral_of_dominated_convergence
    (fun z => C * ((1 + ε) * ((1 + L) ^ 2 * g z) + ε / 2 * roundDensity z)) (fun k => ?_)
    ((((hgi.const_mul _).const_mul _).add (integrable_roundDensity.const_mul _)).const_mul _)
    (fun k => ?_) ?_
  · have hu' := (hu k).continuous_fderiv one_ne_zero
    have hq : Continuous fun z => (u k z, fderiv ℝ (u k) z 1, fderiv ℝ (u k) z Complex.I) :=
      (hu k).continuous.prodMk ((hu'.clm_apply continuous_const).prodMk
        (hu'.clm_apply continuous_const))
    exact (((continuous_const.add ((hc.comp hq).div continuous_roundDensity
      fun z => (roundDensity_pos z).ne')).rpow_const fun _ => Or.inr hε).mul
        ((hc'.comp hq).div_const 2)).aestronglyMeasurable
  · filter_upwards [hg k] with z hz
    rw [Real.norm_eq_abs]
    refine (hbound z _ (huK k z) _).trans ?_
    gcongr
  · filter_upwards [h.ae_tendsto] with z hz
    have hx := h.tendstoUniformly.tendsto_at z
    have hq : Tendsto (fun k => (u k z, fderiv ℝ (u k) z 1, fderiv ℝ (u k) z Complex.I)) atTop
        (𝓝 (f z, P z 1, P z Complex.I)) :=
      hx.prodMk_nhds (((ContinuousLinearMap.apply ℝ E (1 : ℂ)).continuous.tendsto _).comp hz
        |>.prodMk_nhds (((ContinuousLinearMap.apply ℝ E Complex.I).continuous.tendsto _).comp hz))
    have hw : Continuous fun s : ℝ => weight (roundDensity z) ε s :=
      (continuous_const.add (continuous_id.div_const _)).rpow_const fun _ => Or.inr hε
    exact ((hw.tendsto _).comp ((hc.tendsto _).comp hq)).mul
      (((hc'.tendsto _).comp hq).div_const 2)

/-- **The derivative in the parameter is semicontinuous.**  The fields may move. -/
theorem IsStrongLimit.limitEntropy_le (h : IsStrongLimit ε u f P) (hε : 0 ≤ ε)
    {Gk : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} (hGk : ∀ k, Continuous (Gk k))
    (hp : ∀ k x v, 0 ≤ Gk k x v v) (hs : ∀ k x v w, Gk k x v w = Gk k x w v)
    (hpG : ∀ x v, 0 ≤ G x v v)
    (hlim : ∀ z, Tendsto (fun k => Gk k (u k z)) atTop (𝓝 (G (f z))))
    (hu : ∀ k, IsSphereMap (u k)) {b : ℝ} (hb : ∀ k, perturbedEntropy (Gk k) (1 + ε) (u k) ≤ b) :
    Integrable (entropyDensity G ε f P) ∧ limitEntropy G ε f P ≤ b := by
  set Φ := entropyDensity G ε f P
  set Ψ : ℕ → ℂ → ℝ := fun k => entropyDensity (Gk k) ε (u k) (fderiv ℝ (u k))
  have hΨi : ∀ k, Integrable (Ψ k) := fun k =>
    ((hu k).integrable_perturb (hs k) (hp k) (hGk k) (by linarith : (1 : ℝ) ≤ 1 + ε)).2
  have hΨ0 : ∀ k z, 0 ≤ Ψ k z := fun k z =>
    mul_nonneg (roundDensity_pos z).le (perturbDeriv_nonneg (div_nonneg (div_nonneg
      (add_nonneg (hp k _ _) (hp k _ _)) two_pos.le) (roundDensity_pos z).le))
  have hΦ0 : ∀ z, 0 ≤ Φ z := fun z =>
    mul_nonneg (roundDensity_pos z).le (perturbDeriv_nonneg (div_nonneg (div_nonneg
      (add_nonneg (hpG _ _) (hpG _ _)) two_pos.le) (roundDensity_pos z).le))
  have hpd : ∀ e : ℝ, 0 ≤ e → ContinuousAt (fun y => perturbDeriv (1 + ε) y) e := fun e he => by
    have h0 : (1 : ℝ) + 2 * e ≠ 0 := by linarith
    have h1 : ContinuousAt (fun y : ℝ => 1 + 2 * y) e := by fun_prop
    exact (((h1.rpow_const (Or.inl h0)).mul (continuousAt_const.mul
      (h1.log h0))).sub
      ((h1.rpow_const (Or.inl h0)).sub continuousAt_const)).div_const _
  have hae : ∀ᵐ z, Tendsto (fun k => Ψ k z) atTop (𝓝 (Φ z)) := by
    filter_upwards [h.ae_tendsto] with z hz
    have hP : ∀ e : ℂ, Tendsto (fun k => fderiv ℝ (u k) z e) atTop (𝓝 (P z e)) := fun e =>
      ((ContinuousLinearMap.apply ℝ E e).continuous.tendsto _).comp hz
    have hq : ∀ e : ℂ, Tendsto (fun k => Gk k (u k z) (fderiv ℝ (u k) z e) (fderiv ℝ (u k) z e))
        atTop (𝓝 (G (f z) (P z e) (P z e))) := fun e =>
      tendsto_clm_apply (tendsto_clm_apply (hlim z) (hP e)) (hP e)
    exact ((hpd _ (div_nonneg (div_nonneg (add_nonneg (hpG _ _) (hpG _ _)) two_pos.le)
      (roundDensity_pos z).le)).tendsto.comp
      ((((hq 1).add (hq Complex.I)).div_const 2).div_const _)).const_mul _
  have hm : AEStronglyMeasurable Φ volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hΨi k).aestronglyMeasurable) hae
  have hb0 : 0 ≤ b := (perturbedEntropy_nonneg (hp 0) _).trans (hb 0)
  have hint : ∫⁻ z, ENNReal.ofReal (Φ z) ≤ ENNReal.ofReal b := by
    calc ∫⁻ z, ENNReal.ofReal (Φ z)
        = ∫⁻ z, liminf (fun k => ENNReal.ofReal (Ψ k z)) atTop := lintegral_congr_ae (by
          filter_upwards [hae] with z hz
          exact (((ENNReal.continuous_ofReal.tendsto _).comp hz).liminf_eq).symm)
      _ ≤ liminf (fun k => ∫⁻ z, ENNReal.ofReal (Ψ k z)) atTop :=
          lintegral_liminf_le' fun k => (hΨi k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal b := by
          refine liminf_le_of_le (by isBoundedDefault) fun a ha => ?_
          obtain ⟨k, hk⟩ := ha.exists
          refine hk.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hΨi k) (Eventually.of_forall (hΨ0 k))]
          exact ENNReal.ofReal_le_ofReal (hb k)
  have hi : Integrable Φ := ⟨hm, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hΦ0)]
    exact hint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff hb0).1 ?_⟩
  rw [limitEntropy, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hΦ0)]
  exact hint

end Riemannian.Width
