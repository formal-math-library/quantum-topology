/-
Limits of almost critical sequences of maps of the sphere.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.ApproxDeriv
import Canon.Lemmas.Riemannian.Surgery.Width.BoundedForm
import Canon.Lemmas.Riemannian.Surgery.Width.Morrey
import Canon.Lemmas.Riemannian.Surgery.Width.SphereChart

/-!
# A critical limit in both charts

A sequence of maps of the sphere into a compact set with bounded perturbed energy of exponent
`a = 1 + ε > 1` and first variation tending to zero has a subsequence that converges uniformly,
with derivatives converging in `L^{2a}`, in both charts; the limit is critical and its energy is
the limit of the energies.

## Main definitions

* `Riemannian.Width.IsStrongLimit`: uniform convergence with strong convergence of the derivatives.

## Main results

* `Riemannian.Width.exists_subseq_tendstoUniformly`: uniform compactness in the two charts.
* `Riemannian.Width.exists_critical_limit`: the critical limit.
* `Riemannian.Width.IsStrongLimit.hasApproxDeriv`, `IsStrongLimit.integral_smul_apply_eq_neg`.
-/

open MeasureTheory Filter Set Complex Metric
open scoped Topology ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The maps tend uniformly to `f` and their derivatives tend to `P` almost everywhere and in the
weighted norm of exponent `2 + 2 ε`, with an integrable majorant of their sizes. -/
structure IsStrongLimit (ε : ℝ) (u : ℕ → ℂ → E) (f : ℂ → E) (P : ℂ → ℂ →L[ℝ] E) : Prop where
  /-- The maps tend uniformly. -/
  tendstoUniformly : TendstoUniformly u f atTop
  /-- The derivative of the limit is measurable. -/
  aestronglyMeasurable : AEStronglyMeasurable P volume
  /-- The derivatives tend almost everywhere. -/
  ae_tendsto : ∀ᵐ z, Tendsto (fun k => fderiv ℝ (u k) z) atTop (𝓝 (P z))
  /-- The sizes have an integrable majorant. -/
  exists_majorant : ∃ g : ℂ → ℝ, Integrable g ∧ (∀ z, 0 ≤ g z) ∧
    (∀ k, ∀ᵐ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))) ≤ g z) ∧
    ∀ᵐ z, growth (roundDensity z) ε (pairSq (derivPair (P z))) ≤ g z
  /-- The derivatives tend in the weighted norm. -/
  tendsto_integral : Tendsto (fun k => ∫ z, roundDensity z ^ (-ε) *
    ‖fderiv ℝ (u k) z - P z‖ ^ (2 + 2 * ε)) atTop (𝓝 0)

variable {ε : ℝ} {u : ℕ → ℂ → E} {f : ℂ → E} {P : ℂ → ℂ →L[ℝ] E}

/-- A subsequence has the same limit. -/
theorem IsStrongLimit.comp (h : IsStrongLimit ε u f P) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsStrongLimit ε (u ∘ φ) f P := by
  obtain ⟨g, hg1, hg0, hg, hgP⟩ := h.exists_majorant
  exact ⟨fun s hs => hφ.tendsto_atTop.eventually (h.tendstoUniformly s hs), h.aestronglyMeasurable,
    h.ae_tendsto.mono fun z hz => hz.comp hφ.tendsto_atTop, ⟨g, hg1, hg0, fun k => hg (φ k), hgP⟩,
    h.tendsto_integral.comp hφ.tendsto_atTop⟩

/-- The derivative of the limit is the weak derivative. -/
theorem IsStrongLimit.integral_smul_apply_eq_neg [FiniteDimensional ℝ E]
    (h : IsStrongLimit ε u f P) (hε : 0 ≤ ε) (hu : ∀ k, ContDiff ℝ 1 (u k)) {B : ℝ}
    (hB : ∀ k z, ‖u k z‖ ≤ B) {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (v : ℂ) : ∫ z, χ z • P z v = -∫ z, fderiv ℝ χ z v • f z := by
  obtain ⟨g, hg1, -, hg, -⟩ := h.exists_majorant
  exact Width.integral_smul_apply_eq_neg hε hu hB
    (fun z => h.tendstoUniformly.tendsto_at z) h.ae_tendsto hg1 hg hχ hχc v

/-- A quarter of a power is at most the weighted power. -/
theorem le_mul_rpow_roundDensity (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    s ≤ 4 * (roundDensity z ^ (-ε) * s) := by
  have h4 : roundDensity z ≤ 4 :=
    div_le_self (by norm_num) (one_le_pow₀ (le_add_of_nonneg_right (normSq_nonneg z)))
  have h1 : (4 : ℝ) ^ (-ε) ≤ roundDensity z ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos (roundDensity_pos z) h4 (by linarith)
  have h2 : (4 : ℝ)⁻¹ ≤ (4 : ℝ) ^ (-ε) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc s = 4 * ((4 : ℝ)⁻¹ * s) := by ring
    _ ≤ 4 * (roundDensity z ^ (-ε) * s) := by gcongr; exact h2.trans h1

/-- A map dominated by an integrable size is in `L^{2a}` against the area. -/
theorem integrable_rpow_norm_of_growth_le (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {T : ℂ → ℂ →L[ℝ] E}
    (hT : AEStronglyMeasurable T volume) {g : ℂ → ℝ} (hg : Integrable g)
    (hle : ∀ᵐ z, growth (roundDensity z) ε (pairSq (derivPair (T z))) ≤ g z) :
    Integrable fun z => ‖T z‖ ^ (2 + 2 * ε) := by
  refine (hg.const_mul 16).mono' (hT.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [hle] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (le_mul_rpow_roundDensity hε hε1 z (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
  linarith [rpow_norm_le_growth (roundDensity_pos z) hε hε1 (T z)]

/-- A strong limit is a limit of the kind of `HasApproxDeriv` on every bounded set. -/
theorem IsStrongLimit.hasApproxDeriv (h : IsStrongLimit ε u f P) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hu : ∀ k, ContDiff ℝ ∞ (u k)) (U : Set ℂ) :
    HasApproxDeriv (ENNReal.ofReal (2 + 2 * ε)) U f P := by
  set p : ℝ := 2 + 2 * ε
  have hp : 0 < p := by simp only [p]; linarith
  have hp' : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  obtain ⟨g, hg1, -, hg, hgP⟩ := h.exists_majorant
  have hmem : ∀ T : ℂ → ℂ →L[ℝ] E, AEStronglyMeasurable T volume →
      Integrable (fun z => ‖T z‖ ^ p) → MemLp T (ENNReal.ofReal p) volume := fun T hT hi => by
    rw [← integrable_norm_rpow_iff hT hp0 ENNReal.ofReal_ne_top, hp']
    exact hi
  have hP := hmem P h.aestronglyMeasurable
    (integrable_rpow_norm_of_growth_le hε hε1 h.aestronglyMeasurable hg1 hgP)
  have hsub : ∀ k, MemLp (fun z => fderiv ℝ (u k) z - P z) (ENNReal.ofReal p) volume := fun k =>
    (hmem _ ((hu k).continuous_fderiv (by simp)).aestronglyMeasurable
      (integrable_rpow_norm_of_growth_le hε hε1
        ((hu k).continuous_fderiv (by simp)).aestronglyMeasurable hg1 (hg k))).sub hP
  refine ⟨⟨u, hu, h.tendstoUniformly.tendstoUniformlyOn, ?_⟩, hP.restrict U⟩
  have hlim : Tendsto (fun k => (∫ z, ‖fderiv ℝ (u k) z - P z‖ ^ p) ^ (1 / p)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => ∫ z, ‖fderiv ℝ (u k) z - P z‖ ^ p) atTop (𝓝 0) := by
      have h4 : Tendsto (fun k => 4 * ∫ z, roundDensity z ^ (-ε) *
          ‖fderiv ℝ (u k) z - P z‖ ^ p) atTop (𝓝 0) := by
        simpa using h.tendsto_integral.const_mul 4
      refine squeeze_zero (fun k => integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _)
        (fun k => ?_) h4
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg
        (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _) ?_
        (Eventually.of_forall fun z => le_mul_rpow_roundDensity hε hε1 z
          (Real.rpow_nonneg (norm_nonneg _) _))
      refine (hg1.const_mul (2 ^ p * 32)).mono' (((continuous_roundDensity.rpow_const fun z =>
        Or.inl (roundDensity_pos z).ne').aestronglyMeasurable.mul
          (((hsub k).aestronglyMeasurable.norm.aemeasurable.pow_const
            p).aestronglyMeasurable)).const_mul 4) ?_
      filter_upwards [hg k, hgP] with z hz hzP
      have hσ := roundDensity_pos z
      have e1 := rpow_norm_le_growth hσ hε hε1 (fderiv ℝ (u k) z)
      have e2 := rpow_norm_le_growth hσ hε hε1 (P z)
      have hm : ‖fderiv ℝ (u k) z - P z‖ ^ p ≤
          2 ^ p * (‖fderiv ℝ (u k) z‖ ^ p + ‖P z‖ ^ p) := by
        refine (Real.rpow_le_rpow (norm_nonneg _) (y := 2 * max ‖fderiv ℝ (u k) z‖ ‖P z‖)
          ((norm_sub_le _ _).trans ?_) hp.le).trans ?_
        · linarith [le_max_left ‖fderiv ℝ (u k) z‖ ‖P z‖, le_max_right ‖fderiv ℝ (u k) z‖ ‖P z‖]
        rw [Real.mul_rpow two_pos.le (le_max_of_le_left (norm_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_cases ‖fderiv ℝ (u k) z‖ ‖P z‖ with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
        · exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
        · exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (Real.rpow_nonneg hσ.le _) (Real.rpow_nonneg (norm_nonneg _) _)))]
      calc 4 * (roundDensity z ^ (-ε) * ‖fderiv ℝ (u k) z - P z‖ ^ p)
          ≤ 4 * (roundDensity z ^ (-ε) *
            (2 ^ p * (‖fderiv ℝ (u k) z‖ ^ p + ‖P z‖ ^ p))) := by gcongr
        _ = 2 ^ p * (4 * (roundDensity z ^ (-ε) * ‖fderiv ℝ (u k) z‖ ^ p) +
            4 * (roundDensity z ^ (-ε) * ‖P z‖ ^ p)) := by ring
        _ ≤ 2 ^ p * (16 * g z + 16 * g z) :=
            mul_le_mul_of_nonneg_left (add_le_add (by linarith) (by linarith)) (by positivity)
        _ = _ := by ring
    have := h0.rpow_const (p := 1 / p) (Or.inr (by positivity))
    rwa [Real.zero_rpow (by positivity)] at this
  have hlim' := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ => zero_le)
    fun k => ?_
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
  rw [(hsub k).eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top, hp', one_div]

/-- **Uniform compactness on the sphere.** Bounded maps of the sphere with bounded sizes in both
charts have a subsequence converging uniformly in both. -/
theorem exists_subseq_tendstoUniformly [FiniteDimensional ℝ E] (hε : 0 < ε) (hε1 : ε ≤ 1)
    {v : ℕ → ℂ → E} (hu : ∀ k, ContDiff ℝ 1 (u k)) (hv : ∀ k, ContDiff ℝ 1 (v k))
    (huv : ∀ k, ∀ z ≠ 0, u k z = v k z⁻¹) {C M : ℝ} (hC : ∀ k z, ‖u k z‖ ≤ C)
    (hC' : ∀ k z, ‖v k z‖ ≤ C)
    (hui : ∀ k, Integrable fun z =>
      growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))))
    (hvi : ∀ k, Integrable fun z =>
      growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (v k) z))))
    (hM : ∀ k, ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))) ≤ M)
    (hM' : ∀ k, ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (v k) z))) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f g : ℂ → E, (∀ z ≠ 0, f z = g z⁻¹) ∧
      TendstoUniformly (u ∘ φ) f atTop ∧ TendstoUniformly (v ∘ φ) g atTop := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hp : 2 < 2 + 2 * ε := by linarith
  set Λ := 16 * |M| + 1
  have hbd : ∀ w : ℂ → E, ContDiff ℝ 1 w →
      Integrable (fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ w z)))) →
      (∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ w z)))) ≤ M →
      ∫ z in closedBall (0 : ℂ) (3 * 1), ‖fderiv ℝ w z‖ ^ (2 + 2 * ε) ≤ Λ := by
    intro w hw hwi hwM
    have hi := integrable_rpow_norm_of_growth_le hε.le hε1
      (hw.continuous_fderiv one_ne_zero).aestronglyMeasurable hwi
      (Eventually.of_forall fun z => le_rfl)
    calc ∫ z in closedBall (0 : ℂ) (3 * 1), ‖fderiv ℝ w z‖ ^ (2 + 2 * ε)
        ≤ ∫ z, ‖fderiv ℝ w z‖ ^ (2 + 2 * ε) :=
          setIntegral_le_integral hi
            (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ ∫ z, 16 * growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ w z))) :=
          integral_mono hi (hwi.const_mul 16) fun z => by
            linarith [le_mul_rpow_roundDensity hε.le hε1 z
              (Real.rpow_nonneg (norm_nonneg (fderiv ℝ w z)) (2 + 2 * ε)),
              rpow_norm_le_growth (roundDensity_pos z) hε.le hε1 (fderiv ℝ w z)]
      _ ≤ Λ := by
          rw [integral_const_mul]
          simp only [Λ]
          linarith [le_abs_self M]
  obtain ⟨φ, hφ, f₁, -, hf⟩ := exists_subseq_tendstoUniformlyOn (R := 1) (C := C) hu hp
    (by positivity : 0 < Λ) (fun k z _ => hC k z) fun k => hbd _ (hu k) (hui k) (hM k)
  obtain ⟨ψ, hψ, g₁, -, hg⟩ := exists_subseq_tendstoUniformlyOn (u := fun k => v (φ k)) (R := 1)
    (C := C) (fun k => hv _) hp (by positivity : 0 < Λ) (fun k z _ => hC' _ z)
    fun k => hbd _ (hv _) (hvi _) (hM' _)
  have hf' : TendstoUniformlyOn (fun k => u (φ (ψ k))) f₁ atTop (closedBall 0 1) := fun s hs =>
    hψ.tendsto_atTop.eventually (hf s hs)
  classical
  -- glue one chart to the other
  have glue : ∀ (a b : ℕ → ℂ → E) (a₁ b₁ : ℂ → E),
      (∀ k, ∀ z ≠ 0, a k z = b k z⁻¹) → TendstoUniformlyOn a a₁ atTop (closedBall 0 1) →
      TendstoUniformlyOn b b₁ atTop (closedBall 0 1) →
      TendstoUniformly a (fun z => if ‖z‖ ≤ 1 then a₁ z else b₁ z⁻¹) atTop := by
    intro a b a₁ b₁ hab ha hb
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 ha δ hδ,
      Metric.tendstoUniformlyOn_iff.1 hb δ hδ] with k hka hkb z
    by_cases hz : ‖z‖ ≤ 1
    · simp only [if_pos hz]
      exact hka z (mem_closedBall_zero_iff.2 hz)
    · have hz0 : z ≠ 0 := fun h => hz (by simp [h])
      simp only [if_neg hz, hab k z hz0]
      exact hkb z⁻¹ (by
        rw [mem_closedBall_zero_iff, norm_inv]
        exact inv_le_one_of_one_le₀ (not_le.1 hz).le)
  have h1 := glue _ _ f₁ g₁ (fun k => huv (φ (ψ k))) hf' hg
  have h2 := glue _ _ g₁ f₁
    (fun k z hz => by rw [huv (φ (ψ k)) z⁻¹ (inv_ne_zero hz), inv_inv]) hg hf'
  refine ⟨φ ∘ ψ, hφ.comp hψ, _, _, fun z hz => ?_, h1, h2⟩
  exact tendsto_nhds_unique (h1.tendsto_at z)
    ((h2.tendsto_at z⁻¹).congr fun k => (huv _ z hz).symm)

/-- The size is controlled by the perturbed energy. -/
theorem IsBoundedForm.integral_growth_le {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {D : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ} {K : Set E} {c L : ℝ} (h : IsBoundedForm G D K c L)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hGc : ContinuousOn G K) {w : ℂ → E} (hw : ContDiff ℝ 1 w)
    (hwK : ∀ z, w z ∈ K)
    (hwi : Integrable fun z => growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ w z)))) :
    ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ w z))) ≤
      (1 + 1 / c) ^ 2 * (2 * (1 + ε) * perturbedEnergy G (1 + ε) w + ∫ z, roundDensity z) := by
  set S := fun z => pairForm (G (w z)) (derivPair (fderiv ℝ w z)) (derivPair (fderiv ℝ w z))
  have hd : ∀ z, roundDensity z * (1 + S z / roundDensity z) ^ (1 + ε) =
      2 * (1 + ε) * perturbedDensity (roundDensity z) ε (S z) + roundDensity z := fun z => by
    have : 1 + ε ≠ 0 := by linarith
    simp only [perturbedDensity, perturb,
      show 1 + 2 * (S z / 2 / roundDensity z) = 1 + S z / roundDensity z by ring]
    field_simp
    ring
  have hpi : Integrable fun z => perturbedDensity (roundDensity z) ε (S z) := by
    refine (hwi.const_mul ((1 + L) ^ 2)).mono' ?_ (Eventually.of_forall fun z =>
      h.abs_perturbedDensity_le (roundDensity_pos z) hε hε1 (hwK z) _)
    have hG : Continuous fun z => G (w z) := hGc.comp_continuous hw.continuous hwK
    have hd := continuous_derivPair_fderiv hw
    have hc : Continuous fun x : ℝ => perturb (1 + ε) x := by
      unfold perturb
      exact (((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
        fun _ => Or.inr (by linarith)).sub continuous_const).div_const _
    exact (continuous_roundDensity.mul (hc.comp
      (((((hG.clm_apply hd.fst).clm_apply hd.fst).add ((hG.clm_apply hd.snd).clm_apply
        hd.snd)).div_const 2).div continuous_roundDensity
          fun z => (roundDensity_pos z).ne'))).aestronglyMeasurable
  have hSi : Integrable fun z => roundDensity z * (1 + S z / roundDensity z) ^ (1 + ε) := by
    simp_rw [hd]
    exact (hpi.const_mul _).add integrable_roundDensity
  calc ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ w z)))
      ≤ ∫ z, (1 + 1 / c) ^ 2 * (roundDensity z * (1 + S z / roundDensity z) ^ (1 + ε)) := by
        refine integral_mono hwi (hSi.const_mul _) fun z => ?_
        exact growth_le_of_le_mul (roundDensity_pos z) hε hε1 (pairSq_nonneg _)
          (le_add_of_nonneg_right (one_div_nonneg.2 h.pos.le)) (h.pairForm_nonneg (hwK z) _)
          (by
            have h1 := h.lower_pair (hwK z) (derivPair (fderiv ℝ w z))
            have h2 := h.pairForm_nonneg (hwK z) (derivPair (fderiv ℝ w z))
            rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
            exact le_add_of_nonneg_of_le h2 ((le_div_iff₀ h.pos).2 (by linarith)))
    _ = _ := by
        simp_rw [hd]
        rw [integral_const_mul, integral_add (hpi.const_mul _) integrable_roundDensity,
          integral_const_mul, perturbedEnergy_eq_integral]

/-- Differences of maps of the sphere are maps of the sphere. -/
theorem IsSphereMap.sub {u v : ℂ → E} (hu : IsSphereMap u) (hv : IsSphereMap v) :
    IsSphereMap fun z => u z - v z := by
  obtain ⟨hu, a, ha, hua⟩ := hu
  obtain ⟨hv, b, hb, hvb⟩ := hv
  exact ⟨hu.sub hv, fun z => a z - b z, ha.sub hb, fun z hz => by simp only [hua z hz, hvb z hz]⟩

/-- **The critical limit.** -/
theorem exists_critical_limit [FiniteDimensional ℝ E] {G : E → E →L[ℝ] E →L[ℝ] ℝ} {K : Set E}
    (hK : IsCompact K) (hG : ContDiff ℝ ∞ G) (hs : ∀ x v w, G x v w = G x w v)
    (hpos : ∀ x v, v ≠ 0 → 0 < G x v v) (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : ∀ k, IsSphereMap (u k))
    (huK : ∀ k z, u k z ∈ K) {Λ : ℝ} (hE : ∀ k, perturbedEnergy G (1 + ε) (u k) ≤ Λ)
    (hcrit : ∀ N : ℝ, ∀ δ > 0, ∃ k₀, ∀ k ≥ k₀, ∀ ξ : ℂ → E, IsSphereMap ξ → (∀ z, ‖ξ z‖ ≤ N) →
      (∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))) ≤ N →
      |perturbedVariation G (1 + ε) (u k) ξ| ≤ δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (v : ℕ → ℂ → E) (f g : ℂ → E) (P Q : ℂ → ℂ →L[ℝ] E),
      (∀ k, ContDiff ℝ ∞ (v k) ∧ (∀ z, v k z ∈ K) ∧ ∀ z ≠ 0, u (φ k) z = v k z⁻¹) ∧
      (∀ z, f z ∈ K ∧ g z ∈ K) ∧ (∀ z ≠ 0, f z = g z⁻¹) ∧
      IsStrongLimit ε (u ∘ φ) f P ∧ IsStrongLimit ε v g Q ∧
      (∀ ξ, IsSphereMap ξ → ∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (f z)
        (derivPair (P z)) (ξ z) (derivPair (fderiv ℝ ξ z)) = 0) ∧
      (∀ ξ, IsSphereMap ξ → ∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (g z)
        (derivPair (Q z)) (ξ z) (derivPair (fderiv ℝ ξ z)) = 0) ∧
      Tendsto (fun k => perturbedEnergy G (1 + ε) (u (φ k))) atTop
        (𝓝 (∫ z, perturbedDensity (roundDensity z) ε
          (pairForm (G (f z)) (derivPair (P z)) (derivPair (P z))))) := by
  have hKc := hK.isClosed
  obtain ⟨c, L, h⟩ := exists_isBoundedForm isOpen_univ hK (subset_univ K)
    (hG.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn (fun x _ => hs x) fun x _ => hpos x
  have hGc : ContinuousOn G K := hG.continuous.continuousOn
  have hDc : ContinuousOn (fderiv ℝ G) K := (hG.continuous_fderiv (by simp)).continuousOn
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  choose hus v hvs huv using hu
  have hu' : ∀ k, IsSphereMap (u k) := fun k => ⟨hus k, v k, hvs k, huv k⟩
  have hv' : ∀ k, IsSphereMap (v k) := fun k => .of_second_half (hus k) (hvs k) (huv k)
  have hu1 : ∀ k, ContDiff ℝ 1 (u k) := fun k => (hus k).of_le (by simp)
  have hv1 : ∀ k, ContDiff ℝ 1 (v k) := fun k => (hvs k).of_le (by simp)
  have hvK : ∀ k z, v k z ∈ K := fun k z => by
    have hd : closure ({0}ᶜ : Set ℂ) = univ := closure_compl_singleton 0
    refine hKc.closure_subset_iff.2 (?_ : v k '' ({0}ᶜ : Set ℂ) ⊆ K)
      (image_closure_subset_closure_image (hvs k).continuous
        ⟨z, hd ▸ mem_univ z, rfl⟩)
    rintro _ ⟨w, hw, rfl⟩
    have := huv k w⁻¹ (inv_ne_zero hw)
    rw [inv_inv] at this
    exact this ▸ huK k _
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have hui : ∀ k, Integrable fun z =>
      growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))) :=
    fun k => (hu' k).integrable_growth hε.le
  have hvi : ∀ k, Integrable fun z =>
      growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (v k) z))) :=
    fun k => (hv' k).integrable_growth hε.le
  set M₁ := (1 + 1 / c) ^ 2 * (2 * (1 + ε) * Λ + ∫ z, roundDensity z) with hM₁d
  set M := max M₁ (16 * ((∫ z, roundDensity z) + 4 * M₁))
  have hM₁ : ∀ k, ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))) ≤ M₁ :=
    fun k => (h.integral_growth_le hε.le hε1 hGc (hu1 k) (huK k) (hui k)).trans (by
      rw [hM₁d]; gcongr; exact hE k)
  have hM : ∀ k, ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z))) ≤ M :=
    fun k => (hM₁ k).trans (le_max_left _ _)
  have hM' : ∀ k, ∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (v k) z))) ≤ M :=
    fun k => ((integral_growth_inv_le hε.le hε1 (hu1 k) (huv k) (hui k)).trans
      (by linarith [hM₁ k])).trans (le_max_right _ _)
  have hsC : ∀ k z, ‖u k z‖ ≤ C ∧ ‖v k z‖ ≤ C := fun k z => ⟨hC _ (huK k z), hC _ (hvK k z)⟩
  obtain ⟨φ₀, hφ₀, f, g, hfg, hf, hg⟩ := exists_subseq_tendstoUniformly hε hε1 hu1 hv1 huv
    (fun k z => (hsC k z).1) (fun k z => (hsC k z).2) hui hvi hM hM'
  -- both sequences are almost critical along their differences
  set T := 32 * (|M| + |M|) + 2 * |C|
  have htest : ∀ δ > 0, ∃ k₀, ∀ i ≥ k₀, ∀ j k,
      |perturbedVariation G (1 + ε) (u i) (fun z => u j z - u k z)| ≤ δ := by
    intro δ hδ
    obtain ⟨k₀, hk₀⟩ := hcrit T δ hδ
    refine ⟨k₀, fun i hi j k => hk₀ i hi _ ((hu' j).sub (hu' k)) (fun z => ?_) ?_⟩
    · simp only [T]
      linarith [norm_sub_le (u j z) (u k z), (hsC j z).1, (hsC k z).1, le_abs_self C,
        abs_nonneg M]
    · calc _ ≤ ∫ z, 16 * (growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u j) z))) +
            growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ (u k) z)))) := by
            refine integral_mono (integrable_growth_sub hε.le hε1 (hu1 j) (hu1 k) (hui j) (hui k))
              (((hui j).add (hui k)).const_mul 16) fun z => ?_
            rw [fderiv_fun_sub ((hu1 j).differentiable one_ne_zero z)
              ((hu1 k).differentiable one_ne_zero z), derivPair_sub]
            have hσ := roundDensity_pos z
            refine (growth_le_of_le_mul hσ hε.le hε1 (pairSq_nonneg _) one_le_two
              (add_nonneg (pairSq_nonneg _) (pairSq_nonneg _)) (pairSq_sub_le _ _)).trans ?_
            have := growth_add_le hσ hε.le hε1 (pairSq_nonneg (derivPair (fderiv ℝ (u j) z)))
              (pairSq_nonneg (derivPair (fderiv ℝ (u k) z)))
            linarith
        _ ≤ T := by
            rw [integral_const_mul, integral_add (hui j) (hui k)]
            simp only [T]
            linarith [hM j, hM k, le_abs_self M, abs_nonneg M, abs_nonneg C]
  have hinv : ∀ i, ∀ ξ η : ℂ → E, ContDiff ℝ 1 ξ → ContDiff ℝ 1 η → (∀ z ≠ 0, ξ z = η z⁻¹) →
      perturbedVariation G (1 + ε) (v i) η = perturbedVariation G (1 + ε) (u i) ξ :=
    fun i ξ η hξ hη he => perturbedVariation_inv hs hGd (hu1 i) (hv1 i) hξ hη (huv i) he
  have hsym : ∀ w : ℂ → E, ∀ z a b, G (w z) a b = G (w z) b a := fun w z => hs _
  have htu : ∀ δ > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ k ≥ N, |∫ z, variation G (fderiv ℝ G)
      (roundDensity z) ε (u (φ₀ i) z) (derivPair (fderiv ℝ (u (φ₀ i)) z))
      (u (φ₀ j) z - u (φ₀ k) z)
      (derivPair (fderiv ℝ (fun w => u (φ₀ j) w - u (φ₀ k) w) z))| ≤ δ := fun δ hδ => by
    obtain ⟨k₀, hk⟩ := htest δ hδ
    refine ⟨k₀, fun i hi j _ k _ => ?_⟩
    rw [← perturbedVariation_eq_integral (ε := ε)
      (ξ := fun w => u (φ₀ j) w - u (φ₀ k) w) (hsym _)]
    exact hk _ (hi.trans hφ₀.le_apply) _ _
  obtain ⟨φ₁, hφ₁, P, hPm, hP, hgP, hlimP⟩ := h.exists_subseq_tendsto_fderiv
    (u := fun k => u (φ₀ k)) hε.le hε1 hGc hDc (fun k => hu1 _) (fun k => huK _) (fun k => hui _)
    (fun k => hM _) hf htu
  have htv : ∀ δ > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ k ≥ N, |∫ z, variation G (fderiv ℝ G)
      (roundDensity z) ε (v (φ₀ (φ₁ i)) z) (derivPair (fderiv ℝ (v (φ₀ (φ₁ i))) z))
      (v (φ₀ (φ₁ j)) z - v (φ₀ (φ₁ k)) z)
      (derivPair (fderiv ℝ (fun w => v (φ₀ (φ₁ j)) w - v (φ₀ (φ₁ k)) w) z))| ≤ δ := fun δ hδ => by
    obtain ⟨k₀, hk⟩ := htest δ hδ
    refine ⟨k₀, fun i hi j _ k _ => ?_⟩
    rw [← perturbedVariation_eq_integral (ε := ε)
      (ξ := fun w => v (φ₀ (φ₁ j)) w - v (φ₀ (φ₁ k)) w) (hsym _),
      hinv _ (fun w => u (φ₀ (φ₁ j)) w - u (φ₀ (φ₁ k)) w) _ ((hu1 _).sub (hu1 _))
        ((hv1 _).sub (hv1 _)) fun z hz => by rw [huv _ z hz, huv _ z hz]]
    exact hk _ (hi.trans (hφ₁.le_apply.trans hφ₀.le_apply)) _ _
  obtain ⟨φ₂, hφ₂, Q, hQm, hQ, hgQ, hlimQ⟩ := h.exists_subseq_tendsto_fderiv
    (u := fun k => v (φ₀ (φ₁ k))) hε.le hε1 hGc hDc (fun k => hv1 _) (fun k => hvK _)
    (fun k => hvi _) (fun k => hM' _) (fun s hs => hφ₁.tendsto_atTop.eventually (hg s hs)) htv
  set φ := φ₀ ∘ φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₀.comp (hφ₁.comp hφ₂)
  have SP : IsStrongLimit ε (u ∘ φ) f P :=
    (⟨fun s hs => hφ₁.tendsto_atTop.eventually (hf s hs), hPm, hP, hgP, hlimP⟩ :
      IsStrongLimit ε (fun k => u (φ₀ (φ₁ k))) f P).comp hφ₂
  have SQ : IsStrongLimit ε (fun k => v (φ k)) g Q :=
    ⟨fun s hs => (hφ₁.comp hφ₂).tendsto_atTop.eventually (hg s hs), hQm, hQ, hgQ, hlimQ⟩
  have hlimit : ∀ (w : ℕ → ℂ → E) (b : ℂ → E) (R : ℂ → ℂ →L[ℝ] E), IsStrongLimit ε w b R →
      (∀ k, ContDiff ℝ 1 (w k)) → (∀ k z, w k z ∈ K) →
      (∀ ξ, IsSphereMap ξ → Tendsto (fun k => perturbedVariation G (1 + ε) (w k) ξ) atTop (𝓝 0)) →
      ∀ ξ, IsSphereMap ξ → ∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (b z)
        (derivPair (R z)) (ξ z) (derivPair (fderiv ℝ ξ z)) = 0 := by
    intro w b R hS hw1 hwK h0 ξ hξ
    obtain ⟨maj, hmi, -, hm, -⟩ := hS.exists_majorant
    obtain ⟨hξs, η, hη, hξη⟩ := id hξ
    obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hξs.continuous.continuousOn
    obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hη.continuous.continuousOn
    have hN : ∀ z, ‖ξ z‖ ≤ max B₁ B₂ := fun z => by
      rcases le_or_gt ‖z‖ 1 with hz | hz
      · exact (hB₁ z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)
      · rw [hξη z fun h => by simp [h] at hz; linarith]
        refine (hB₂ _ ?_).trans (le_max_right _ _)
        rw [mem_closedBall_zero_iff, norm_inv]
        exact inv_le_one_of_one_le₀ hz.le
    have ht := h.tendsto_integral_variation hε.le hε1 hKc hGc hDc hw1 hwK
      (fun z => hS.tendstoUniformly.tendsto_at z) hS.ae_tendsto hmi hm (hξs.of_le (by simp)) hN
      (hξ.integrable_growth hε.le)
    simp only [← perturbedVariation_eq_integral (hsym _)] at ht
    exact tendsto_nhds_unique ht (h0 ξ hξ)
  have hzero : ∀ ξ, IsSphereMap ξ →
      Tendsto (fun k => perturbedVariation G (1 + ε) (u k) ξ) atTop (𝓝 0) := by
    intro ξ hξ
    obtain ⟨hξs, η, hη, hξη⟩ := id hξ
    obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hξs.continuous.continuousOn
    obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hη.continuous.continuousOn
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨k₀, hk₀⟩ := hcrit
      (max (max B₁ B₂) (∫ z, growth (roundDensity z) ε (pairSq (derivPair (fderiv ℝ ξ z)))))
      (δ / 2) (by linarith)
    refine ⟨k₀, fun k hk => ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs]
    refine (hk₀ k hk ξ hξ (fun z => le_max_of_le_left ?_) (le_max_right _ _)).trans_lt (by linarith)
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · exact (hB₁ z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)
    · rw [hξη z fun h => by simp [h] at hz; linarith]
      refine (hB₂ _ ?_).trans (le_max_right _ _)
      rw [mem_closedBall_zero_iff, norm_inv]
      exact inv_le_one_of_one_le₀ hz.le
  have hzero' : ∀ ξ, IsSphereMap ξ →
      Tendsto (fun k => perturbedVariation G (1 + ε) (v k) ξ) atTop (𝓝 0) := by
    intro ξ hξ
    obtain ⟨hξs, η, hη, hξη⟩ := id hξ
    have hη' : IsSphereMap η := .of_second_half hξs hη hξη
    refine (hzero η hη').congr fun k => (hinv k η ξ (hη.of_le (by simp)) (hξs.of_le (by simp))
      fun z hz => by rw [hξη _ (inv_ne_zero hz), inv_inv]).symm
  obtain ⟨maj, hmi, -, hm, -⟩ := SP.exists_majorant
  refine ⟨φ, hφ, fun k => v (φ k), f, g, P, Q, fun k => ⟨hvs _, hvK _, huv _⟩,
    fun z => ⟨hKc.mem_of_tendsto (SP.tendstoUniformly.tendsto_at z)
      (Eventually.of_forall fun k => huK _ z), hKc.mem_of_tendsto (SQ.tendstoUniformly.tendsto_at z)
      (Eventually.of_forall fun k => hvK _ z)⟩, hfg, SP, SQ,
    hlimit _ f P SP (fun k => hu1 _) (fun k => huK _)
      (fun ξ hξ => (hzero ξ hξ).comp hφ.tendsto_atTop),
    hlimit _ g Q SQ (fun k => hv1 _) (fun k => hvK _)
      (fun ξ hξ => (hzero' ξ hξ).comp hφ.tendsto_atTop), ?_⟩
  exact h.tendsto_integral_perturbedDensity hε.le hε1 hKc hGc (u := u ∘ φ) (fun k => hu1 _)
    (fun k => huK _) (fun z => SP.tendstoUniformly.tendsto_at z) SP.ae_tendsto hmi hm

end Riemannian.Width
