/-
The time derivative of the perturbed energy at a critical map of small entropy.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.CriticalJet
import Canon.Lemmas.Riemannian.Surgery.Width.Estimate
import Canon.Lemmas.Riemannian.Surgery.Width.HopfSphere
import Canon.Lemmas.Riemannian.Surgery.Width.SphereGlue
import Canon.Lemmas.Riemannian.Surgery.Width.TargetPlane

/-!
# The time derivative at a critical map of small entropy

Along a Ricci flow of a closed three-manifold the time derivative of the perturbed energy at a
critical map is, when the entropy is small against `1 / ε`,
at most `- 4 π` less half the least scalar curvature times the energy, up to `η`.  The jets of the
map are tangent to the manifold, and almost everywhere they can be taken measurable and tangent
everywhere, which gives the scalar densities of `exists_timeDeriv_le`.

## Main results

* `Riemannian.Width.IsCriticalMap.exists_tangent_deriv`: a measurable tangent derivative.
* `Riemannian.Width.exists_limitTimeDeriv_le_of_hopf`: the estimate given a small Hopf density.
* `Riemannian.Width.exists_limitTimeDeriv_le`: the estimate.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology Manifold Real ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

/-- The quotient of the curvature density by the energy density, against the round area. -/
theorem mul_div_sq_div (ρ K e : ℝ) : ρ * (K / ρ ^ 2 / e) = K / (ρ * e) := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  · rw [div_div, sq, mul_assoc, mul_div, mul_div_mul_left _ _ hρ]

variable {N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {ι : M → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → M}
  {χ : EuclideanSpace ℝ (Fin N) → ℝ} {U : Set (EuclideanSpace ℝ (Fin N))}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a critical map into the manifold can be taken measurable and everywhere
tangent. -/
theorem IsCriticalMap.exists_tangent_deriv {ε : ℝ}
    {G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ}
    {f g : ℂ → EuclideanSpace ℝ (Fin N)} {P Q : ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (h : IsCriticalMap G (range ι) ε f g P Q) (hT : IsTube (n := 3) ι r χ U) :
    Continuous f ∧ ∃ P₀ : ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin N), StronglyMeasurable P₀ ∧
      (P =ᵐ[volume] P₀) ∧ ∀ z v, fderiv ℝ (ι ∘ r) (f z) (P₀ z v) = P₀ z v := by
  obtain ⟨u, v, huv, hSP, -⟩ := h.exists_approx
  refine ⟨hSP.tendstoUniformly.continuous (Frequently.of_forall fun k => (huv k).1.continuous), ?_⟩
  set P₁ := hSP.aestronglyMeasurable.mk P
  have hgood : ∀ᵐ z, P z = P₁ z ∧ ∀ w, fderiv ℝ (ι ∘ r) (f z) (P z w) = P z w := by
    filter_upwards [hSP.ae_tendsto, hSP.aestronglyMeasurable.ae_eq_mk] with z hz he
    refine ⟨he, fun w => hT.fderiv_retraction_fixed_of_tendsto (l := atTop) ?_
      (hSP.tendstoUniformly.tendsto_at z)
      (((ContinuousLinearMap.apply ℝ _ w).continuous.tendsto _).comp hz)
      (Eventually.of_forall fun k => hT.fderiv_apply_eq_self (huv k).2.2.1
        ((huv k).1.differentiable (by simp) z) w)⟩
    obtain ⟨q, hq⟩ := (h.mem z).1
    exact hq ▸ hT.map_mem q
  set bad := toMeasurable volume {z | ¬(P z = P₁ z ∧ ∀ w, fderiv ℝ (ι ∘ r) (f z) (P z w) = P z w)}
  have hnull : volume bad = 0 := (measure_toMeasurable _).trans (ae_iff.1 hgood)
  refine ⟨badᶜ.indicator P₁,
    hSP.aestronglyMeasurable.stronglyMeasurable_mk.indicator (measurableSet_toMeasurable _ _).compl,
    ?_, fun z w => ?_⟩
  · filter_upwards [hgood, compl_mem_ae_iff.2 hnull] with z hz hzb
    rw [indicator_of_mem hzb, ← hz.1]
  · by_cases hz : z ∈ bad
    · simp [indicator_of_notMem (show z ∉ badᶜ from not_not.2 hz)]
    · have hgd : P z = P₁ z ∧ ∀ w, fderiv ℝ (ι ∘ r) (f z) (P z w) = P z w := by
        by_contra hc
        exact hz (subset_toMeasurable _ _ hc)
      rw [indicator_of_mem (show z ∈ badᶜ from hz), ← hgd.1]
      exact hgd.2 w

variable [CompactSpace M]
  {g : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {I : Set ℝ}

/-- **The estimate at a critical map of small entropy and small Hopf density.** -/
theorem exists_limitTimeDeriv_le_of_hopf (hT : IsTube (n := 3) ι r χ U) (hg : IsRicciFlowOn g I)
    {t₀ t₁ : ℝ} (hsub : Icc t₀ t₁ ⊆ I) {η : ℝ} (hη : 0 < η) (Λ : ℝ) {p : ℝ} (hp : 0 < p)
    (R₀ : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ t ∈ Icc t₀ t₁, (∀ q, R₀ ≤ Global.scal (g t) q) →
      ∀ (ε : ℝ) (f f' : ℂ → EuclideanSpace ℝ (Fin N))
        (P P' : ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin N)), 0 < ε → ε ≤ θ →
      IsCriticalMap (ambientMetric (g t) ι r χ) (range ι) ε f f' P P' →
      p ≤ limitEnergy (ambientMetric (g t) ι r χ) ε f P →
      limitEnergy (ambientMetric (g t) ι r χ) ε f P ≤ Λ →
      Integrable (entropyDensity (ambientMetric (g t) ι r χ) ε f P) →
      ε * limitEntropy (ambientMetric (g t) ι r χ) ε f P ≤ θ →
      Integrable (fun z => jetHopf (ambientMetric (g t) ι r χ) (f z) (P z)) →
      (∫ z, ‖jetHopf (ambientMetric (g t) ι r χ) (f z) (P z)‖) ≤ θ →
      limitTimeDeriv (ambientMetric (g t) ι r χ)
          (fieldRate (fun s => ambientMetric (g s) ι r χ) I t) ε f P ≤
        -(4 * π) - R₀ / 2 * limitEnergy (ambientMetric (g t) ι r χ) ε f P + η := by
  obtain ⟨C, hC, hplane⟩ := exists_ambient_plane_bounds hT hg hsub
  have hI : UniqueDiffOn ℝ I := by
    obtain ⟨a, ha, b, hb, hab⟩ := hg.nontrivial.exists_lt
    exact uniqueDiffOn_convex hg.ordConnected.convex ((nonempty_Ioo.2 hab).mono (interior_maximal
      (Ioo_subset_Icc_self.trans (hg.ordConnected.out ha hb)) isOpen_Ioo))
  set Λ' := max Λ 0
  have hΛ' : 0 ≤ Λ' := le_max_right _ _
  obtain ⟨θ₀, hθ₀, hmain⟩ := exists_timeDeriv_le hη Λ (half_pos hp) C
    (3 * C * (4 * Λ' + 4 * π) + 1) R₀
  set D := 4 + 2 * Λ'
  have hD : 0 < D := by positivity
  set θ := min (min (1 / 8) θ₀) (min (θ₀ / D) (p / 2 / D))
  refine ⟨θ, by positivity, fun t ht hR₀ ε f f' P P' hε hεθ hcm hpE hEΛ hSi hS hΦi hΦ => ?_⟩
  have hθ8 : θ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hθ0' : θ ≤ θ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hθD : θ * D ≤ θ₀ := (le_div_iff₀ hD).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hθp : θ * D ≤ p / 2 := (le_div_iff₀ hD).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hε8 : ε ≤ 1 / 8 := hεθ.trans hθ8
  set G := ambientMetric (g t) ι r χ
  set G' := fieldRate (fun s => ambientMetric (g s) ι r χ) I t
  have hG : IsMetricOn G univ := isMetricOn_ambientMetric hT
  have hK : IsCompact (range ι) := isCompact_range hT.contMDiff_embedding.continuous
  obtain ⟨hfc, P₀, hP₀m, hP₀, htan⟩ := hcm.exists_tangent_deriv hT
  -- the scalar densities
  set e : ℂ → ℝ := fun z => jetEnergy G z (f z) (P₀ z) with he_def
  set κ : ℂ → ℝ := fun z => jetCurvature G (f z) (P₀ z) / roundDensity z ^ 2 with hκ_def
  set c : ℂ → ℝ := fun z => κ z / e z
  set T : ℂ → ℝ := fun z => pairForm (G' (f z)) (derivPair (P₀ z)) (derivPair (P₀ z)) / 2
  set φ : ℂ → ℝ := fun z => ‖jetHopf G (f z) (P₀ z)‖
  have he0 : ∀ z, 0 ≤ e z := fun z => IsMetricOn.jetEnergy_nonneg hG _ _ _
  have hm : ∀ z, roundDensity z * e z = (G (f z) (P₀ z 1) (P₀ z 1) +
      G (f z) (P₀ z Complex.I) (P₀ z Complex.I)) / 2 := fun z => by
    rw [he_def]
    exact mul_div_cancel₀ _ (roundDensity_pos z).ne'
  have hpl : ∀ z, T z ≤ -(roundDensity z * (c z + R₀ / 2 * e z)) + C * φ z ∧
      |T z| ≤ C * (roundDensity z * e z) ∧ |κ z| ≤ C * e z ^ 2 := fun z => by
    obtain ⟨h1, h2, h3⟩ := hplane t ht R₀ hR₀ (f z) (hcm.mem z).1 (P₀ z 1) (P₀ z Complex.I)
      (htan z 1) (htan z Complex.I)
    have hρ := roundDensity_pos z
    have hΦ : φ z = ‖(⟨(G (f z) (P₀ z 1) (P₀ z 1) - G (f z) (P₀ z Complex.I) (P₀ z Complex.I)) / 2,
        G (f z) (P₀ z 1) (P₀ z Complex.I)⟩ : ℂ)‖ := by
      rw [← Complex.norm_conj (Complex.mk _ _)]
      rfl
    rw [← hm, ← hΦ] at h1
    rw [← hm] at h2 h3
    refine ⟨h1.trans_eq ?_, h2, ?_⟩
    · rw [mul_add, mul_div_sq_div, ← jetCurvature]
      ring
    · rw [hκ_def]
      beta_reduce
      rw [abs_div, abs_of_pos (pow_pos hρ 2), div_le_iff₀ (pow_pos hρ 2), jetCurvature]
      exact h3.trans_eq (by ring)
  have hc : ∀ z, |c z| ≤ C * e z := fun z => by
    rcases eq_or_lt_of_le (he0 z) with h | h
    · simp [c, ← h]
    · rw [abs_div, abs_of_pos h, div_le_iff₀ h]
      exact (hpl z).2.2.trans_eq (by ring)
  have hce : ∀ z, c z * e z = κ z := fun z => by
    rcases eq_or_lt_of_le (he0 z) with h | h
    · have := (hpl z).2.2
      rw [← h] at this ⊢
      have h0 : κ z = 0 := by simpa using this
      rw [mul_zero, h0]
    · exact div_mul_cancel₀ _ h.ne'
  -- measurability
  have hjm : StronglyMeasurable fun z => ((z, f z, P₀ z, 0) :
      ℂ × EuclideanSpace ℝ (Fin N) × (ℂ →L[ℝ] EuclideanSpace ℝ (Fin N)) ×
        (ℂ →L[ℝ] ℂ →L[ℝ] EuclideanSpace ℝ (Fin N))) :=
    stronglyMeasurable_id.prodMk (hfc.stronglyMeasurable.prodMk (hP₀m.prodMk stronglyMeasurable_const))
  have hem : Measurable e := ((continuous_iff_continuousAt.2 fun j =>
    continuousAt_jetEnergy hG (j₀ := j) (mem_univ _)).comp_stronglyMeasurable hjm).measurable
  have hκm : Measurable κ := (((continuous_iff_continuousAt.2 fun j =>
    continuousAt_jetCurvature hG (j₀ := j) (mem_univ _)).comp_stronglyMeasurable hjm).measurable).div
      (continuous_roundDensity.measurable.pow_const 2)
  have hG'c : Continuous G' := continuous_fieldRate hI (contDiffOn_ambientFamily hT hg) (hsub ht)
  have hTm : Measurable T := by
    have hc' : Continuous fun q : EuclideanSpace ℝ (Fin N) × (ℂ →L[ℝ] EuclideanSpace ℝ (Fin N)) =>
        pairForm (G' q.1) (derivPair q.2) (derivPair q.2) / 2 := by
      simp only [pairForm, derivPair]
      fun_prop
    exact (hc'.comp_stronglyMeasurable (hfc.stronglyMeasurable.prodMk hP₀m)).measurable
  -- the Bochner inputs
  obtain ⟨a₁, H, ha, hτ⟩ := hcm.exists_jetLimit hG hK hε.le (by linarith) (2 * 1)
  obtain ⟨b₁, H', hb, hτ'⟩ := hcm.exists_jetLimit_inv hG hK hε.le (by linarith) (1 : ℝ)⁻¹
  obtain ⟨v, v', hsph⟩ := exists_isSphereJetLimit le_rfl ha hb hcm.eq_inv
  obtain ⟨u, w, huw, hSP, hSQ⟩ := hcm.exists_approx
  have hd₀ := isEnergyDensities_of_tendsto hG
    (fun n => (huw n).2.1.of_le (WithTop.coe_le_coe.2 le_top)) (fun n => (huw n).2.2.2.2) hcm.eq_inv
    hSP.ae_tendsto hSQ.ae_tendsto 1
  have hd : IsEnergyDensities G 1 f f' P P' e κ := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hP₀] with z h0 _
      simp [e, κ, ← h0]
    · filter_upwards [hd₀.snd, hP₀] with z hz h0 hzr
      simp only [e, κ, ← h0]
      exact hz hzr
  have hτ₁ := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2 * 1)) (hτ.mono fun z hz => hz.2)
  have hτ₂ := hτ'.mono fun z hz => hz.2
  have hεk : 8 * ε ^ 2 ≤ ε := by nlinarith
  have hκ : ∀ᵐ z, |κ z| ≤ C * e z ^ 2 := Eventually.of_forall fun z => (hpl z).2.2
  -- the energy and the entropy
  set W : ℂ → ℝ := fun z => roundDensity z * (1 + 2 * e z) ^ (1 + ε)
  obtain ⟨hWi, -⟩ := hsph.integral_defect_le_mul_energy hG hd (k := ε) (by linarith) hε.le one_pos
    le_rfl hC hκ (hsph.integral_defect_le hG hd (by linarith) hεk one_pos hτ₁ hτ₂).2.1
  have ha0 : (1 : ℝ) ≤ 1 + ε := by linarith
  set S : ℂ → ℝ := fun z => roundDensity z * perturb (1 + ε) (e z)
  have hSS : S = fun z => (W z - roundDensity z) / (2 * (1 + ε)) := funext fun z => by
    simp only [S, W, perturb]; ring
  have hSint : Integrable S := by
    rw [hSS]; exact (hWi.sub integrable_roundDensity).div_const _
  have hEeq : limitEnergy G ε f P = ∫ z, S z := integral_congr_ae (hP₀.mono fun z hz => by
    simp only [S, e, ← hz]
    rfl)
  have hW : ∫ z, W z = 2 * (1 + ε) * limitEnergy G ε f P + 4 * π := by
    rw [hEeq, hSS, integral_div, integral_sub hWi integrable_roundDensity, integral_roundDensity]
    field_simp
    ring
  set L : ℂ → ℝ := fun z =>
    roundDensity z * ((1 + 2 * e z) ^ (1 + ε) * Real.log (1 + 2 * e z))
  have hSe : entropyDensity G ε f P =ᵐ[volume] fun z => roundDensity z * perturbDeriv (1 + ε) (e z) :=
    hP₀.mono fun z hz => by
      simp only [e, ← hz]
      rfl
  have hLeq : L = fun z => 2 * (1 + ε) * (roundDensity z * perturbDeriv (1 + ε) (e z)) + 2 * S z :=
    funext fun z => by
      simp only [L, S, rpow_mul_log_eq (by linarith : (1 + ε) ≠ 0) (e z)]
      ring
  have hLi : Integrable L := by
    rw [hLeq]; exact ((hSi.congr hSe).const_mul _).add (hSint.const_mul _)
  have hLint : ∫ z, L z = 2 * (1 + ε) * limitEntropy G ε f P + 2 * limitEnergy G ε f P := by
    rw [hLeq, integral_add ((hSi.congr hSe).const_mul _) (hSint.const_mul _), integral_const_mul,
      integral_const_mul, hEeq, limitEntropy, integral_congr_ae hSe]
  have hEΛ' : limitEnergy G ε f P ≤ Λ' := hEΛ.trans (le_max_left _ _)
  have hεL : ε * ∫ z, L z ≤ θ * D := by
    have hS0 : 0 ≤ limitEntropy G ε f P := by
      rw [limitEntropy, integral_congr_ae hSe]
      exact integral_nonneg fun z =>
        mul_nonneg (roundDensity_pos z).le (perturbDeriv_nonneg (he0 z))
    rw [hLint]
    have h1 := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 2 * (1 + ε) by linarith)
    have h2 := mul_le_mul hεθ hEΛ' (hp.le.trans hpE) (by linarith)
    have h3 : ε * θ ≤ θ := mul_le_of_le_one_left (by linarith) (by linarith)
    simp only [D]
    linarith
  have hei : Integrable fun z => roundDensity z * e z := by
    refine hSint.mono' (continuous_roundDensity.measurable.mul hem).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (roundDensity_pos z).le (he0 z))]
    exact mul_le_mul_of_nonneg_left (le_perturb ha0 (he0 z)) (roundDensity_pos z).le
  have heup : ∫ z, roundDensity z * e z ≤ limitEnergy G ε f P := hEeq ▸
    integral_mono hei hSint fun z =>
      mul_le_mul_of_nonneg_left (le_perturb ha0 (he0 z)) (roundDensity_pos z).le
  have helow : limitEnergy G ε f P ≤ (∫ z, roundDensity z * e z) + ε * ∫ z, L z := by
    rw [hEeq, ← integral_const_mul, ← integral_add hei (hLi.const_mul ε)]
    refine integral_mono hSint (hei.add (hLi.const_mul ε)) fun z => ?_
    have h1 := mul_rpow_sub_one_le ha0 (he0 z)
    have h2 := perturb_le_rpow_mul ha0 (he0 z)
    rw [add_sub_cancel_left] at h1 h2
    have := mul_le_mul_of_nonneg_left
      (show perturb (1 + ε) (e z) ≤ e z + ε * ((1 + 2 * e z) ^ (1 + ε) * Real.log (1 + 2 * e z)) by
        linarith) (roundDensity_pos z).le
    simp only [S, L]
    linarith
  -- the scalar estimate
  have hres := hmain (1 + ε) ε e c T φ (by linarith) (by linarith) hε (by linarith) hem
    (hκm.div hem) hTm he0 hc (fun z => (hpl z).2.1)
    (hΦi.norm.congr (hP₀.mono fun z hz => by simp [φ, hz]))
    (by
      rw [show ∫ z, |φ z| = ∫ z, ‖jetHopf G (f z) (P z)‖ from
        integral_congr_ae (hP₀.mono fun z hz => by simp [φ, hz])]
      exact hΦ.trans hθ0')
    (fun z => by simpa [φ] using (hpl z).1)
    (by linarith) (heup.trans hEΛ) hLi
    (by rw [add_sub_cancel_left]; exact hεL.trans hθD) ?_ ?_
  · have e1 : limitTimeDeriv G G' ε f P = ∫ z, (1 + 2 * e z) ^ (1 + ε - 1) * T z :=
      integral_congr_ae (hP₀.mono fun z hz => by
        simp only [e, T, ← hz, add_sub_cancel_left, weight_eq_jetEnergy])
    rw [e1, hEeq]
    exact hres
  · intro δ hδ hδ1
    have hnn : ∀ x v, 0 ≤ G x v v := fun x v => by
      rcases eq_or_ne v 0 with rfl | h
      · simp
      · exact (hG.pos _ (mem_univ x) v h).le
    obtain ⟨-, -, hle⟩ := hsph.integral_defect_le hG hd (by linarith) hεk hδ hτ₁ hτ₂
    have hD0 : ∀ (r : ℝ) (u : ℂ → EuclideanSpace ℝ (Fin N))
        (Q : ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin N))
        (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] EuclideanSpace ℝ (Fin N)),
        0 ≤ ∫ z in ball (0 : ℂ) r, (jetEnergy G z (u z) (Q z) + δ) ^ (ε - 1) *
          (defectSq G z (u z) (Q z) (H z) / roundDensity z) := fun r u Q H => by
      refine setIntegral_nonneg measurableSet_ball fun z _ => mul_nonneg (Real.rpow_nonneg
        (add_nonneg (IsMetricOn.jetEnergy_nonneg hG _ _ _) hδ.le) _)
        (div_nonneg (add_nonneg (hnn _ _) (hnn _ _)) (roundDensity_pos z).le)
    have hk := mul_nonneg (by positivity : (0 : ℝ) ≤ ε / 4)
      (add_nonneg (hD0 1 f P H) (hD0 (1 : ℝ)⁻¹ f' P' H'))
    calc ∫ z, roundDensity z * (e z * (e z + δ) ^ (ε - 1))
        = ∫ z, roundDensity z * ((e z + δ) ^ (ε - 1) * e z) :=
          integral_congr_ae (Eventually.of_forall fun z => by ring)
      _ ≤ ∫ z, roundDensity z * ((e z + δ) ^ (ε - 1) * κ z) := by linarith
      _ = _ := integral_congr_ae (Eventually.of_forall fun z => by
          beta_reduce
          rw [← hce]
          ring)
  · intro δ hδ hδ1
    obtain ⟨a, b, hab, hlim⟩ := hsph.exists_approx_rpow hG hd (by linarith) hε hεk hδ hδ1 hτ₁ hτ₂
      hC hκ
    refine ⟨a, b, fun n => (hab n).1, fun n => (hab n).2.1, fun n => (hab n).2.2.1, fun n =>
      (hab n).2.2.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hε.le)), hlim⟩
    have hWle : ∫ z, W z ≤ 4 * Λ' + 4 * π := by
      rw [hW]
      have : 2 * (1 + ε) * limitEnergy G ε f P ≤ 4 * Λ' :=
        mul_le_mul (by linarith) hEΛ' (hp.le.trans hpE) (by norm_num)
      linarith
    gcongr

/-- **The estimate at a critical map of small entropy.** -/
theorem exists_limitTimeDeriv_le (hT : IsTube (n := 3) ι r χ U) (hg : IsRicciFlowOn g I)
    {t₀ t₁ : ℝ} (hsub : Icc t₀ t₁ ⊆ I) {η : ℝ} (hη : 0 < η) {p : ℝ} (hp : 0 < p) (Λ R₀ : ℝ) :
    ∃ θ > 0, ∀ t ∈ Icc t₀ t₁, (∀ x, R₀ ≤ Global.scal (g t) x) → ∀ ε ∈ Ioc 0 θ, ∀ f f' P P',
      IsCriticalMap (ambientMetric (g t) ι r χ) (range ι) ε f f' P P' →
      p ≤ limitEnergy (ambientMetric (g t) ι r χ) ε f P →
      limitEnergy (ambientMetric (g t) ι r χ) ε f P ≤ Λ →
      Integrable (entropyDensity (ambientMetric (g t) ι r χ) ε f P) →
      ε * limitEntropy (ambientMetric (g t) ι r χ) ε f P ≤ θ →
      limitTimeDeriv (ambientMetric (g t) ι r χ)
          (fieldRate (fun s => ambientMetric (g s) ι r χ) I t) ε f P ≤
        -4 * π - R₀ / 2 * limitEnergy (ambientMetric (g t) ι r χ) ε f P + η := by
  obtain ⟨θ₁, hθ₁, hest⟩ := exists_limitTimeDeriv_le_of_hopf hT hg hsub hη Λ hp R₀
  obtain ⟨C, hC, hplane⟩ := exists_ambient_plane_bounds hT hg hsub
  obtain ⟨θ₂, hθ₂, -, hhopf⟩ := exists_hopf_critical (E := EuclideanSpace ℝ (Fin N)) hθ₁ Λ C
  refine ⟨min θ₁ θ₂, lt_min hθ₁ hθ₂, fun t ht hR₀ ε hε f f' P P' hcm hpE hEΛ hSi hS => ?_⟩
  obtain ⟨-, P₀, -, hP₀, htan⟩ := hcm.exists_tangent_deriv hT
  have hκ : ∀ᵐ z, |jetCurvature (ambientMetric (g t) ι r χ) (f z) (P z)| ≤
      C * (roundDensity z * jetEnergy (ambientMetric (g t) ι r χ) z (f z) (P z)) ^ 2 := by
    filter_upwards [hP₀] with z hz
    refine (hplane t ht R₀ hR₀ (f z) (hcm.mem z).1 (P z 1) (P z Complex.I) ?_ ?_).2.2.trans_eq ?_
    · rw [hz]; exact htan z 1
    · rw [hz]; exact htan z Complex.I
    · rw [jetEnergy, mul_div_cancel₀ _ (roundDensity_pos z).ne']
  obtain ⟨hi, hΦ⟩ := hhopf _ _ ε f f' P P' (isMetricOn_ambientMetric hT)
    (isCompact_range hT.contMDiff_embedding.continuous) hcm hε.1 (hε.2.trans (min_le_right _ _))
    hEΛ hSi (hS.trans (min_le_right _ _)) hκ
  exact (hest t ht hR₀ ε f f' P P' hε.1 (hε.2.trans (min_le_left _ _)) hcm hpE hEΛ hSi
    (hS.trans (min_le_left _ _)) hi hΦ).trans_eq (by ring)

end Riemannian.Width
