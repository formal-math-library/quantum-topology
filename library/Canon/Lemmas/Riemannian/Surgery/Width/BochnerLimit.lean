/-
The integrated Bochner inequality at a limit of maps of the sphere.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.JetGrowth
import Canon.Lemmas.Riemannian.Surgery.Width.StressIdentity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The Bochner inequality at a limit with two derivatives

Smooth maps of the sphere tend in each chart, on discs of radii `r` and `1 / r`, to two-jets.
Where the tension of the limit is at most `4 ε²` times its defects, as it is at a critical point of
the perturbed energy, the integrated Bochner inequality keeps a part of the defects.

The limit is also given by its energy density `e` and its curvature density `κ` against the round
area, two functions of the sphere: functions of the plane that are those of `(u, P)` in the disc
of radius `r` and those of the other chart outside.

## Main definitions

* `Riemannian.Width.IsSphereJetLimit`: convergence in the two charts.
* `Riemannian.Width.IsEnergyDensities`: `e` and `κ` are the densities of the limit.

## Main results

* `Riemannian.Width.IsSphereJetLimit.integral_defect_le`: the inequality at the limit.
* `Riemannian.Width.IsSphereJetLimit.integral_defect_le_mul_energy`: its right side is at most a
  multiple of the perturbed energy.
* `Riemannian.Width.IsSphereJetLimit.exists_approx_rpow`: `(e + δ) ^ (k / 2)` is the limit of
  functions of the sphere whose Dirichlet integrals are bounded by a multiple of `k`.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

/-- A property that holds almost everywhere holds at almost every inverse. -/
theorem ae_comp_inv {p : ℂ → Prop} (h : ∀ᵐ z, p z) : ∀ᵐ z : ℂ, p z⁻¹ := by
  rw [ae_iff] at h ⊢
  have hd : DifferentiableOn ℝ (fun z : ℂ => z⁻¹) ({z | ¬p z} \ {0}) := fun z hz =>
    (hasFDerivAt_inv_real hz.2).differentiableAt.differentiableWithinAt
  have h0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
    (measure_mono_null sdiff_subset h)
  refine measure_mono_null (fun z hz => ?_) (measure_union_null h0 (measure_singleton (0 : ℂ)))
  rcases eq_or_ne z 0 with rfl | hz0
  · exact Or.inr rfl
  · exact Or.inl ⟨z⁻¹, ⟨hz, inv_ne_zero hz0⟩, inv_inv z⟩

/-- Outside a disc the inverse lies almost surely in the disc of the inverse radius. -/
theorem ae_inv_mem_ball {r : ℝ} (hr : 0 < r) :
    ∀ᵐ z : ℂ, z ∉ ball (0 : ℂ) r → z⁻¹ ∈ ball (0 : ℂ) r⁻¹ := by
  have hs : ∀ᵐ z : ℂ, ‖z‖ ≠ r := by
    refine measure_mono_null (fun z hz => ?_)
      (Measure.addHaar_sphere_of_ne_zero volume (0 : ℂ) hr.ne')
    simpa using hz
  filter_upwards [hs] with z hz hzr
  rw [mem_ball_zero_iff, not_lt] at hzr
  rw [mem_ball_zero_iff, norm_inv]
  exact inv_strictAnti₀ hr (lt_of_le_of_ne hzr (Ne.symm hz))

/-- A function of the sphere is integrable if it is so on the discs of radii `r` and `1 / r` of
the two charts, and its integral is the sum of the two. -/
theorem integral_eq_add_of_inv {f g : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (ball 0 r)) (hg : IntegrableOn g (ball 0 r⁻¹))
    (h : ∀ᵐ z, z ∉ ball (0 : ℂ) r → f z / roundDensity z = g z⁻¹ / roundDensity z⁻¹) :
    Integrable f ∧ ∫ z, f z = (∫ z in ball 0 r, f z) + ∫ z in ball 0 r⁻¹, g z := by
  set Φ : ℂ → ℝ := fun z => (ball (0 : ℂ) r⁻¹).indicator (fun w => g w / roundDensity w) z
  have hΦ : (fun z => roundDensity z * Φ z) = (ball (0 : ℂ) r⁻¹).indicator g := funext fun z => by
    have := (roundDensity_pos z).ne'
    by_cases hz : z ∈ ball (0 : ℂ) r⁻¹ <;> simp [Φ, hz, mul_div_cancel₀ _ this]
  have hΦi : Integrable fun z => roundDensity z * Φ z := by
    rw [hΦ]; exact (integrable_indicator_iff measurableSet_ball).2 hg
  have he : f =ᵐ[volume] fun z =>
      (ball (0 : ℂ) r).indicator f z + roundDensity z * Φ z⁻¹ := by
    filter_upwards [h, ae_inv_mem_ball hr, ae_ne_zero] with z hz hzi hz0
    by_cases hzr : z ∈ ball (0 : ℂ) r
    · have : z⁻¹ ∉ ball (0 : ℂ) r⁻¹ := by
        rw [mem_ball_zero_iff] at hzr ⊢
        rw [norm_inv, not_lt]
        exact inv_anti₀ (norm_pos_iff.2 hz0) hzr.le
      simp [Φ, hzr, this]
    · simp [Φ, hzr, hzi hzr, ← hz hzr, mul_div_cancel₀ _ (roundDensity_pos z).ne']
  have h1 : Integrable ((ball (0 : ℂ) r).indicator f) :=
    (integrable_indicator_iff measurableSet_ball).2 hf
  have h2 := integrable_roundDensity_mul_comp_inv hΦi
  refine ⟨(h1.add h2).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add h1 h2, integral_roundDensity_mul_comp_inv, hΦ,
    integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ} {k δ ε : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The energy density of a jet is not negative. -/
theorem IsMetricOn.jetEnergy_nonneg (hG : IsMetricOn G univ) (z : ℂ) (x : E) (P : ℂ →L[ℝ] E) :
    0 ≤ jetEnergy G z x P :=
  Width.jetEnergy_nonneg fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact (hG.pos _ (mem_univ x) w hw).le

omit [FiniteDimensional ℝ E] in
/-- The weight is at most its value at energy zero. -/
theorem weight_le (hG : IsMetricOn G univ) (hk : k ≤ 1) (hδ : 0 < δ) (z : ℂ) (x : E)
    (P : ℂ →L[ℝ] E) : (jetEnergy G z x P + δ) ^ (k - 1) ≤ δ ^ (k - 1) :=
  Real.rpow_le_rpow_of_nonpos hδ (le_add_of_nonneg_left (IsMetricOn.jetEnergy_nonneg hG z x P))
    (by linarith)

/-- The terms of the inequality grow at most like `1 + |P|⁴ + |H|²` on a disc. -/
theorem exists_term_bound (hG : IsMetricOn G univ) {K : Set E} (hK : IsCompact K) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ ball (0 : ℂ) r, ∀ x ∈ K, ∀ (P : ℂ →L[ℝ] E) (H : ℂ →L[ℝ] ℂ →L[ℝ] E),
      |tensionSq G x P H / roundDensity z| ≤ C * (1 + ‖P‖ ^ 4 + ‖H‖ ^ 2) ∧
      |defectSq G z x P H / roundDensity z| ≤ C * (1 + ‖P‖ ^ 4 + ‖H‖ ^ 2) ∧
      |roundDensity z * jetEnergy G z x P| ≤ C * (1 + ‖P‖ ^ 4 + ‖H‖ ^ 2) ∧
      |jetCurvature G x P / roundDensity z| ≤ C * (1 + ‖P‖ ^ 4 + ‖H‖ ^ 2) ∧
      roundDensity z * (1 + 2 * jetEnergy G z x P) ^ 2 ≤ C * (1 + ‖P‖ ^ 4 + ‖H‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_jet_bound hG hK
  set M := (1 + r ^ 2) ^ 2 / 4
  have hM : 0 ≤ M := by positivity
  refine ⟨C * M + C + (8 + 32 * C ^ 2 * M ^ 2), by positivity, fun z hz x hx P H => ?_⟩
  obtain ⟨he, hQ, hT, hD⟩ := hC x hx z P H
  have hp : ∀ v, 0 ≤ G x v v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hG.pos _ (mem_univ x) v hv).le
  have hρ := roundDensity_pos z
  have hρM : (roundDensity z)⁻¹ ≤ M := by
    rw [roundDensity, inv_div]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2) (by norm_num)
    · linarith [normSq_nonneg z]
    · rw [normSq_eq_norm_sq, mem_ball_zero_iff] at *
      nlinarith [norm_nonneg z]
  have hρ4 : roundDensity z ≤ 4 :=
    div_le_self (by norm_num) (one_le_pow₀ (le_add_of_nonneg_right (normSq_nonneg z)))
  set W := 1 + ‖P‖ ^ 4 + ‖H‖ ^ 2
  have hW : 1 + ‖P‖ ^ 4 ≤ W := le_add_of_nonneg_right (sq_nonneg _)
  have hW1 : 1 ≤ W := by nlinarith [pow_nonneg (norm_nonneg P) 4]
  have hdiv : ∀ a : ℝ, 0 ≤ a → a ≤ C * W →
      a / roundDensity z ≤ (C * M + C + (8 + 32 * C ^ 2 * M ^ 2)) * W := fun a ha haW => by
    rw [div_eq_mul_inv]
    refine (mul_le_mul haW hρM (inv_nonneg.2 hρ.le) (by positivity)).trans ?_
    nlinarith [mul_nonneg hC0 (zero_le_one.trans hW1), mul_nonneg (zero_le_one.trans hW1)
      (show (0 : ℝ) ≤ 8 + 32 * C ^ 2 * M ^ 2 by positivity)]
  have hP2 : ‖P‖ ^ 2 ≤ W := by nlinarith [sq_nonneg (‖P‖ ^ 2 - 1)]
  have hE := IsMetricOn.jetEnergy_nonneg hG z x P
  have hρe := mul_nonneg hρ.le hE
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (div_nonneg (show 0 ≤ tensionSq G x P H from hp _) hρ.le)]
    exact hdiv _ (hp _) hT
  · have h0 : 0 ≤ defectSq G z x P H := add_nonneg (hp _) (hp _)
    rw [abs_of_nonneg (div_nonneg h0 hρ.le)]
    exact hdiv _ h0 hD
  · rw [abs_of_nonneg hρe]
    refine he.trans ((mul_le_mul_of_nonneg_left hP2 hC0).trans ?_)
    gcongr
    nlinarith [mul_nonneg hC0 hM, sq_nonneg (C * M)]
  · rw [abs_div, abs_of_pos hρ]
    exact hdiv _ (abs_nonneg _) (hQ.trans (by gcongr; linarith))
  · have h1 : (roundDensity z)⁻¹ * (roundDensity z * jetEnergy G z x P) ≤ M * (C * ‖P‖ ^ 2) :=
      mul_le_mul hρM he hρe hM
    rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at h1
    calc roundDensity z * (1 + 2 * jetEnergy G z x P) ^ 2
        ≤ 4 * (2 + 8 * (M * (C * ‖P‖ ^ 2)) ^ 2) := by
          gcongr
          nlinarith [sq_nonneg (1 - 2 * jetEnergy G z x P), pow_le_pow_left₀ hE h1 2]
      _ = 8 + 32 * C ^ 2 * M ^ 2 * ‖P‖ ^ 4 := by ring
      _ ≤ (8 + 32 * C ^ 2 * M ^ 2) * W := by nlinarith [sq_nonneg (C * M)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
          (zero_le_one.trans hW1)

/-- The smooth maps `v n`, with `v' n` in the chart at infinity, tend with two derivatives on the
discs of radii `r` and `1 / r` of the two charts. -/
structure IsSphereJetLimit (r : ℝ) (v v' : ℕ → ℂ → E) (u u' : ℂ → E)
    (P P' : ℂ → ℂ →L[ℝ] E) (H H' : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The maps are read in the two charts. -/
  eq_inv : ∀ n, ∀ z ≠ 0, v n z = v' n z⁻¹
  /-- The limit in the first chart. -/
  fst : IsJetLimit r v u P H
  /-- The limit in the chart at infinity. -/
  snd : IsJetLimit r⁻¹ v' u' P' H'

/-- The functions `e` and `κ` are the energy and curvature densities against the round area of
the jets in the two charts. -/
structure IsEnergyDensities (G : E → E →L[ℝ] E →L[ℝ] ℝ) (r : ℝ) (u u' : ℂ → E)
    (P P' : ℂ → ℂ →L[ℝ] E) (e κ : ℂ → ℝ) : Prop where
  /-- In the first chart. -/
  fst : ∀ᵐ z, z ∈ ball (0 : ℂ) r →
    e z = jetEnergy G z (u z) (P z) ∧ κ z = jetCurvature G (u z) (P z) / roundDensity z ^ 2
  /-- In the chart at infinity. -/
  snd : ∀ᵐ z, z ∉ ball (0 : ℂ) r → e z = jetEnergy G z⁻¹ (u' z⁻¹) (P' z⁻¹) ∧
    κ z = jetCurvature G (u' z⁻¹) (P' z⁻¹) / roundDensity z⁻¹ ^ 2

variable {r : ℝ} {v v' : ℕ → ℂ → E} {u u' : ℂ → E} {P P' : ℂ → ℂ →L[ℝ] E}
  {H H' : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E} {e κ : ℂ → ℝ}

/-- A weighted term that grows at most like `1 + |P|⁴ + |H|²` passes to the limit. -/
theorem IsJetLimit.tendsto_integral_weight (h : IsJetLimit r v u P H) (hG : IsMetricOn G univ)
    (hk : k ≤ 1) (hδ : 0 < δ) {Φ : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) → ℝ}
    (hΦ : Continuous Φ) (hb : ∀ K : Set E, IsCompact K → ∃ C, ∀ z ∈ ball (0 : ℂ) r, ∀ x ∈ K,
      ∀ p q, |Φ (z, x, p, q)| ≤ C * (1 + ‖p‖ ^ 4 + ‖q‖ ^ 2)) :
    IntegrableOn (fun z => (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) * Φ (z, u z, P z, H z))
        (ball (0 : ℂ) r) ∧
      Tendsto (fun n => ∫ z in ball (0 : ℂ) r,
          (jetEnergy G z (v n z) (fderiv ℝ (v n) z) + δ) ^ (k - 1) *
            Φ (z, v n z, fderiv ℝ (v n) z, fderiv ℝ (fderiv ℝ (v n)) z)) atTop
        (𝓝 (∫ z in ball (0 : ℂ) r,
          (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) * Φ (z, u z, P z, H z))) := by
  refine h.tendsto_integral (F := fun j => (jetEnergy G j.1 j.2.1 j.2.2.1 + δ) ^ (k - 1) * Φ j)
    ((continuous_iff_continuousAt.2 fun j =>
      continuousAt_jetWeight hG (mem_univ _) hδ _).mul hΦ) fun K hK => ?_
  obtain ⟨C, hC⟩ := hb K hK
  refine ⟨δ ^ (k - 1) * C, fun z hz x hx p q => ?_⟩
  rw [abs_mul, mul_assoc, abs_of_nonneg (Real.rpow_nonneg
    (add_nonneg (IsMetricOn.jetEnergy_nonneg hG z x p) hδ.le) _)]
  exact mul_le_mul (weight_le hG hk hδ z x p) (hC z hz x hx p q) (abs_nonneg _)
    (Real.rpow_nonneg hδ.le _)

/-- The weighted terms of the inequality at a limit are integrable on the disc, and the margin
and the sum of the tension and the defects pass to the limit. -/
theorem IsJetLimit.tendsto_bochner (h : IsJetLimit r v u P H) (hG : IsMetricOn G univ)
    (hk : k ≤ 1) (hδ : 0 < δ) :
    (IntegrableOn (fun z => bochnerMargin G k δ z (u z) (P z) (H z)) (ball (0 : ℂ) r) ∧
      Tendsto (fun n => ∫ z in ball (0 : ℂ) r,
          bochnerMargin G k δ z (v n z) (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z)) atTop
        (𝓝 (∫ z in ball (0 : ℂ) r, bochnerMargin G k δ z (u z) (P z) (H z)))) ∧
    (IntegrableOn (fun z => (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
        ((tensionSq G (u z) (P z) (H z) + defectSq G z (u z) (P z) (H z)) / roundDensity z))
        (ball (0 : ℂ) r) ∧
      Tendsto (fun n => ∫ z in ball (0 : ℂ) r,
          (jetEnergy G z (v n z) (fderiv ℝ (v n) z) + δ) ^ (k - 1) *
            ((tensionSq G (v n z) (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z) +
              defectSq G z (v n z) (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z)) /
                roundDensity z)) atTop
        (𝓝 (∫ z in ball (0 : ℂ) r, (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
          ((tensionSq G (u z) (P z) (H z) + defectSq G z (u z) (P z) (H z)) / roundDensity z)))) ∧
    IntegrableOn (fun z => (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
        (defectSq G z (u z) (P z) (H z) / roundDensity z)) (ball (0 : ℂ) r) ∧
    IntegrableOn (fun z => (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
        (roundDensity z * jetEnergy G z (u z) (P z))) (ball (0 : ℂ) r) ∧
    IntegrableOn (fun z => (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
        (jetCurvature G (u z) (P z) / roundDensity z)) (ball (0 : ℂ) r) := by
  have hρ : Continuous fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) => roundDensity j.1 :=
    continuous_roundDensity.comp continuous_fst
  have hne : ∀ j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E), roundDensity j.1 ≠ 0 :=
    fun j => (roundDensity_pos j.1).ne'
  have hT : Continuous fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      tensionSq G j.2.1 j.2.2.1 j.2.2.2 := continuous_iff_continuousAt.2 fun j =>
    (continuousAt_tensionSq_defectSq hG (mem_univ _)).1
  have hD : Continuous fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      defectSq G j.1 j.2.1 j.2.2.1 j.2.2.2 := continuous_iff_continuousAt.2 fun j =>
    (continuousAt_tensionSq_defectSq hG (mem_univ _)).2
  have he : Continuous fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      jetEnergy G j.1 j.2.1 j.2.2.1 := continuous_iff_continuousAt.2 fun j =>
    continuousAt_jetEnergy hG (mem_univ _)
  have hQ : Continuous fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      jetCurvature G j.2.1 j.2.2.1 := continuous_iff_continuousAt.2 fun j =>
    continuousAt_jetCurvature hG (mem_univ _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine h.tendsto_integral_weight hG hk hδ (Φ := fun j =>
      (k * defectSq G j.1 j.2.1 j.2.2.1 j.2.2.2 - tensionSq G j.2.1 j.2.2.1 j.2.2.2) /
        (2 * roundDensity j.1) + 2 * roundDensity j.1 * jetEnergy G j.1 j.2.1 j.2.2.1 -
        2 * jetCurvature G j.2.1 j.2.2.1 / roundDensity j.1)
      (((((hD.const_mul k).sub hT).div (hρ.const_mul 2) fun j =>
        mul_ne_zero two_ne_zero (hne j)).add ((hρ.const_mul 2).mul he)).sub
          ((hQ.const_mul 2).div hρ hne)) fun K hK => ?_
    obtain ⟨C, hC0, hC⟩ := exists_term_bound hG hK r
    refine ⟨(|k| + 5) * C, fun z hz x hx p q => ?_⟩
    obtain ⟨h1, h2, h3, h4, -⟩ := hC z hz x hx p q
    set t := tensionSq G x p q / roundDensity z
    set d := defectSq G z x p q / roundDensity z
    set w := roundDensity z * jetEnergy G z x p
    set c := jetCurvature G x p / roundDensity z
    rw [show (k * defectSq G z x p q - tensionSq G x p q) / (2 * roundDensity z) +
        2 * roundDensity z * jetEnergy G z x p - 2 * jetCurvature G x p / roundDensity z =
        k / 2 * d - t / 2 + 2 * w - 2 * c by simp only [t, d, w, c]; ring]
    set X := C * (1 + ‖p‖ ^ 4 + ‖q‖ ^ 2)
    have hkd : |k * d| ≤ |k| * X := by rw [abs_mul]; gcongr
    have hX : 0 ≤ X := (abs_nonneg _).trans h1
    rw [mul_assoc]
    change _ ≤ (|k| + 5) * X
    rw [abs_le] at hkd h1 h3 h4 ⊢
    constructor <;> nlinarith [abs_nonneg k, mul_nonneg (abs_nonneg k) hX]
  · refine h.tendsto_integral_weight hG hk hδ (Φ := fun j =>
      (tensionSq G j.2.1 j.2.2.1 j.2.2.2 + defectSq G j.1 j.2.1 j.2.2.1 j.2.2.2) /
        roundDensity j.1) ((hT.add hD).div hρ hne) fun K hK => ?_
    obtain ⟨C, hC0, hC⟩ := exists_term_bound hG hK r
    refine ⟨2 * C, fun z hz x hx p q => ?_⟩
    obtain ⟨h1, h2, -⟩ := hC z hz x hx p q
    rw [add_div]
    exact (abs_add_le _ _).trans (by linarith)
  · refine (h.tendsto_integral_weight hG hk hδ (Φ := fun j =>
      defectSq G j.1 j.2.1 j.2.2.1 j.2.2.2 / roundDensity j.1) (hD.div hρ hne) fun K hK => ?_).1
    obtain ⟨C, -, hC⟩ := exists_term_bound hG hK r
    exact ⟨C, fun z hz x hx p q => (hC z hz x hx p q).2.1⟩
  · refine (h.tendsto_integral_weight hG hk hδ (Φ := fun j =>
      roundDensity j.1 * jetEnergy G j.1 j.2.1 j.2.2.1) (hρ.mul he) fun K hK => ?_).1
    obtain ⟨C, -, hC⟩ := exists_term_bound hG hK r
    exact ⟨C, fun z hz x hx p q => (hC z hz x hx p q).2.2.1⟩
  · refine (h.tendsto_integral_weight hG hk hδ (Φ := fun j =>
      jetCurvature G j.2.1 j.2.2.1 / roundDensity j.1) (hQ.div hρ hne) fun K hK => ?_).1
    obtain ⟨C, -, hC⟩ := exists_term_bound hG hK r
    exact ⟨C, fun z hz x hx p q => (hC z hz x hx p q).2.2.2.1⟩

/-- The integral of the margin of the limit is not positive. -/
theorem IsSphereJetLimit.integral_margin_nonpos (h : IsSphereJetLimit r v v' u u' P P' H H')
    (hG : IsMetricOn G univ) (hk : k ≤ 1) (hδ : 0 < δ) :
    (∫ z in ball (0 : ℂ) r, bochnerMargin G k δ z (u z) (P z) (H z)) +
      ∫ z in ball (0 : ℂ) r⁻¹, bochnerMargin G k δ z (u' z) (P' z) (H' z) ≤ 0 := by
  refine le_of_tendsto ((h.fst.tendsto_bochner hG hk hδ).1.2.add
    (h.snd.tendsto_bochner hG hk hδ).1.2) (Eventually.of_forall fun n => ?_)
  obtain ⟨hi, hle⟩ := integral_bochnerMargin_nonpos hG (h.fst.contDiff n) (h.snd.contDiff n)
    (h.eq_inv n) (k := k) hk hδ
  have hc : Continuous fun z =>
      bochnerMargin G k δ z (v' n z) (fderiv ℝ (v' n) z) (fderiv ℝ (fderiv ℝ (v' n)) z) :=
    continuous_iff_continuousAt.2 fun z => (continuousAt_bochnerMargin hG
      (j₀ := (z, v' n z, fderiv ℝ (v' n) z, fderiv ℝ (fderiv ℝ (v' n)) z)) (mem_univ _) hδ).comp
        (f := fun x => (x, v' n x, fderiv ℝ (v' n) x, fderiv ℝ (fderiv ℝ (v' n)) x))
        (continuous_jet (h.snd.contDiff n)).continuousAt
  rw [← (integral_eq_add_of_inv h.pos hi.integrableOn
    ((hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r⁻¹)).mono_set
      ball_subset_closedBall) ?_).2]
  · exact hle
  · filter_upwards [ae_ne_zero] with z hz _
    exact margin_inv hG (h.snd.contDiff n) (h.eq_inv n) hz

omit [FiniteDimensional ℝ E] in
/-- Integrals of weighted densities of the sphere split between the two charts. -/
theorem IsEnergyDensities.integral_eq_add (he : IsEnergyDensities G r u u' P P' e κ) (hr : 0 < r)
    {Φ : ℝ → ℝ → ℝ}
    (h1 : IntegrableOn (fun z => roundDensity z * Φ (jetEnergy G z (u z) (P z))
      (jetCurvature G (u z) (P z) / roundDensity z ^ 2)) (ball (0 : ℂ) r))
    (h2 : IntegrableOn (fun z => roundDensity z * Φ (jetEnergy G z (u' z) (P' z))
      (jetCurvature G (u' z) (P' z) / roundDensity z ^ 2)) (ball (0 : ℂ) r⁻¹)) :
    Integrable (fun z => roundDensity z * Φ (e z) (κ z)) ∧
      ∫ z, roundDensity z * Φ (e z) (κ z) =
        (∫ z in ball (0 : ℂ) r, roundDensity z * Φ (jetEnergy G z (u z) (P z))
          (jetCurvature G (u z) (P z) / roundDensity z ^ 2)) +
        ∫ z in ball (0 : ℂ) r⁻¹, roundDensity z * Φ (jetEnergy G z (u' z) (P' z))
          (jetCurvature G (u' z) (P' z) / roundDensity z ^ 2) := by
  have heq : (fun z => roundDensity z * Φ (e z) (κ z)) =ᵐ[volume.restrict (ball (0 : ℂ) r)]
      fun z => roundDensity z * Φ (jetEnergy G z (u z) (P z))
        (jetCurvature G (u z) (P z) / roundDensity z ^ 2) := by
    filter_upwards [ae_restrict_of_ae he.fst, ae_restrict_mem measurableSet_ball] with z hz hzr
    rw [(hz hzr).1, (hz hzr).2]
  rw [← integral_congr_ae heq]
  refine integral_eq_add_of_inv hr (Integrable.congr h1 heq.symm) h2 ?_
  filter_upwards [he.snd] with z hz hzr
  rw [(hz hzr).1, (hz hzr).2, mul_div_cancel_left₀ _ (roundDensity_pos z).ne',
    mul_div_cancel_left₀ _ (roundDensity_pos z⁻¹).ne']

/-- **The Bochner inequality at the limit.** -/
theorem IsSphereJetLimit.integral_defect_le (h : IsSphereJetLimit r v v' u u' P P' H H')
    (hG : IsMetricOn G univ) (he : IsEnergyDensities G r u u' P P' e κ) (hk : k ≤ 1)
    (hεk : 8 * ε ^ 2 ≤ k) (hδ : 0 < δ)
    (hτ : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r),
      tensionSq G (u z) (P z) (H z) ≤ 4 * ε ^ 2 * defectSq G z (u z) (P z) (H z))
    (hτ' : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r⁻¹),
      tensionSq G (u' z) (P' z) (H' z) ≤ 4 * ε ^ 2 * defectSq G z (u' z) (P' z) (H' z)) :
    Integrable (fun z => roundDensity z * ((e z + δ) ^ (k - 1) * e z)) ∧
    Integrable (fun z => roundDensity z * ((e z + δ) ^ (k - 1) * κ z)) ∧
    k / 4 * ((∫ z in ball (0 : ℂ) r, (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
          (defectSq G z (u z) (P z) (H z) / roundDensity z)) +
        ∫ z in ball (0 : ℂ) r⁻¹, (jetEnergy G z (u' z) (P' z) + δ) ^ (k - 1) *
          (defectSq G z (u' z) (P' z) (H' z) / roundDensity z)) +
        2 * ∫ z, roundDensity z * ((e z + δ) ^ (k - 1) * e z) ≤
      2 * ∫ z, roundDensity z * ((e z + δ) ^ (k - 1) * κ z) := by
  have hhalf : ∀ {r : ℝ} {v : ℕ → ℂ → E} {u : ℂ → E} {P : ℂ → ℂ →L[ℝ] E}
      {H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E}, IsJetLimit r v u P H →
      (∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r),
        tensionSq G (u z) (P z) (H z) ≤ 4 * ε ^ 2 * defectSq G z (u z) (P z) (H z)) →
      IntegrableOn (fun z => roundDensity z * ((jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
        jetEnergy G z (u z) (P z))) (ball (0 : ℂ) r) ∧
      IntegrableOn (fun z => roundDensity z * ((jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
        (jetCurvature G (u z) (P z) / roundDensity z ^ 2))) (ball (0 : ℂ) r) ∧
      k / 4 * (∫ z in ball (0 : ℂ) r, (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
          (defectSq G z (u z) (P z) (H z) / roundDensity z)) +
        2 * (∫ z in ball (0 : ℂ) r, roundDensity z *
          ((jetEnergy G z (u z) (P z) + δ) ^ (k - 1) * jetEnergy G z (u z) (P z))) -
        2 * (∫ z in ball (0 : ℂ) r, roundDensity z * ((jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
          (jetCurvature G (u z) (P z) / roundDensity z ^ 2))) ≤
        ∫ z in ball (0 : ℂ) r, bochnerMargin G k δ z (u z) (P z) (H z) := by
    intro r v u P H h hτ
    obtain ⟨⟨hM, -⟩, -, hD, hE, hQ⟩ := h.tendsto_bochner hG hk hδ
    have e1 : (fun z => roundDensity z * ((jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
        jetEnergy G z (u z) (P z))) = fun z => (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
        (roundDensity z * jetEnergy G z (u z) (P z)) := by ext z; ring
    have e2 : (fun z => roundDensity z * ((jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
        (jetCurvature G (u z) (P z) / roundDensity z ^ 2))) = fun z =>
        (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
          (jetCurvature G (u z) (P z) / roundDensity z) := by
      ext z
      have := (roundDensity_pos z).ne'
      field_simp
    simp only [e1, e2]
    refine ⟨hE, hQ, ?_⟩
    rw [← integral_const_mul, ← integral_const_mul 2, ← integral_const_mul 2,
      ← integral_add (hD.const_mul (k / 4)) (hE.const_mul 2),
      ← integral_sub ((hD.const_mul (k / 4)).fun_add (hE.const_mul 2)) (hQ.const_mul 2)]
    refine integral_mono_ae (((hD.const_mul (k / 4)).fun_add (hE.const_mul 2)).sub
      (hQ.const_mul 2)) hM ?_
    filter_upwards [hτ] with z hz
    refine le_trans (le_of_eq ?_) (le_bochnerMargin (ε := ε) (fun w => ?_) hδ.le hεk hz)
    · field_simp
    · rcases eq_or_ne w 0 with rfl | hw
      · simp
      · exact (hG.pos _ (mem_univ (u z)) w hw).le
  obtain ⟨hE, hQ, hle⟩ := hhalf h.fst hτ
  obtain ⟨hE', hQ', hle'⟩ := hhalf h.snd hτ'
  obtain ⟨iE, eE⟩ := he.integral_eq_add h.pos (Φ := fun a _ => (a + δ) ^ (k - 1) * a) hE hE'
  obtain ⟨iQ, eQ⟩ := he.integral_eq_add h.pos (Φ := fun a b => (a + δ) ^ (k - 1) * b) hQ hQ'
  refine ⟨iE, iQ, ?_⟩
  rw [eE, eQ]
  linarith [h.integral_margin_nonpos hG hk hδ]

/-- Where the curvature density is bounded by the square of the energy density, the right side of
the inequality is bounded by the perturbed energy, whatever `δ` is. -/
theorem IsSphereJetLimit.integral_defect_le_mul_energy
    (h : IsSphereJetLimit r v v' u u' P P' H H') (hG : IsMetricOn G univ)
    (he : IsEnergyDensities G r u u' P P' e κ) (hk : k ≤ 1) (hk0 : 0 ≤ k) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {K : ℝ} (hK : 0 ≤ K) (hκ : ∀ᵐ z, |κ z| ≤ K * e z ^ 2)
    (hκi : Integrable fun z => roundDensity z * ((e z + δ) ^ (k - 1) * κ z)) :
    Integrable (fun z => roundDensity z * (1 + 2 * e z) ^ (1 + k)) ∧
      ∫ z, roundDensity z * ((e z + δ) ^ (k - 1) * κ z) ≤
        K * ∫ z, roundDensity z * (1 + 2 * e z) ^ (1 + k) := by
  have hhalf : ∀ {r : ℝ} {v : ℕ → ℂ → E} {u : ℂ → E} {P : ℂ → ℂ →L[ℝ] E}
      {H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E}, IsJetLimit r v u P H →
      IntegrableOn (fun z => roundDensity z * (1 + 2 * jetEnergy G z (u z) (P z)) ^ (1 + k))
        (ball (0 : ℂ) r) := by
    intro r v u P H h
    refine (h.tendsto_integral (F := fun j =>
        roundDensity j.1 * (1 + 2 * jetEnergy G j.1 j.2.1 j.2.2.1) ^ (1 + k))
      (continuous_iff_continuousAt.2 fun j => ?_) fun S hS => ?_).1
    · exact (continuous_roundDensity.continuousAt.comp continuousAt_fst).mul
        ((continuousAt_const.add ((continuousAt_jetEnergy hG (mem_univ _)).const_mul 2)).rpow_const
          (Or.inr (by linarith)))
    · obtain ⟨C, -, hC⟩ := exists_term_bound hG hS r
      refine ⟨C, fun z hz x hx p q => ?_⟩
      have he0 := IsMetricOn.jetEnergy_nonneg hG z x p
      rw [abs_of_nonneg (mul_nonneg (roundDensity_pos z).le
        (Real.rpow_nonneg (by linarith) _))]
      refine (mul_le_mul_of_nonneg_left ?_ (roundDensity_pos z).le).trans (hC z hz x hx p q).2.2.2.2
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  obtain ⟨hi, -⟩ := he.integral_eq_add h.pos (Φ := fun a _ => (1 + 2 * a) ^ (1 + k))
    (hhalf h.fst) (hhalf h.snd)
  refine ⟨hi, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae hκi (hi.const_mul K) ?_
  filter_upwards [hκ, he.fst, he.snd] with z hz h1 h2
  have he0 : 0 ≤ e z := by
    by_cases hzr : z ∈ ball (0 : ℂ) r
    · rw [(h1 hzr).1]; exact IsMetricOn.jetEnergy_nonneg hG _ _ _
    · rw [(h2 hzr).1]; exact IsMetricOn.jetEnergy_nonneg hG _ _ _
  have hq : 0 < e z + δ := by linarith
  calc roundDensity z * ((e z + δ) ^ (k - 1) * κ z)
      ≤ roundDensity z * ((e z + δ) ^ (k - 1) * (K * ((e z + δ) * (1 + 2 * e z)))) := by
        gcongr
        · exact (roundDensity_pos z).le
        · refine (le_abs_self _).trans (hz.trans ?_)
          gcongr
          nlinarith
    _ = K * (roundDensity z * ((e z + δ) ^ k * (1 + 2 * e z))) := by
        rw [Real.rpow_sub_one hq.ne']
        field_simp
    _ ≤ K * (roundDensity z * (1 + 2 * e z) ^ (1 + k)) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm (1 + 2 * e z)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hq.le (by linarith) hk0) (by linarith)) (roundDensity_pos z).le) hK

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The length of a real linear form of the plane is at most that of its values on `1` and `I`. -/
theorem norm_sq_le_apply_sq (L : ℂ →L[ℝ] ℝ) : ‖L‖ ^ 2 ≤ L 1 ^ 2 + L I ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound L
    (Real.sqrt_nonneg (L 1 ^ 2 + L I ^ 2)) fun w => ?_) 2).trans_eq (Real.sq_sqrt (by positivity))
  rw [show w = w.re • (1 : ℂ) + w.im • I by simp, map_add, map_smul, map_smul,
    ← show w = w.re • (1 : ℂ) + w.im • I by simp, Real.norm_eq_abs, smul_eq_mul, smul_eq_mul,
    show ‖w‖ = √(w.re ^ 2 + w.im ^ 2) by rw [Complex.norm_def, normSq_apply]; ring_nf,
    ← Real.sqrt_mul (by positivity)]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (w.re * L I - w.im * L 1)])

/-- The derivative of the power of the energy density of a smooth map is bounded by the tension
and the defects. -/
theorem sq_norm_fderiv_rpow_le (hG : IsMetricOn G univ) (hδ : 0 < δ) {w : ℂ → E}
    (hw : ContDiff ℝ ∞ w) (z : ℂ) :
    ‖fderiv ℝ (fun y => (roundEnergyDensity G w y + δ) ^ (k / 2)) z‖ ^ 2 ≤
      k ^ 2 / 4 * ((jetEnergy G z (w z) (fderiv ℝ w z) + δ) ^ (k - 1) *
        ((tensionSq G (w z) (fderiv ℝ w z) (fderiv ℝ (fderiv ℝ w) z) +
          defectSq G z (w z) (fderiv ℝ w z) (fderiv ℝ (fderiv ℝ w) z)) / roundDensity z)) := by
  obtain ⟨L, hL, hLr⟩ := hasFDerivAt_roundEnergyDensity hG (mem_univ (w z)) hw.contDiffAt
  have hp : ∀ a, 0 ≤ G (w z) a a := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (hG.pos _ (mem_univ _) a ha).le
  have hE : 0 ≤ jetEnergy G z (w z) (fderiv ℝ w z) := jetEnergy_nonneg hp
  have hg := gradSq_jetEnergy_le (z := z) (P := fderiv ℝ w z) hG.symm hp
    (H := fderiv ℝ (fderiv ℝ w) z) fun a b => ((hw.of_le (m := 2)
      (WithTop.coe_le_coe.2 le_top)).contDiffAt.isSymmSndFDerivAt (by simp)).eq a b
  have hq : 0 < jetEnergy G z (w z) (fderiv ℝ w z) + δ := by linarith
  have hd := (hL.add_const δ).rpow_const (p := k / 2) (Or.inl (by rw [← jetEnergy_eq]; exact hq.ne'))
  rw [hd.fderiv]
  refine (norm_sq_le_apply_sq _).trans ?_
  simp only [smul_apply, smul_eq_mul, hLr, ← jetEnergy_eq, mul_pow, ← mul_add]
  set q := jetEnergy G z (w z) (fderiv ℝ w z) + δ with hqdef
  rw [div_pow, ← Real.rpow_natCast (q ^ (k / 2 - 1)), ← Real.rpow_mul hq.le,
    show (k / 2 - 1) * ((2 : ℕ) : ℝ) = k - 1 - 1 by push_cast; ring,
    Real.rpow_sub_one hq.ne' (k - 1), show (2 : ℝ) ^ 2 = 4 by norm_num]
  have hT : 0 ≤ tensionSq G (w z) (fderiv ℝ w z) (fderiv ℝ (fderiv ℝ w) z) +
      defectSq G z (w z) (fderiv ℝ w z) (fderiv ℝ (fderiv ℝ w) z) :=
    add_nonneg (hp _) (add_nonneg (hp _) (hp _))
  calc k ^ 2 / 4 * (q ^ (k - 1) / q) * jetGradSq G z (w z) (fderiv ℝ w z)
        (fderiv ℝ (fderiv ℝ w) z)
      ≤ k ^ 2 / 4 * (q ^ (k - 1) / q) * (q * ((tensionSq G (w z) (fderiv ℝ w z)
          (fderiv ℝ (fderiv ℝ w) z) + defectSq G z (w z) (fderiv ℝ w z)
            (fderiv ℝ (fderiv ℝ w) z)) / roundDensity z)) := by
        refine mul_le_mul_of_nonneg_left (hg.trans ?_) (by positivity)
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hT (roundDensity_pos z).le)
        rw [hqdef]; linarith
    _ = _ := by field_simp

omit [FiniteDimensional ℝ E] in
/-- The power of the energy density is continuously differentiable. -/
theorem contDiff_rpow_roundEnergyDensity (hG : IsMetricOn G univ) (hδ : 0 < δ) {w : ℂ → E}
    (hw : ContDiff ℝ ∞ w) (s : ℝ) :
    ContDiff ℝ 1 fun y => (roundEnergyDensity G w y + δ) ^ s := by
  have hG1 : ContDiff ℝ 1 G := contDiff_iff_contDiffAt.2 fun x =>
    (hG.contDiffAt (mem_univ x)).of_le (WithTop.coe_le_coe.2 le_top)
  refine ((contDiff_roundEnergyDensity hG1 (hw.of_le (WithTop.coe_le_coe.2 le_top))).add
    contDiff_const).rpow_const_of_ne fun y => ?_
  exact (add_pos_of_nonneg_of_pos (IsMetricOn.jetEnergy_nonneg hG y (w y) (fderiv ℝ w y)) hδ).ne'

/-- The tension and the defects of a smooth map of the sphere, weighted, in the two charts. -/
theorem weight_tension_add_defect_inv (hG : IsMetricOn G univ) {f f' : ℂ → E}
    (hf' : ContDiff ℝ ∞ f') (hff : ∀ z ≠ 0, f z = f' z⁻¹) {z : ℂ} (hz : z ≠ 0) :
    (jetEnergy G z (f z) (fderiv ℝ f z) + δ) ^ (k - 1) *
        ((tensionSq G (f z) (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z) +
          defectSq G z (f z) (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z)) / roundDensity z) /
        roundDensity z =
      (jetEnergy G z⁻¹ (f' z⁻¹) (fderiv ℝ f' z⁻¹) + δ) ^ (k - 1) *
        ((tensionSq G (f' z⁻¹) (fderiv ℝ f' z⁻¹) (fderiv ℝ (fderiv ℝ f') z⁻¹) +
          defectSq G z⁻¹ (f' z⁻¹) (fderiv ℝ f' z⁻¹) (fderiv ℝ (fderiv ℝ f') z⁻¹)) /
            roundDensity z⁻¹) / roundDensity z⁻¹ := by
  have hw : z⁻¹ ≠ 0 := inv_ne_zero hz
  have hv2 : ContDiff ℝ 2 f' := hf'.of_le (WithTop.coe_le_coe.2 le_top)
  have hH : ∀ a b, fderiv ℝ (fderiv ℝ f') z⁻¹ a b = fderiv ℝ (fderiv ℝ f') z⁻¹ b a := fun a b =>
    (hv2.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b
  have hJ := isJetInverse_of_eq hv2 hff hw
  have e1 := jetEnergy_inv (G := G) (x := f' z⁻¹) (hG.symm _) hw hJ.first
  have e2 := tensionSq_inv (x := f' z⁻¹) hG.symm hH hJ
  have e3 := defectSq_inv (x := f' z⁻¹) hG.symm hH hw hJ
  have hr := roundDensity_inv_sq hw
  rw [inv_inv] at e1 e2 e3 hr
  have hn : normSq (-z⁻¹ ^ 2) ≠ 0 := (normSq_pos.2 (by simpa using hz)).ne'
  have := (roundDensity_pos z⁻¹).ne'
  simp only [hff z hz, e1, e2, e3, hr]
  generalize normSq (-z⁻¹ ^ 2) = N at hn ⊢
  field_simp

/-- The Dirichlet integral of the power of the energy density of a smooth map of the sphere is
bounded by the integrals of the tension and the defects in the two charts. -/
theorem IsSphereJetLimit.lintegral_sq_fderiv_rpow_le
    (h : IsSphereJetLimit r v v' u u' P P' H H') (hG : IsMetricOn G univ) (hδ : 0 < δ) (n : ℕ) :
    ∫⁻ z, ‖fderiv ℝ (fun y => (roundEnergyDensity G (v n) y + δ) ^ (k / 2)) z‖ₑ ^ 2 ≤
      ENNReal.ofReal (k ^ 2 / 4 * ((∫ z in ball (0 : ℂ) r,
          (jetEnergy G z (v n z) (fderiv ℝ (v n) z) + δ) ^ (k - 1) *
          ((tensionSq G (v n z) (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z) +
            defectSq G z (v n z) (fderiv ℝ (v n) z) (fderiv ℝ (fderiv ℝ (v n)) z)) /
              roundDensity z)) +
        ∫ z in ball (0 : ℂ) r⁻¹, (jetEnergy G z (v' n z) (fderiv ℝ (v' n) z) + δ) ^ (k - 1) *
          ((tensionSq G (v' n z) (fderiv ℝ (v' n) z) (fderiv ℝ (fderiv ℝ (v' n)) z) +
            defectSq G z (v' n z) (fderiv ℝ (v' n) z) (fderiv ℝ (fderiv ℝ (v' n)) z)) /
              roundDensity z))) := by
  have hF : Continuous fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
      (jetEnergy G j.1 j.2.1 j.2.2.1 + δ) ^ (k - 1) *
      ((tensionSq G j.2.1 j.2.2.1 j.2.2.2 + defectSq G j.1 j.2.1 j.2.2.1 j.2.2.2) /
        roundDensity j.1) := continuous_iff_continuousAt.2 fun j =>
    (continuousAt_jetWeight hG (mem_univ _) hδ _).mul
      (((continuousAt_tensionSq_defectSq hG (mem_univ _)).1.add
        (continuousAt_tensionSq_defectSq hG (mem_univ _)).2).div
          (continuous_roundDensity.continuousAt.comp continuousAt_fst) (roundDensity_pos _).ne')
  have hb : ∀ (f : ℂ → E) (R : ℝ), ContDiff ℝ ∞ f → IntegrableOn (fun z =>
      (jetEnergy G z (f z) (fderiv ℝ f z) + δ) ^ (k - 1) *
      ((tensionSq G (f z) (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z) +
        defectSq G z (f z) (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z)) / roundDensity z))
      (ball (0 : ℂ) R) := fun f R hf =>
    ((hF.comp (continuous_jet hf)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  obtain ⟨hFi, hFs⟩ := integral_eq_add_of_inv h.pos (hb _ r (h.fst.contDiff n))
    (hb _ r⁻¹ (h.snd.contDiff n)) (by
      filter_upwards [ae_ne_zero] with z hz _
      exact weight_tension_add_defect_inv hG (h.snd.contDiff _) (h.eq_inv _) hz)
  have hsq := fun z => sq_norm_fderiv_rpow_le (k := k) hG hδ (h.fst.contDiff n) z
  refine (lintegral_mono fun z => ?_).trans (le_of_eq ((ofReal_integral_eq_lintegral_ofReal
    (hFi.const_mul (k ^ 2 / 4)) (.of_forall fun z => le_trans (sq_nonneg _) (hsq z))).symm.trans
      (by rw [integral_const_mul, hFs])))
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hsq z)

/-- Along a subsequence the powers of the energy densities tend almost everywhere to that of the
limit. -/
theorem IsSphereJetLimit.exists_subseq_tendsto_rpow
    (h : IsSphereJetLimit r v v' u u' P P' H H') (hG : IsMetricOn G univ)
    (he : IsEnergyDensities G r u u' P P' e κ) (hδ : 0 < δ) (N : ℕ) (s : ℝ) :
    ∃ m : ℕ → ℕ, (∀ n, N ≤ m n) ∧ ∀ᵐ z, Tendsto
      (fun n => (roundEnergyDensity G (v (m n)) z + δ) ^ s) atTop (𝓝 ((e z + δ) ^ s)) := by
  obtain ⟨φ, hφ, hP⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun n => ((h.fst.contDiff (n + N)).continuous_fderiv (by simp)).aestronglyMeasurable)
    h.fst.memLp_fst.aestronglyMeasurable
    (h.fst.tendsto_fst.comp (tendsto_add_atTop_nat N))).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hP'⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun n => ((h.snd.contDiff (φ n + N)).continuous_fderiv (by simp)).aestronglyMeasurable)
    h.snd.memLp_fst.aestronglyMeasurable
    (h.snd.tendsto_fst.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop))
    ).exists_seq_tendsto_ae
  set m := fun n => φ (ψ n) + N
  have hm : Tendsto m atTop atTop :=
    (tendsto_add_atTop_nat N).comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  refine ⟨m, fun n => Nat.le_add_left N _, ?_⟩
  have h1 : ∀ᵐ z, z ∈ ball (0 : ℂ) r →
      Tendsto (fun n => v (m n) z) atTop (𝓝 (u z)) ∧
        Tendsto (fun n => fderiv ℝ (v (m n)) z) atTop (𝓝 (P z)) := by
    rw [← ae_restrict_iff' measurableSet_ball]
    filter_upwards [h.fst.ae_tendsto, hP] with z ha hb
    exact ⟨ha.comp hm, hb.comp hψ.tendsto_atTop⟩
  have h2 : ∀ᵐ z, z ∈ ball (0 : ℂ) r⁻¹ →
      Tendsto (fun n => v' (m n) z) atTop (𝓝 (u' z)) ∧
        Tendsto (fun n => fderiv ℝ (v' (m n)) z) atTop (𝓝 (P' z)) := by
    rw [← ae_restrict_iff' measurableSet_ball]
    filter_upwards [h.snd.ae_tendsto, hP'] with z ha hb
    exact ⟨ha.comp hm, hb⟩
  have hlim : ∀ {w : ℂ} {x : E} {L : ℂ →L[ℝ] E} {y : ℕ → E} {M : ℕ → ℂ →L[ℝ] E},
      Tendsto y atTop (𝓝 x) → Tendsto M atTop (𝓝 L) →
      Tendsto (fun n => (jetEnergy G w (y n) (M n) + δ) ^ s) atTop
        (𝓝 ((jetEnergy G w x L + δ) ^ s)) := by
    intro w x L y M hy hM
    have hj : Tendsto (fun n => ((w, y n, M n, 0) :
        ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E))) atTop (𝓝 (w, x, L, 0)) :=
      tendsto_const_nhds.prodMk_nhds (hy.prodMk_nhds (hM.prodMk_nhds tendsto_const_nhds))
    have hc : ContinuousAt (fun j : ℂ × E × (ℂ →L[ℝ] E) × (ℂ →L[ℝ] ℂ →L[ℝ] E) =>
        (jetEnergy G j.1 j.2.1 j.2.2.1 + δ) ^ s) (w, x, L, 0) :=
      continuousAt_jetWeight hG (mem_univ _) hδ s
    have hcomp := hc.tendsto.comp hj
    simpa only [Function.comp_def] using hcomp
  filter_upwards [h1, ae_comp_inv h2, ae_inv_mem_ball h.pos, he.fst, he.snd, ae_ne_zero] with
    z hz1 hz2 hzi hz3 hz4 hz0
  by_cases hz : z ∈ ball (0 : ℂ) r
  · rw [(hz3 hz).1]
    refine (hlim (w := z) (hz1 hz).1 (hz1 hz).2).congr fun n => ?_
    rw [← jetEnergy_eq]
  · rw [(hz4 hz).1]
    refine (hlim (w := z⁻¹) (hz2 (hzi hz)).1 (hz2 (hzi hz)).2).congr fun n => ?_
    have hw : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have hJ := isJetInverse_of_eq ((h.snd.contDiff (m n)).of_le (WithTop.coe_le_coe.2 le_top))
      (h.eq_inv (m n)) hw
    have e1 := jetEnergy_inv (G := G) (x := v' (m n) z⁻¹) (hG.symm _) hw hJ.first
    rw [inv_inv] at e1
    rw [← jetEnergy_eq, h.eq_inv (m n) z hz0, e1]

/-- With the tension small against the defects, the integral of the two is at most `3 / 2` times
that of the defects. -/
theorem IsJetLimit.integral_tension_add_defect_le (h : IsJetLimit r v u P H)
    (hG : IsMetricOn G univ) (hk : k ≤ 1) (hεk : 8 * ε ^ 2 ≤ k) (hδ : 0 < δ)
    (hτ : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r),
      tensionSq G (u z) (P z) (H z) ≤ 4 * ε ^ 2 * defectSq G z (u z) (P z) (H z)) :
    (∫ z in ball (0 : ℂ) r, (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
        ((tensionSq G (u z) (P z) (H z) + defectSq G z (u z) (P z) (H z)) / roundDensity z)) ≤
      3 / 2 * ∫ z in ball (0 : ℂ) r, (jetEnergy G z (u z) (P z) + δ) ^ (k - 1) *
        (defectSq G z (u z) (P z) (H z) / roundDensity z) := by
  obtain ⟨-, ⟨hTD, -⟩, hD, -, -⟩ := h.tendsto_bochner hG hk hδ
  rw [← integral_const_mul]
  refine integral_mono_ae hTD (hD.const_mul _) ?_
  filter_upwards [hτ] with z hz
  have hd : 0 ≤ defectSq G z (u z) (P z) (H z) := by
    have hp : ∀ w, 0 ≤ G (u z) w w := fun w => by
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · exact (hG.pos _ (mem_univ (u z)) w hw).le
    exact add_nonneg (hp _) (hp _)
  rw [mul_left_comm (3 / 2 : ℝ), mul_div_assoc' (3 / 2 : ℝ)]
  gcongr
  · exact Real.rpow_nonneg (add_nonneg (IsMetricOn.jetEnergy_nonneg hG _ _ _) hδ.le) _
  · exact (roundDensity_pos z).le
  · nlinarith [mul_le_mul_of_nonneg_right (hεk.trans hk) hd]

/-- **Approximation with small Dirichlet integral.**  The power `(e + δ) ^ (k / 2)` of the energy
density of the limit is the limit almost everywhere of functions of the sphere whose Dirichlet
integrals are at most `k` times a bound that does not depend on `δ`. -/
theorem IsSphereJetLimit.exists_approx_rpow (h : IsSphereJetLimit r v v' u u' P P' H H')
    (hG : IsMetricOn G univ) (he : IsEnergyDensities G r u u' P P' e κ) (hk : k ≤ 1) (hk0 : 0 < k)
    (hεk : 8 * ε ^ 2 ≤ k) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hτ : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r),
      tensionSq G (u z) (P z) (H z) ≤ 4 * ε ^ 2 * defectSq G z (u z) (P z) (H z))
    (hτ' : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) r⁻¹),
      tensionSq G (u' z) (P' z) (H' z) ≤ 4 * ε ^ 2 * defectSq G z (u' z) (P' z) (H' z))
    {K : ℝ} (hK : 0 ≤ K) (hκ : ∀ᵐ z, |κ z| ≤ K * e z ^ 2) :
    ∃ f g : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ 1 (f n) ∧ ContDiff ℝ 1 (g n) ∧
        (∀ z ≠ 0, g n z = f n z⁻¹) ∧ ∫⁻ z, ‖fderiv ℝ (f n) z‖ₑ ^ 2 ≤ ENNReal.ofReal
          (k * (3 * K * (∫ z, roundDensity z * (1 + 2 * e z) ^ (1 + k)) + 1))) ∧
      ∀ᵐ z, Tendsto (fun n => f n z) atTop (𝓝 ((e z + δ) ^ (k / 2))) := by
  obtain ⟨-, iQ, hle⟩ := h.integral_defect_le hG he hk hεk hδ hτ hτ'
  obtain ⟨-, hQle⟩ := h.integral_defect_le_mul_energy hG he hk hk0.le hδ hδ1 hK hκ iQ
  have hE0 : 0 ≤ ∫ z, roundDensity z * ((e z + δ) ^ (k - 1) * e z) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [he.fst, he.snd] with z h1 h2
    have he0 : 0 ≤ e z := by
      by_cases hz : z ∈ ball (0 : ℂ) r
      · rw [(h1 hz).1]; exact IsMetricOn.jetEnergy_nonneg hG _ _ _
      · rw [(h2 hz).1]; exact IsMetricOn.jetEnergy_nonneg hG _ _ _
    have := roundDensity_pos z
    positivity
  have hlim := ((h.fst.tendsto_bochner hG hk hδ).2.1.2.add
    (h.snd.tendsto_bochner hG hk hδ).2.1.2).const_mul (k ^ 2 / 4)
  have h1 := h.fst.integral_tension_add_defect_le hG hk hεk hδ hτ
  have h2 := h.snd.integral_tension_add_defect_le hG hk hεk hδ hτ'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_le_nhds
    (b := k * (3 * K * (∫ z, roundDensity z * (1 + 2 * e z) ^ (1 + k)) + 1)) (by
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg k),
        mul_le_mul_of_nonneg_left hle hk0.le, mul_le_mul_of_nonneg_left hQle hk0.le,
        mul_nonneg hk0.le hE0])))
  obtain ⟨m, hm, hae⟩ := h.exists_subseq_tendsto_rpow hG he hδ N (k / 2)
  refine ⟨fun n y => (roundEnergyDensity G (v (m n)) y + δ) ^ (k / 2),
    fun n y => (roundEnergyDensity G (v' (m n)) y + δ) ^ (k / 2), fun n =>
    ⟨contDiff_rpow_roundEnergyDensity hG hδ (h.fst.contDiff _) _,
      contDiff_rpow_roundEnergyDensity hG hδ (h.snd.contDiff _) _, fun z hz => ?_,
      (h.lintegral_sq_fderiv_rpow_le hG hδ (m n)).trans
        (ENNReal.ofReal_le_ofReal (hN (m n) (hm n)))⟩, hae⟩
  have hJ := isJetInverse_of_eq ((h.snd.contDiff (m n)).of_le (WithTop.coe_le_coe.2 le_top))
    (h.eq_inv (m n)) hz
  have e1 := jetEnergy_inv (G := G) (x := v' (m n) z) (hG.symm _) hz hJ.first
  simp only [← jetEnergy_eq, h.eq_inv (m n) z⁻¹ (inv_ne_zero hz), inv_inv, e1]

end Riemannian.Width

end
