/-
The energy of solutions whose zeros tend to a flat ray, at the first scale.
-/
import Canon.Lemmas.MeasurableRiemannMapping.UniformTransform
import Canon.Lemmas.SeibergWitten.FlatRay.AwayFromRay
import Canon.Lemmas.SeibergWitten.FlatRay.Distances
import Canon.Lemmas.SeibergWitten.FlatRay.FirstScaleCurvature
import Canon.Lemmas.SeibergWitten.FlatRay.NearRaySolution
import Canon.Lemmas.SeibergWitten.FlatRay.Stokes

/-!
# The energy at the first scale

For a fixed field the energy of the solutions near a flat ray is bounded by a number that depends on
the field. But if the zeros of a solution are near enough to the ray at all times, then there is a
bound that does not depend on the field. This follows from Stokes' theorem with cut-off functions
that are long in the time: the flux through the fibres is bounded as the phase winds once round the
ray, and where the cut-off functions change along the ray the field is not small, so that the energy
near the ray enters only with a small factor.

## Main result

* `SeibergWitten.FlatRay.exists_integral_le_of_isNearRay`: **the energy** at the first scale.
-/

open Complex EmbeddedContact MeasureTheory Metric Set SeibergWitten.MovingField
open SeibergWitten.ZeroLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- The energy and the curvature at a point off the ray, if the part of the curvature that the
equations do not determine is bounded. -/
private theorem exists_near_le : ∃ K : ℝ, 0 < K ∧ ∀ {L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, 1 ≤ κ → IsFlatProfile (1 / 100) L k →
      IsSolutionOn κ (rayFst k) (raySnd k) (ball 0 L ×ˢ ball 0 1) A α β →
      (∀ q ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 1, ∑ i, antiSelfDual A q i ^ 2 ≤ (2 * κ) ^ 2) →
      ‖p.1‖ ≤ L - 1 / 8 → ‖p.2‖ ≤ 7 / 8 → p.2 ≠ 0 →
        κ * (rayLength k p * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) ≤
          κ * (rayLength k p * (rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2))) + K * ‖p.2‖⁻¹ ∧
        ‖p.2‖ * (|k p.1.im| + ‖p.2‖) * ∑ i, ∑ j, |MovingField.curvature A i j p| ≤
          K * (‖p.2‖⁻¹ + ‖p.2‖ * (κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|)) := by
  obtain ⟨K, hK, H⟩ := exists_pow_mul_curvature_le 10 (r := 1 / 16) (by norm_num)
  refine ⟨100 * K, by positivity, fun {L κ k α β A p} hκ hk h hF hp1 hp2 hp => ?_⟩
  have hU : closedBall p (1 / 16) ⊆ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 1 := fun q hq => by
    rw [mem_closedBall, dist_eq_norm] at hq
    have h1 := (norm_fst_le (q - p)).trans hq
    have h2 := (norm_snd_le (q - p)).trans hq
    have h3 := norm_add_le p.1 (q.1 - p.1)
    have h4 := norm_add_le p.2 (q.2 - p.2)
    rw [add_sub_cancel] at h3 h4
    rw [Prod.fst_sub] at h1
    rw [Prod.snd_sub] at h2
    exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩
  set m := rayLength k p with hm
  obtain ⟨h1, h2⟩ := H κ hκ (isOpen_ball.prod isOpen_ball) (contDiff_rayFst hk.contDiff).contDiffOn
    (contDiff_raySnd hk.contDiff).contDiffOn h (fun q hq => ⟨(hF q hq).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) 2), fun n hn => hk.norm_iteratedFDeriv_le
        (mem_ball_zero_iff.1 hq.1) ((mem_ball_zero_iff.1 hq.2).trans one_lt_two) hn⟩) hU hm rfl
  have hz : 0 < ‖p.2‖ := norm_pos_iff.2 hp
  have hm1 : 99 / 100 * ‖p.2‖ ≤ m := hk.le_rayLength (by linarith)
  have hm0 : 0 < m := by linarith
  have hinv : m⁻¹ ≤ 2 * ‖p.2‖⁻¹ := by
    rw [inv_le_comm₀ hm0 (by positivity), mul_inv, inv_inv]
    linarith
  have hkm : |k p.1.im| ≤ m := Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
  set h₀ := m - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)
  constructor
  · have h4 : -(K * m⁻¹) ≤ κ * (m * h₀) := by
      have h4 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hm0.le)
      have h5 : κ * m ^ 2 * h₀ * m⁻¹ = κ * (m * h₀) := by field_simp
      linarith
    have h5 := mul_le_mul_of_nonneg_left hinv hK.le
    rcases abs_cases h₀ with ⟨h6, -⟩ | ⟨h6, -⟩ <;> rw [h6]
    · have : 0 ≤ 100 * K * ‖p.2‖⁻¹ := by positivity
      linarith
    · have : 0 ≤ K * ‖p.2‖⁻¹ := by positivity
      linarith
  · have hz2 : ‖p.2‖ * (m ^ 2)⁻¹ ≤ 2 * ‖p.2‖⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hz]
      nlinarith
    have h4 (i j : Fin 4) : ‖p.2‖ * (|k p.1.im| + ‖p.2‖) * |MovingField.curvature A i j p| ≤
        6 * K * (‖p.2‖⁻¹ + ‖p.2‖ * (κ * |h₀|)) := by
      have h5 : m * |MovingField.curvature A i j p| ≤ K * ((m ^ 2)⁻¹ + κ * |h₀|) := by
        refine le_of_mul_le_mul_left ?_ (by positivity : 0 < m ^ 2)
        calc _ = m ^ 3 * |MovingField.curvature A i j p| := by ring
          _ ≤ _ := h2 i j
          _ = _ := by field_simp
      have h6 : ‖p.2‖ * (|k p.1.im| + ‖p.2‖) ≤ 3 * ‖p.2‖ * m := by nlinarith
      have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 3 * ‖p.2‖)
      have h8 := mul_le_mul_of_nonneg_left hz2 hK.le
      have h9 : 0 ≤ K * (‖p.2‖ * (κ * |h₀|)) := by positivity
      calc _ ≤ 3 * ‖p.2‖ * m * |MovingField.curvature A i j p| :=
            mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
        _ ≤ _ := by linarith
    simp only [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h4 i j).trans ?_
    have h5 : 0 ≤ K * (‖p.2‖⁻¹ + ‖p.2‖ * (κ * |h₀|)) := by positivity
    simp
    linarith

/-- The length of the field along the ray at another scale. -/
private theorem IsFlatProfile.comp_scale {δ l L L' : ℝ} {k : ℝ → ℝ} (h : IsFlatProfile δ L k)
    (hl : 0 < l) (hl1 : l ≤ 1) (hL : l * L' ≤ L) :
    IsFlatProfile (l⁻¹ * δ) L' (zoomProfile 0 l k) where
  contDiff := (h.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const l
  abs_iteratedDeriv_le t ht n hn := by
    have h1 : iteratedDeriv n (zoomProfile 0 l k) t = l ^ n * iteratedDeriv n k (l * t) / l := by
      rw [show zoomProfile 0 l k = fun x => k (l * x) / l by
        funext x
        rw [zoomProfile, zero_add], iteratedDeriv_div_const,
        iteratedDeriv_comp_const_mul (h.contDiff.of_le (by exact_mod_cast le_top))]
    have h2 := h.abs_iteratedDeriv_le (l * t) (by
      rw [abs_mul, abs_of_pos hl]
      exact (mul_lt_mul_of_pos_left ht hl).trans_le hL) n hn
    rw [h1, abs_div, abs_mul, abs_of_pos (pow_pos hl n), abs_of_pos hl, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ hl.le hl1)).trans h2) hl.le

/-- The density of the energy near a ray. -/
private def energy (κ : ℝ) (k : ℝ → ℝ) (α β : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℝ :=
  κ * (rayLength k p * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|)

private theorem energy_nonneg {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hκ : 0 ≤ κ) :
    0 ≤ energy κ k α β p :=
  mul_nonneg hκ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))

private theorem continuousOn_energy {κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)} (hk : ContDiff ℝ ∞ k)
    (h : IsSolutionOn κ (rayFst k) (raySnd k) U A α β) : ContinuousOn (energy κ k α β) U :=
  continuousOn_const.mul ((continuous_rayLength hk).continuousOn.mul
    ((continuous_rayLength hk).continuousOn.sub ((h.contDiffOn_first.continuousOn.norm.pow 2).add
      (h.contDiffOn_second.continuousOn.norm.pow 2))).abs)

/-- The flux through the fibres is bounded by one constant. -/
private theorem exists_flux_le {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hs : tsupport ρ ⊆ closedBall 0 (7 / 8)) (h1 : ∀ z ∈ ball (0 : ℂ) (5 / 8), ρ z = 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ D, ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ {L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, K ≤ κ → IsFlatProfile (1 / 400) L k →
        IsNearRay D η L κ k A α β → ‖b‖ ≤ L - 5 / 2 →
          |∫ z, ρ z * MovingField.curvature A 2 3 (b, z)| ≤ B := by
  obtain ⟨B, hB, h2⟩ := exists_abs_integral_curvature_le (ρ := fun z => ρ ((1 / 2 : ℝ) • z))
    (hρ.comp (contDiff_const_smul _)) (closure_minimal (fun z hz => by
      have h2 := mem_closedBall_zero_iff.1 (hs (subset_tsupport ρ hz))
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h2
      exact mem_closedBall_zero_iff.2 (by linarith)) isClosed_closedBall) fun z hz => h1 _ (by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith)
  refine ⟨B, hB, fun D => ?_⟩
  obtain ⟨η, K, hη, hK, h3⟩ := exists_sum_sq_le_of_isNearRay D
  refine ⟨min η (1 / 2), max K (8 * B), by positivity, by positivity,
    fun {L κ k α β A b} hκ hk h hb => ?_⟩
  obtain ⟨hκ1, hκ2⟩ := max_le_iff.1 hκ
  have hk' : IsFlatProfile (1 / 100) L k :=
    ⟨hk.contDiff, fun t ht n hn => (hk.abs_iteratedDeriv_le t ht n hn).trans (by norm_num)⟩
  have hk2 : IsFlatProfile (1 / 100) (2 * (L - 2)) (zoomProfile 0 (1 / 2) k) := by
    have h4 := hk.comp_scale (L' := 2 * (L - 2)) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (by linarith)
    exact ⟨h4.contDiff, fun t ht n hn => (h4.abs_iteratedDeriv_le t ht n hn).trans (by norm_num)⟩
  set R := closedBall (0 : ℂ) (L - 2) ×ˢ closedBall (0 : ℂ) 1
  have hR : IntegrableOn (energy κ k α β) R := ((continuousOn_energy hk.contDiff
    h.isSolutionOn).mono (prod_mono (closedBall_subset_ball (by linarith))
      (closedBall_subset_ball one_lt_two))).integrableOn_compact
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have h4 := h.isRaySolution_zoom (D' := 8 * ∫ p in R, energy κ k α β p) (L' := 2 * (L - 2))
    (l := 1 / 2) hk' (by norm_num) (by norm_num) (min_le_right _ _) (by linarith)
    (fun p hp => h3 hκ1 hk' (h.mono (min_le_left _ _)) (by linarith [mem_ball_zero_iff.1 hp.1])
      (by linarith [mem_ball_zero_iff.1 hp.2])) fun b' hb' Q hQ hQb =>
        (setIntegral_mono_set hR (.of_forall fun p => energy_nonneg (by linarith))
          (LE.le.eventuallyLE fun p hp => ?_)).trans_eq (by ring)
  · have h5 := h2 (b := (2 : ℝ) • b) (by linarith) hk2 h4 (by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith)
    have h6 (z : ℂ) : MovingField.curvature (zoomForm 0 (1 / 2) A) 2 3 ((2 : ℝ) • b, z) =
        (1 / 2) ^ 2 * MovingField.curvature A 2 3 (b, (1 / 2 : ℝ) • z) := by
      refine (connectionCurvature_comp_scale ((0 : ℂ), (0 : ℂ)) _ _ _).trans ?_
      rw [Prod.mk_zero_zero, zero_add, Prod.smul_mk, smul_smul, one_div_mul_cancel two_ne_zero,
        one_smul]
      rfl
    have h7 := Measure.integral_comp_smul volume
      (fun z => ρ z * ((1 / 2) ^ 2 * MovingField.curvature A 2 3 (b, z))) (1 / 2 : ℝ)
    simp only [h6] at h5
    rw [h7, finrank_real_complex, abs_of_pos (show (0 : ℝ) < ((1 / 2) ^ 2)⁻¹ by positivity),
      smul_eq_mul] at h5
    simp only [mul_left_comm (ρ _)] at h5
    rwa [integral_const_mul, inv_mul_cancel_left₀ (by norm_num)] at h5
  · have h5 := mem_ball_zero_iff.1 (hb' (hQb hp).1)
    have h6 := mem_ball_zero_iff.1 (hQb hp).2
    exact ⟨mem_closedBall_zero_iff.2 (by linarith), mem_closedBall_zero_iff.2 (by linarith)⟩

/-- The energy and the curvature at a point off the ray, at the first scale. Where the field along
the ray is not small, the energy enters only with a small factor. -/
private theorem exists_energy_le : ∃ K : ℝ, 0 < K ∧ ∀ D k₁ ε : ℝ, 0 < k₁ → 0 < ε → ∃ η K' : ℝ,
    0 < η ∧ 0 < K' ∧ ∀ {L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {p : ℂ × ℂ}, K' ≤ κ → IsFlatProfile (1 / 100) L k → IsNearRay D η L κ k A α β →
        ‖p.1‖ ≤ L - 5 / 2 → ‖p.2‖ ≤ 7 / 8 → p.2 ≠ 0 →
          energy κ k α β p ≤ K * κ ∧
          energy κ k α β p ≤
            κ * (rayLength k p * (rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2))) + K * ‖p.2‖⁻¹ ∧
          ‖p.2‖ * (|k p.1.im| + ‖p.2‖) * ∑ i, ∑ j, |MovingField.curvature A i j p| ≤
            K * (‖p.2‖⁻¹ + energy κ k α β p) ∧
          (1 / 2 ≤ ‖p.2‖ →
            ‖p.2‖ * (|k p.1.im| + ‖p.2‖) * ∑ i, ∑ j, |MovingField.curvature A i j p| ≤
              K * ‖p.2‖⁻¹) ∧
          (k₁ ≤ |k p.1.im| →
            ‖p.2‖ * (|k p.1.im| + ‖p.2‖) * ∑ i, ∑ j, |MovingField.curvature A i j p| ≤
              K * (‖p.2‖⁻¹ + ε * energy κ k α β p)) := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_near_le
  obtain ⟨B, hB, h2⟩ := exists_norm_sq_mul_le
  obtain ⟨K₂, hK₂, hq⟩ := exists_norm_sq_le_rayLength_add
  refine ⟨2 * K₁ + 32 * B + 2 * (2 + K₂), by positivity, fun D k₁ ε hk₁ hε => ?_⟩
  obtain ⟨η₁, K₃, hη₁, hK₃, h3⟩ := exists_sum_sq_le_of_isNearRay D
  set η := min η₁ (min (1 / 8) (ε * k₁ / 2)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨K₄, hK₄, h4⟩ := h2 D η hη0
  refine ⟨η, max 1 (max K₃ K₄), hη0, by positivity, fun {L κ k α β A p} hκ hk h hp1 hp2 hp => ?_⟩
  obtain ⟨hκ1, hκ2⟩ := max_le_iff.1 hκ
  obtain ⟨hκ3, hκ4⟩ := max_le_iff.1 hκ2
  have hκ0 : 0 < κ := by linarith
  have hη8 : η ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hηk : η ≤ ε * k₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hk2 : IsFlatProfile (1 / 100) (L - 2) k :=
    ⟨hk.contDiff, fun t ht => hk.abs_iteratedDeriv_le t (by linarith)⟩
  have hU : ball (0 : ℂ) (L - 2) ×ˢ ball (0 : ℂ) 1 ⊆ ball 0 L ×ˢ ball 0 2 :=
    prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball one_le_two)
  have hz : 0 < ‖p.2‖ := norm_pos_iff.2 hp
  obtain ⟨h5, h6⟩ := h1 hκ1 hk2 (h.isSolutionOn.mono hU) (fun q hq => h3 hκ3 hk
    (h.mono (min_le_left _ _)) (mem_ball_zero_iff.1 hq.1).le (mem_ball_zero_iff.1 hq.2).le)
      (p := p) (by linarith) hp2 hp
  have hm1 : 99 / 100 * ‖p.2‖ ≤ rayLength k p := hk.le_rayLength (by linarith)
  have hm2 : |k p.1.im| ≤ rayLength k p :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hm3 : rayLength k p ≤ 2 := (hk.rayLength_le (by linarith)).trans (by linarith)
  have hm0 : 0 ≤ rayLength k p := Real.sqrt_nonneg _
  set h₀ := κ * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| with hh₀
  have h₀0 : 0 ≤ h₀ := by positivity
  have he : energy κ k α β p = rayLength k p * h₀ := mul_left_comm _ _ _
  have he1 : ‖p.2‖ * h₀ ≤ 2 * energy κ k α β p := by
    have := mul_le_mul_of_nonneg_right (show ‖p.2‖ ≤ 2 * rayLength k p by linarith) h₀0
    linarith
  have he0 : 0 ≤ energy κ k α β p := energy_nonneg hκ0.le
  have hinv : 0 < ‖p.2‖⁻¹ := by positivity
  have h7 (h7 : 2 * η ≤ ‖p.2‖) : ‖p.2‖ * (|k p.1.im| + ‖p.2‖) *
      ∑ i, ∑ j, |MovingField.curvature A i j p| ≤ 32 * B * ‖p.2‖⁻¹ := by
    have h8 := (h4 hκ4 hk h (by linarith) h7 (by linarith)).2
    have h9 := hk.abs_iteratedDeriv_le p.1.im ((abs_im_le_norm p.1).trans_lt (by linarith)) 0
      (by norm_num)
    rw [iteratedDeriv_zero] at h9
    have h10 (i j : Fin 4) : ‖p.2‖ * (|k p.1.im| + ‖p.2‖) * |MovingField.curvature A i j p| ≤
        2 * B * ‖p.2‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hz]
      calc _ = (|k p.1.im| + ‖p.2‖) * (‖p.2‖ ^ 2 * |MovingField.curvature A i j p|) := by ring
        _ ≤ 2 * B := mul_le_mul (by linarith) (h8 i j) (by positivity) zero_le_two
    simp only [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h10 i j).trans_eq ?_
    simp
    ring
  refine ⟨?_, h5.trans ?_, h6.trans ?_, fun h8 => (h7 (by linarith)).trans ?_, fun h8 => ?_⟩
  · have h8 := hq hκ1 hk h.isSolutionOn (p := p) (by linarith) (by linarith)
    have h9 : κ ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hκ1 (by norm_num)
    have h10 := mul_le_mul_of_nonneg_left h9 hK₂.le
    have h11 : |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ 2 + K₂ := by
      rw [abs_le]
      have : 0 ≤ ‖α p‖ ^ 2 + ‖β p‖ ^ 2 := by positivity
      constructor <;> linarith
    have h12 := mul_le_mul_of_nonneg_left (mul_le_mul hm3 h11 (abs_nonneg _) zero_le_two) hκ0.le
    have h13 : 0 ≤ (2 * K₁ + 32 * B) * κ := by positivity
    exact h12.trans (by linarith)
  · gcongr
    linarith
  · have h7 := mul_le_mul_of_nonneg_left he1 hK₁.le
    have h8 : 0 ≤ (K₁ + 32 * B + 2 * (2 + K₂)) * ‖p.2‖⁻¹ := by positivity
    have h9 : 0 ≤ (32 * B + 2 * (2 + K₂)) * energy κ k α β p := by positivity
    linarith
  · gcongr
    linarith
  · rcases le_total (2 * η) ‖p.2‖ with h9 | h9
    · refine (h7 h9).trans ?_
      have h10 : 0 ≤ (2 * K₁ + 2 * (2 + K₂)) * ‖p.2‖⁻¹ := by positivity
      have h11 : 0 ≤ (2 * K₁ + 32 * B + 2 * (2 + K₂)) * (ε * energy κ k α β p) := by positivity
      linarith
    · have h10 : ‖p.2‖ * h₀ ≤ ε * energy κ k α β p := by
        have := mul_le_mul_of_nonneg_left (h8.trans hm2) hε.le
        have := mul_le_mul_of_nonneg_right (show ‖p.2‖ ≤ ε * rayLength k p by linarith) h₀0
        rw [he]
        linarith
      have h11 := mul_le_mul_of_nonneg_left h10 hK₁.le
      have h12 : 0 ≤ (K₁ + 32 * B + 2 * (2 + K₂)) * ‖p.2‖⁻¹ := by positivity
      have h13 : 0 ≤ (K₁ + 32 * B + 2 * (2 + K₂)) * (ε * energy κ k α β p) := by positivity
      refine h6.trans ?_
      linarith

section Strip

variable {D η L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

/-- The solutions at all times give one on a strip. -/
private theorem isSolutionOn_strip (h : ∀ s : ℝ, IsNearRay D η L κ k (zoomForm s 1 A)
    (zoomSection s 1 α) (zoomSection s 1 β)) :
    IsSolutionOn κ (rayFst k) (raySnd k) {p | |p.1.im| < L ∧ ‖p.2‖ < 2} A α β := by
  have h1 (p : ℂ × ℂ) (hp : |p.1.im| < L ∧ ‖p.2‖ < 2) : ∃ V, IsOpen V ∧ p ∈ V ∧
      IsSolutionOn κ (rayFst k) (raySnd k) V A α β := by
    have h1 := isSolutionOn_zoom (h p.1.re).isSolutionOn one_pos (-p.1.re : ℂ)
    have h0 (q : ℂ × ℂ) : ((p.1.re : ℂ), (0 : ℂ)) + ((-(p.1.re : ℂ), 0) + q) = q := by
      ext <;> simp
    have h2 : zoomForm (-p.1.re) 1 (zoomForm p.1.re 1 A) = A := by
      funext q
      simp [zoomForm, h0]
    have h3 (η : ℂ × ℂ → ℂ) : zoomSection (-p.1.re) 1 (zoomSection p.1.re 1 η) = η := by
      funext q
      simp [zoomSection, h0]
    have h4 : zoomProfile (-p.1.re : ℂ).im 1 k = k := by
      funext q
      simp [zoomProfile]
    rw [h2, h3, h3, h4, one_pow, one_mul] at h1
    refine ⟨_, (isOpen_ball.prod isOpen_ball).preimage (by fun_prop), ?_, h1⟩
    have h5 : (-p.1.re : ℂ) + p.1 = p.1.im * I := by
      apply Complex.ext <;> simp
    simpa [h5] using hp
  exact ⟨fun p hp => let ⟨V, hV, hpV, h2⟩ := h1 p hp
      (h2.contDiffOn_form.contDiffAt (hV.mem_nhds hpV)).contDiffWithinAt,
    fun p hp => let ⟨V, hV, hpV, h2⟩ := h1 p hp
      (h2.contDiffOn_first.contDiffAt (hV.mem_nhds hpV)).contDiffWithinAt,
    fun p hp => let ⟨V, hV, hpV, h2⟩ := h1 p hp
      (h2.contDiffOn_second.contDiffAt (hV.mem_nhds hpV)).contDiffWithinAt,
    fun p hp => let ⟨V, _, hpV, h2⟩ := h1 p hp
      h2.dbarAlong_fst p hpV,
    fun p hp => let ⟨V, _, hpV, h2⟩ := h1 p hp
      h2.dbarAlong_snd p hpV,
    fun p hp => let ⟨V, _, hpV, h2⟩ := h1 p hp
      h2.curvature_eq p hpV,
    fun p hp => let ⟨V, _, hpV, h2⟩ := h1 p hp
      h2.trace_eq p hpV⟩

/-- A cut-off function on the fibres. -/
private def fibreBump : ContDiffBump (0 : ℂ) := ⟨5 / 8, 7 / 8, by norm_num, by norm_num⟩

/-- The flux, the energy and the curvature on the strip. -/
private theorem exists_strip_le : ∃ K : ℝ, 0 < K ∧ ∀ D k₁ ε : ℝ, 0 < k₁ → 0 < ε → ∃ η K' : ℝ,
    0 < η ∧ 0 < K' ∧ ∀ {L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ},
      K' ≤ κ → IsFlatProfile (1 / 400) L k →
      (∀ s : ℝ, IsNearRay D η L κ k (zoomForm s 1 A) (zoomSection s 1 α) (zoomSection s 1 β)) →
        (∀ x : ℂ, |x.im| ≤ L - 5 / 2 →
          |∫ z, fibreBump z * MovingField.curvature A 2 3 (x, z)| ≤ K) ∧
        ∀ p : ℂ × ℂ, |p.1.im| ≤ L - 5 / 2 → ‖p.2‖ ≤ 7 / 8 → p.2 ≠ 0 →
          energy κ k α β p ≤ K * κ ∧
          energy κ k α β p ≤
            κ * (rayLength k p * (rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2))) + K * ‖p.2‖⁻¹ ∧
          ‖p.2‖ * (|k p.1.im| + ‖p.2‖) * ∑ i, ∑ j, |MovingField.curvature A i j p| ≤
            K * (‖p.2‖⁻¹ + energy κ k α β p) ∧
          (1 / 2 ≤ ‖p.2‖ →
            ‖p.2‖ * (|k p.1.im| + ‖p.2‖) * ∑ i, ∑ j, |MovingField.curvature A i j p| ≤
              K * ‖p.2‖⁻¹) ∧
          (k₁ ≤ |k p.1.im| →
            ‖p.2‖ * (|k p.1.im| + ‖p.2‖) * ∑ i, ∑ j, |MovingField.curvature A i j p| ≤
              K * (‖p.2‖⁻¹ + ε * energy κ k α β p)) := by
  obtain ⟨B, hB, h1⟩ := exists_flux_le fibreBump.contDiff fibreBump.tsupport_eq.subset
    fun z hz => fibreBump.one_of_mem_closedBall (ball_subset_closedBall hz)
  obtain ⟨K, hK, h2⟩ := exists_energy_le
  refine ⟨max B K, by positivity, fun D k₁ ε hk₁ hε => ?_⟩
  obtain ⟨η₁, K₁, hη₁, hK₁, h1⟩ := h1 D
  obtain ⟨η₂, K₂, hη₂, hK₂, h2⟩ := h2 D k₁ ε hk₁ hε
  refine ⟨min η₁ η₂, max K₁ K₂, by positivity, by positivity, fun {L κ k α β A} hκ hk h => ?_⟩
  obtain ⟨hκ1, hκ2⟩ := max_le_iff.1 hκ
  have h0 (p : ℂ × ℂ) : ((p.1.re : ℂ), (0 : ℂ)) + (p.1.im * I, p.2) = p := by
    ext <;> simp
  have h3 (p : ℂ × ℂ) (i j : Fin 4) : MovingField.curvature (zoomForm p.1.re 1 A) i j
      (p.1.im * I, p.2) = MovingField.curvature A i j p := by
    refine (connectionCurvature_comp_scale ((p.1.re : ℂ), (0 : ℂ)) _ _ _).trans ?_
    rw [one_smul, h0, one_pow, one_mul]
    rfl
  have hn {t c : ℝ} (ht : |t| ≤ c) : ‖(t : ℂ) * I‖ ≤ c := by simpa
  have hk' : IsFlatProfile (1 / 100) L k :=
    ⟨hk.contDiff, fun t ht n hn => (hk.abs_iteratedDeriv_le t ht n hn).trans (by norm_num)⟩
  refine ⟨fun x hx => ?_, fun p hp1 hp2 hp => ?_⟩
  · have h4 := h1 hκ1 hk ((h x.re).mono (min_le_left _ _)) (hn hx)
    simp only [h3 (x, _)] at h4
    exact h4.trans (le_max_left _ _)
  · have h4 := h2 (p := (p.1.im * I, p.2)) hκ2 hk' ((h p.1.re).mono (min_le_right _ _)) (hn hp1)
      hp2 hp
    have h5 (η : ℂ × ℂ → ℂ) : zoomSection p.1.re 1 η (p.1.im * I, p.2) = η p := by
      simp [zoomSection, h0]
    have h6 : ((p.1.im : ℂ) * I).im = p.1.im := by simp
    have h7 : rayLength k (p.1.im * I, p.2) = rayLength k p := by simp [rayLength, rayFst, raySnd]
    have h8 : energy κ k (zoomSection p.1.re 1 α) (zoomSection p.1.re 1 β) (p.1.im * I, p.2) =
        energy κ k α β p := by
      simp only [energy, h5, h7]
    simp only [h3, h5, h6, h7, h8] at h4
    have h9 {x : ℝ} (hx : 0 ≤ x) : K * x ≤ max B K * x :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hx
    have h10 : 0 ≤ energy κ k α β p := energy_nonneg (by linarith)
    obtain ⟨h11, h12, h13, h14, h15⟩ := h4
    exact ⟨h11.trans (h9 (by linarith)), h12.trans (add_le_add_right (h9 (by positivity)) _),
      h13.trans (h9 (by positivity)), fun h16 => (h14 h16).trans (h9 (by positivity)),
      fun h16 => (h15 h16).trans (h9 (by positivity))⟩

/-- The energy over a ball in the strip, away from the zero of the field. -/
private theorem integral_energy_le (h : ∀ s : ℝ, IsNearRay D η L κ k (zoomForm s 1 A)
    (zoomSection s 1 α) (zoomSection s 1 β)) {b : ℂ} (hb : |b.im| ≤ L - 1) (h2 : 2 ≤ |b.im|) :
    ∫ p in closedBall b (3 / 4) ×ˢ closedBall 0 (7 / 8), energy κ k α β p ≤ D := by
  have h1 := (h b.re).integral_le (b.im * I) (ball_subset_ball' (by simpa using by linarith))
    (by simpa using by linarith) (closedBall (b.im * I) (3 / 4) ×ˢ closedBall 0 (7 / 8))
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (prod_mono (closedBall_subset_ball (by norm_num)) (closedBall_subset_ball (by norm_num)))
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h2 := (measurePreserving_add_left volume ((b.re : ℂ), (0 : ℂ))).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft _).measurableEmbedding (energy κ k α β)
    (closedBall b (3 / 4) ×ˢ closedBall 0 (7 / 8))
  have h3 : (((b.re : ℂ), (0 : ℂ)) + ·) ⁻¹' (closedBall b (3 / 4) ×ˢ closedBall 0 (7 / 8)) =
      closedBall (b.im * I) (3 / 4) ×ˢ closedBall 0 (7 / 8) := by
    ext p
    have h3 : (b.re : ℂ) + p.1 - b = p.1 - b.im * I := by
      apply Complex.ext <;> simp
    simp [dist_eq_norm, h3]
  rw [h3] at h2
  refine h2.symm.trans_le (le_trans (le_of_eq ?_) h1)
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp [energy, rayLength, rayFst, raySnd, zoomSection]

end Strip

/-- A rectangle that is long in the time. -/
private def base (c : ℂ) (T : ℝ) : Set ℂ := {x | |x.re - c.re| ≤ 2 * T ∧ |x.im - c.im| ≤ 11 / 2}

/-- A box that is long in the time. -/
private def box (c : ℂ) (T : ℝ) : Set (ℂ × ℂ) := base c T ×ˢ closedBall 0 (7 / 8)

/-- The integral over a long box, from those over balls. -/
private theorem integral_box_le {f : ℂ × ℂ → ℝ} {C T : ℝ} {c : ℂ} (hT : 1 ≤ T) (hf : ∀ p, 0 ≤ f p)
    (h : ∀ b : ℂ, |b.im - c.im| ≤ 6 →
      IntegrableOn f (closedBall b (3 / 4) ×ˢ closedBall 0 (7 / 8)) ∧
        ∫ p in closedBall b (3 / 4) ×ˢ closedBall 0 (7 / 8), f p ≤ C) :
    IntegrableOn f (box c T) ∧ ∫ p in box c T, f p ≤ 120 * T * C := by
  classical
  set n : ℕ := ⌈2 * T⌉₊ + 1 with hn
  let s : Finset (ℤ × ℤ) := Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-6) 6
  let Q (i : ℤ × ℤ) : Set (ℂ × ℂ) :=
    closedBall (c + (i.1 + i.2 * I)) (3 / 4) ×ˢ closedBall 0 (7 / 8)
  have hQ (i : ℤ × ℤ) (hi : i ∈ s) : IntegrableOn f (Q i) ∧ ∫ p in Q i, f p ≤ C := by
    refine h _ ?_
    have h1 := Finset.mem_Icc.1 (Finset.mem_product.1 hi).2
    have h2 : (-6 : ℝ) ≤ i.2 := by exact_mod_cast h1.1
    have h3 : (i.2 : ℝ) ≤ 6 := by exact_mod_cast h1.2
    simp [abs_le, h2, h3]
  have hsub : box c T ⊆ ⋃ i ∈ s, Q i := by
    rintro p ⟨⟨h1, h2⟩, h3⟩
    set y := p.1 - c with hy
    have h4 := abs_le.1 (abs_sub_round y.re)
    have h5 := abs_le.1 (abs_sub_round y.im)
    have h6 : (round y.re, round y.im) ∈ s := by
      have h7 := abs_le.1 h1
      have h8 := abs_le.1 h2
      have h9 := Nat.le_ceil (2 * T)
      rw [← sub_re, ← hy] at h7
      rw [← sub_im, ← hy] at h8
      have h10 : (n : ℝ) = ⌈2 * T⌉₊ + 1 := by push_cast [n]; ring
      refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
      · have : -(n : ℝ) ≤ round y.re := by linarith
        exact_mod_cast this
      · have : (round y.re : ℝ) ≤ n := by linarith
        exact_mod_cast this
      · have : (-6 : ℝ) ≤ round y.im := by linarith
        exact_mod_cast this
      · have : (round y.im : ℝ) ≤ 6 := by linarith
        exact_mod_cast this
    refine mem_iUnion₂.2 ⟨_, h6, ?_, h3⟩
    rw [mem_closedBall, dist_eq_norm, ← sub_sub, ← hy]
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [Complex.sq_norm, normSq_apply]
    simp
    nlinarith
  have hu : IntegrableOn f (⋃ i ∈ s, Q i) := integrableOn_finset_iUnion.2 fun i hi => (hQ i hi).1
  have hm (i : ℤ × ℤ) : MeasurableSet (Q i) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  refine ⟨hu.mono_set hsub, ?_⟩
  have hC : 0 ≤ C := (integral_nonneg hf).trans (h c (by simp)).2
  have hcard : (s.card : ℝ) ≤ 120 * T := by
    have h1 : s.card = (2 * n + 1) * 13 := by
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      congr 1
      lia
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ 2 * T by positivity)
    have h3 : (n : ℝ) = ⌈2 * T⌉₊ + 1 := by push_cast [n]; ring
    rw [h1]
    push_cast
    linarith
  calc ∫ p in box c T, f p ≤ ∫ p in ⋃ i ∈ s, Q i, f p :=
        setIntegral_mono_set hu (.of_forall hf) hsub.eventuallyLE
    _ = ∫ p, (⋃ i ∈ s, Q i).indicator f p :=
      (integral_indicator (s.measurableSet_biUnion fun i _ => hm i)).symm
    _ ≤ ∫ p, ∑ i ∈ s, (Q i).indicator f p := by
      refine integral_mono_of_nonneg (.of_forall fun p => indicator_nonneg (fun p _ => hf p) p)
        (integrable_finsetSum s fun i hi => (integrable_indicator_iff (hm i)).2 (hQ i hi).1)
          (.of_forall fun p => ?_)
      by_cases hp : p ∈ ⋃ i ∈ s, Q i
      · obtain ⟨i, hi, hp'⟩ := mem_iUnion₂.1 hp
        rw [indicator_of_mem hp]
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (Q i).indicator f p)
          (fun i _ => indicator_nonneg (fun p _ => hf p) p) hi)
        exact (indicator_of_mem hp' f).symm
      · rw [indicator_of_notMem hp]
        exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun p _ => hf p) p
    _ = ∑ i ∈ s, ∫ p in Q i, f p := by
      rw [integral_finsetSum s fun i hi => (integrable_indicator_iff (hm i)).2 (hQ i hi).1]
      exact Finset.sum_congr rfl fun i _ => integral_indicator (hm i)
    _ ≤ ∑ i ∈ s, C := Finset.sum_le_sum fun i hi => (hQ i hi).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hC

private theorem isClosed_base (c : ℂ) (T : ℝ) : IsClosed (base c T) :=
  (isClosed_le (continuous_re.sub continuous_const).abs continuous_const).inter
    (isClosed_le (continuous_im.sub continuous_const).abs continuous_const)

private theorem volume_base (c : ℂ) {T : ℝ} (hT : 0 ≤ T) :
    volume (base c T) = .ofReal (44 * T) := by
  have h1 : base c T =
      measurableEquivRealProd ⁻¹' (closedBall c.re (2 * T) ×ˢ closedBall c.im (11 / 2)) := by
    ext x
    simp [base, Real.dist_eq]
  rw [h1, volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_closedBall.prod measurableSet_closedBall).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall, Real.volume_closedBall,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The inverse of the distance from the ray is integrable. -/
private theorem exists_integral_inv_le : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (c : ℂ) (T : ℝ), 0 ≤ T →
    IntegrableOn (fun p : ℂ × ℂ => ‖p.2‖⁻¹) (box c T) ∧ ∫ p in box c T, ‖p.2‖⁻¹ ≤ c₁ * T := by
  have h1 : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (closedBall 0 (7 / 8)) := by
    let ρ : ContDiffBump (0 : ℂ) := ⟨7 / 8, 1, by norm_num, by norm_num⟩
    have h2 := (MeasurableRiemann.integrable_div_sub (σ := fun z => (ρ z : ℂ)) (r := 1)
      (continuous_ofReal.comp ρ.continuous) (fun z hz => by
        rw [ρ.zero_of_le_dist (not_le.1 hz).le, ofReal_zero]) 0).norm
    refine h2.integrableOn.congr_fun (fun z hz => ?_) isClosed_closedBall.measurableSet
    simp [ρ.one_of_mem_closedBall hz]
  have h0 : 0 ≤ ∫ z in closedBall (0 : ℂ) (7 / 8), ‖z‖⁻¹ := integral_nonneg fun z => by positivity
  refine ⟨44 * (∫ z in closedBall (0 : ℂ) (7 / 8), ‖z‖⁻¹) + 1, by positivity,
    fun c T hT => ⟨?_, ?_⟩⟩
  · have h2 : Integrable (fun _ : ℂ => (1 : ℝ)) (volume.restrict (base c T)) :=
      integrableOn_const (by
        rw [volume_base c hT]
        exact ENNReal.ofReal_ne_top)
    have h3 := h2.mul_prod h1
    rw [Measure.prod_restrict] at h3
    simp only [one_mul] at h3
    exact h3
  · have h2 := setIntegral_prod_mul (μ := volume) (ν := volume) (fun _ : ℂ => (1 : ℝ))
      (fun z : ℂ => ‖z‖⁻¹) (base c T) (closedBall 0 (7 / 8))
    simp only [one_mul] at h2
    refine h2.trans_le ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_base c hT,
      ENNReal.toReal_ofReal (by positivity)]
    linarith

/-- A cut-off function of the time. -/
private def timeBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- Cut-off functions of the height which do not change near the zero of the field. -/
private structure IsHeight (M c : ℝ) (ψ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  nonneg (t : ℝ) : 0 ≤ ψ t
  le_one (t : ℝ) : ψ t ≤ 1
  abs_deriv_le (t : ℝ) : |deriv ψ t| ≤ M
  eq_zero (t : ℝ) (ht : 11 / 2 ≤ |t - c|) : ψ t = 0
  deriv_eq_zero (t : ℝ) (ht : |t| < 3) : deriv ψ t = 0

private theorem exists_isHeight : ∃ M : ℝ, 0 < M ∧ ∀ τ : ℝ, ∃ (c : ℝ) (ψ : ℝ → ℝ), |c| ≤ |τ| ∧
    IsHeight M c ψ ∧ ∀ t, |t - τ| ≤ 1 / 4 → ψ t = 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨9 / 2, 11 / 2, by norm_num, by norm_num⟩
  let g : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1, by norm_num, by norm_num⟩
  have hM (f : ContDiffBump (0 : ℝ)) : ∃ M, ∀ t, |deriv f t| ≤ M :=
    (f.contDiff.continuous_deriv (n := 1) le_rfl).bounded_above_of_compact_support
      f.hasCompactSupport.deriv
  obtain ⟨M₁, h1⟩ := hM f
  obtain ⟨M₂, h2⟩ := hM g
  refine ⟨max 1 (max M₁ M₂), by positivity, fun τ => ?_⟩
  rcases le_total |τ| 4 with hτ | hτ
  · refine ⟨0, f, by simp, ⟨f.contDiff, fun t => f.nonneg, fun t => f.le_one, fun t => (h1 t).trans
      ((le_max_left _ _).trans (le_max_right _ _)), fun t ht => f.zero_of_le_dist (by
        rwa [Real.dist_eq]), fun t ht => ?_⟩, fun t ht => f.one_of_mem_closedBall ?_⟩
    · rw [(f.eventuallyEq_one_of_mem_ball (x := t) (by
        rw [mem_ball_zero_iff, Real.norm_eq_abs]
        exact ht.trans (by norm_num [f]))).deriv_eq]
      exact deriv_const t 1
    · rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      have := abs_sub_abs_le_abs_sub t τ
      exact le_trans (by linarith) (by norm_num [f] : (9 / 2 : ℝ) ≤ f.rIn)
  · have hd (t : ℝ) : deriv (fun t => g (t - τ)) t = deriv g (t - τ) := deriv_comp_sub_const ..
    refine ⟨τ, fun t => g (t - τ), le_rfl, ⟨g.contDiff.comp (contDiff_id.sub contDiff_const),
      fun t => g.nonneg, fun t => g.le_one, fun t => ?_, fun t ht => g.zero_of_le_dist ?_,
      fun t ht => ?_⟩, fun t ht => g.one_of_mem_closedBall ?_⟩
    · rw [hd]
      exact (h2 _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [Real.dist_eq, sub_zero]
      exact le_trans (by norm_num [g] : g.rOut ≤ 11 / 2) ht
    · rw [hd]
      refine Function.notMem_support.1 fun h3 => ?_
      have h4 := g.tsupport_eq.subset (support_deriv_subset h3)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h4
      have h5 := h4.trans (by norm_num [g] : g.rOut ≤ 1)
      have h6 := abs_sub_abs_le_abs_sub τ t
      rw [abs_sub_comm] at h6
      linarith
    · rwa [mem_closedBall_zero_iff, Real.norm_eq_abs]

/-- The cut-off function for the time `T` about `r`. -/
private def cutoff (r : ℝ) (ψ : ℝ → ℝ) (T : ℝ) (p : ℂ × ℂ) : ℝ :=
  timeBump (T⁻¹ * (p.1.re - r)) * (ψ p.1.im * fibreBump p.2)

section Cutoff

variable {M c r T : ℝ} {ψ : ℝ → ℝ} (hψ : IsHeight M c ψ) {p : ℂ × ℂ}

include hψ

private theorem contDiff_cutoff : ContDiff ℝ ∞ (cutoff r ψ T) :=
  (timeBump.contDiff.comp (contDiff_const.mul ((reCLM.contDiff.comp contDiff_fst).sub
    contDiff_const))).mul ((hψ.contDiff.comp (imCLM.contDiff.comp contDiff_fst)).mul
      (fibreBump.contDiff.comp contDiff_snd))

private theorem cutoff_nonneg : 0 ≤ cutoff r ψ T p :=
  mul_nonneg timeBump.nonneg (mul_nonneg (hψ.nonneg _) fibreBump.nonneg)

private theorem cutoff_le_one : cutoff r ψ T p ≤ 1 :=
  mul_le_one₀ timeBump.le_one (mul_nonneg (hψ.nonneg _) fibreBump.nonneg)
    (mul_le_one₀ (hψ.le_one _) fibreBump.nonneg fibreBump.le_one)

private theorem time_mul_eq_zero (hT : 0 < T) {x : ℂ} (hx : x ∉ base ⟨r, c⟩ T) :
    timeBump (T⁻¹ * (x.re - r)) * ψ x.im = 0 := by
  rcases not_and_or.1 hx with h1 | h1
  · refine mul_eq_zero_of_left (timeBump.zero_of_le_dist ?_) _
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hT, le_inv_mul_iff₀ hT, mul_comm]
    exact (not_le.1 h1).le
  · exact mul_eq_zero_of_right _ (hψ.eq_zero _ (not_le.1 h1).le)

private theorem tsupport_cutoff_subset (hT : 0 < T) : tsupport (cutoff r ψ T) ⊆ box ⟨r, c⟩ T := by
  refine closure_minimal (fun p hp => ⟨not_not.1 fun h1 => hp ?_, ?_⟩)
    ((isClosed_base _ _).prod isClosed_closedBall)
  · rw [cutoff, ← mul_assoc, time_mul_eq_zero hψ hT h1, zero_mul]
  · exact fibreBump.tsupport_eq.subset
      (subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hp)))

end Cutoff

private theorem isCompact_box (c : ℂ) (T : ℝ) : IsCompact (box c T) := by
  refine (isCompact_of_isClosed_isBounded (isClosed_base c T)
    (isBounded_closedBall.subset (t := closedBall c (2 * T + 11 / 2)) fun x hx => ?_)).prod
      (isCompact_closedBall _ _)
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_le_abs_re_add_abs_im _).trans (add_le_add hx.1 hx.2)

/-- The derivative of the cut-off function is small except for the change along the ray and across
it. -/
private theorem exists_norm_fderiv_cutoff_le {M : ℝ} (hM : 0 < M) : ∃ N : ℝ, 0 < N ∧
    ∀ {r c T : ℝ} {ψ : ℝ → ℝ} {p : ℂ × ℂ}, IsHeight M c ψ → 0 < T →
      ‖fderiv ℝ (cutoff r ψ T) p‖ ≤ N / T * cutoff r ψ (2 * T) p + N ∧
      (|p.1.im| < 3 → ‖p.2‖ < 1 / 2 →
        ‖fderiv ℝ (cutoff r ψ T) p‖ ≤ N / T * cutoff r ψ (2 * T) p) := by
  obtain ⟨N₁, h1⟩ := (timeBump.contDiff.continuous_deriv (n := 1)
    le_rfl).bounded_above_of_compact_support timeBump.hasCompactSupport.deriv
  obtain ⟨N₂, h2⟩ := (fibreBump.contDiff.continuous_fderiv
    (n := 1) one_ne_zero).bounded_above_of_compact_support (fibreBump.hasCompactSupport.fderiv ℝ)
  have hN₁ := (norm_nonneg _).trans (h1 0)
  have hN₂ := (norm_nonneg _).trans (h2 0)
  refine ⟨N₁ + N₂ + M, by positivity, fun {r c T ψ p} hψ hT => ?_⟩
  by_cases hp : |p.1.re - r| ≤ 2 * T
  · have h3 : cutoff r ψ (2 * T) p = ψ p.1.im * fibreBump p.2 := by
      rw [cutoff, timeBump.one_of_mem_closedBall, one_mul]
      rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Real.norm_of_nonneg (by positivity),
        Real.norm_eq_abs, inv_mul_le_iff₀ (by positivity)]
      exact hp.trans_eq (mul_one _).symm
    have h4 : HasFDerivAt (fun q : ℂ × ℂ => timeBump (T⁻¹ * (q.1.re - r))) _ p :=
      (timeBump.contDiff.differentiable (n := 1) one_ne_zero _).hasDerivAt.comp_hasFDerivAt p
        (((reCLM.comp (.fst ℝ ℂ ℂ)).hasFDerivAt.sub_const r).const_mul T⁻¹)
    have h5 : HasFDerivAt (fun q : ℂ × ℂ => ψ q.1.im) _ p :=
      (hψ.contDiff.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
        (imCLM.comp (.fst ℝ ℂ ℂ)).hasFDerivAt
    have h6 : HasFDerivAt (fun q : ℂ × ℂ => fibreBump q.2) _ p :=
      (fibreBump.contDiff.differentiable (n := 1) one_ne_zero _).hasFDerivAt.comp p hasFDerivAt_snd
    have h7 : HasFDerivAt (cutoff r ψ T) _ p := h4.mul (h5.mul h6)
    have hre : ‖reCLM.comp (.fst ℝ ℂ ℂ)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun x => by simpa using (abs_re_le_norm x.1).trans (norm_fst_le x)
    have him : ‖imCLM.comp (.fst ℝ ℂ ℂ)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun x => by simpa using (abs_im_le_norm x.1).trans (norm_fst_le x)
    have h8 : ‖deriv timeBump (T⁻¹ * (p.1.re - r)) • T⁻¹ • reCLM.comp (.fst ℝ ℂ ℂ)‖ ≤ N₁ / T := by
      rw [norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hT.le, div_eq_mul_inv]
      exact mul_le_mul (h1 _) (mul_le_of_le_one_right (by positivity) hre) (by positivity) hN₁
    have h9 : ‖(fderiv ℝ fibreBump p.2).comp (.snd ℝ ℂ ℂ)‖ ≤ N₂ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_snd_le ℝ ℂ ℂ)).trans (h2 _))
    have h10 {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) {F : ℂ × ℂ →L[ℝ] ℝ} {N : ℝ} (hF : ‖F‖ ≤ N) :
        ‖a • F‖ ≤ N := by
      rw [norm_smul, Real.norm_of_nonneg ha]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans hF
    have h11 : ‖deriv ψ p.1.im • imCLM.comp (.fst ℝ ℂ ℂ)‖ ≤ M := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) him).trans (hψ.abs_deriv_le _)
    have hb : 0 ≤ ψ p.1.im * fibreBump p.2 := mul_nonneg (hψ.nonneg _) fibreBump.nonneg
    have h12 : ‖(ψ p.1.im * fibreBump p.2) • deriv timeBump (T⁻¹ * (p.1.re - r)) • T⁻¹ •
        reCLM.comp (.fst ℝ ℂ ℂ)‖ ≤ (N₁ + N₂ + M) / T * (ψ p.1.im * fibreBump p.2) := by
      rw [norm_smul, Real.norm_of_nonneg hb, mul_comm]
      refine mul_le_mul_of_nonneg_right (h8.trans ?_) hb
      gcongr
      linarith
    rw [h7.fderiv, h3]
    refine ⟨?_, fun ht hz => ?_⟩
    · rw [add_comm]
      refine norm_add_le_of_le h12 ((h10 timeBump.nonneg timeBump.le_one (norm_add_le_of_le
        (h10 (hψ.nonneg _) (hψ.le_one _) h9) (h10 fibreBump.nonneg fibreBump.le_one h11))).trans ?_)
      linarith
    · have h13 : fderiv ℝ fibreBump p.2 = 0 := by
        rw [(fibreBump.eventuallyEq_one_of_mem_ball (by
          rw [mem_ball_zero_iff]
          exact hz.trans (by norm_num [fibreBump]))).fderiv_eq]
        exact fderiv_const_apply 1
      rw [h13, hψ.deriv_eq_zero _ ht, ContinuousLinearMap.zero_comp, smul_zero, zero_smul,
        smul_zero, add_zero, smul_zero, zero_add]
      exact h12
  · have h3 : p ∉ tsupport (cutoff r ψ T) := fun h => hp (tsupport_cutoff_subset hψ hT h).1.1
    have h4 : 0 ≤ (N₁ + N₂ + M) / T * cutoff r ψ (2 * T) p :=
      mul_nonneg (by positivity) (cutoff_nonneg hψ)
    rw [fderiv_of_notMem_tsupport ℝ h3, norm_zero]
    exact ⟨by positivity, fun _ _ => h4⟩

/-- Almost all points are off the ray. -/
private theorem ae_snd_ne_zero : ∀ᵐ p : ℂ × ℂ, p.2 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae (compl_mem_ae_iff.2 (measure_singleton (0 : ℂ)))

/-- **The energy in terms of that for twice the time.** -/
private theorem exists_integral_cutoff_le {M : ℝ} (hM : 0 < M) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ D k₁ : ℝ, 0 < k₁ → ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ {L κ δ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, K ≤ κ → C * δ ≤ 1 → IsFlatProfile δ L k →
      (∀ t, 1 ≤ |t| → |t| < L → k₁ ≤ |k t|) →
      (∀ s : ℝ, IsNearRay D η L κ k (zoomForm s 1 A) (zoomSection s 1 α) (zoomSection s 1 β)) →
        ∀ {r c T : ℝ} {ψ : ℝ → ℝ}, |c| ≤ L - 8 → IsHeight M c ψ → 1 ≤ T →
          Integrable (fun p => cutoff r ψ T p * energy κ k α β p) ∧
          ∫ p, cutoff r ψ T p * energy κ k α β p ≤ C * κ * T ∧
          ∫ p, cutoff r ψ T p * energy κ k α β p ≤
            C * T + C / T * ∫ p, cutoff r ψ (2 * T) p * energy κ k α β p := by
  obtain ⟨K, hK, hS⟩ := exists_strip_le
  obtain ⟨N, hN, hcut⟩ := exists_norm_fderiv_cutoff_le hM
  obtain ⟨c₁, hc₁, hinv⟩ := exists_integral_inv_le
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (K * c₁) + 400 * (N * K * c₁) + 12000 * (N * K) + 2 * c₁ := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ by positivity
  refine ⟨400 + 100 * K + R, by linarith, fun D k₁ hk₁ => ?_⟩
  set ε := (|D| + 1)⁻¹ with hε
  obtain ⟨η, K', hη, hK', hS⟩ := hS D k₁ ε hk₁ (by positivity)
  refine ⟨η, max 1 K', hη, by positivity,
    fun {L κ δ k α β A} hκ hδ hk hk1 h {r c T ψ} hc hψ hT => ?_⟩
  obtain ⟨hκ1, hκ2⟩ := max_le_iff.1 hκ
  have hκ0 : 0 < κ := by linarith
  have hT0 : 0 < T := by linarith
  have hL : 8 ≤ L := by linarith [abs_nonneg c]
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hk.abs_iteratedDeriv_le 0 (by
    rw [abs_zero]
    linarith) 0 (by norm_num))
  have hδ1 : δ ≤ 1 / 400 := by nlinarith
  have hδK : 50 * (δ * K) ≤ 1 / 2 := by nlinarith
  have hεD : ε * |D| ≤ 1 := by
    rw [hε, inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_add_of_nonneg_right zero_le_one
  have hk' : IsFlatProfile (1 / 400) L k :=
    ⟨hk.contDiff, fun t ht n hn => (hk.abs_iteratedDeriv_le t ht n hn).trans hδ1⟩
  obtain ⟨hflux, hE⟩ := hS hκ2 hk' h
  have hsol := isSolutionOn_strip h
  set U : Set (ℂ × ℂ) := {p | |p.1.im| < L ∧ ‖p.2‖ < 2}
  have hUo : IsOpen U := (isOpen_lt (continuous_im.comp continuous_fst).abs continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have him {S : ℝ} {x : ℂ} (hx : x ∈ base ⟨r, c⟩ S) : |x.im| ≤ L - 5 / 2 := by
    have h1 := abs_sub_abs_le_abs_sub x.im c
    have h2 : |x.im - c| ≤ 11 / 2 := hx.2
    linarith
  have hbU (S : ℝ) : box ⟨r, c⟩ S ⊆ U := fun p hp =>
    ⟨by linarith [him hp.1], by linarith [mem_closedBall_zero_iff.1 hp.2]⟩
  have hint {S : ℝ} (hS : 0 < S) {f : ℂ × ℂ → ℝ} (hf : ContinuousOn f U) :
      Integrable fun p => cutoff r ψ S p * f p :=
    Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun p hp =>
      (contDiff_cutoff hψ).continuous.continuousAt.mul (hf.continuousAt (hUo.mem_nhds (hbU S
        (tsupport_cutoff_subset hψ hS (tsupport_mul_subset_left hp))))))
      (HasCompactSupport.mul_right ((isCompact_box _ _).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_cutoff_subset hψ hS)))
  set e := energy κ k α β with he
  have he0 (p : ℂ × ℂ) : 0 ≤ e p := energy_nonneg hκ0.le
  have hd : ContinuousOn (fun p => rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)) U :=
    (continuous_rayLength hk.contDiff).continuousOn.sub
      ((hsol.contDiffOn_first.continuousOn.norm.pow 2).add
        (hsol.contDiffOn_second.continuousOn.norm.pow 2))
  have hec : ContinuousOn e U :=
    continuousOn_const.mul ((continuous_rayLength hk.contDiff).continuousOn.mul hd.abs)
  -- the energy of a long box, away from the zero of the field
  set V : Set (ℂ × ℂ) := {p | 3 ≤ |p.1.im|}
  have hV : MeasurableSet V :=
    (isClosed_le continuous_const (continuous_im.comp continuous_fst).abs).measurableSet
  have hV0 (p : ℂ × ℂ) : 0 ≤ V.indicator e p := indicator_nonneg (fun p _ => he0 p) p
  have hI := integral_box_le (c := ⟨r, c⟩) (f := V.indicator e) (C := |D|) hT hV0 fun b hb => by
    have h1 : |b.im| ≤ L - 2 := by
      have h1 := abs_sub_abs_le_abs_sub b.im c
      have h2 : |b.im - c| ≤ 6 := hb
      linarith
    have h2 {p : ℂ × ℂ} (hp : p ∈ closedBall b (3 / 4) ×ˢ closedBall (0 : ℂ) (7 / 8)) :
        |p.1.im| ≤ |b.im| + 3 / 4 := by
      have h2 := (abs_im_le_norm (p.1 - b)).trans (mem_closedBall_iff_norm.1 hp.1)
      have h3 := abs_sub_abs_le_abs_sub p.1.im b.im
      rw [sub_im] at h2
      linarith
    have h3 : IntegrableOn e (closedBall b (3 / 4) ×ˢ closedBall 0 (7 / 8)) :=
      (hec.mono fun p hp => ⟨by linarith [h2 hp], by
        linarith [mem_closedBall_zero_iff.1 hp.2]⟩).integrableOn_compact
          ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    refine ⟨h3.indicator hV, ?_⟩
    by_cases h4 : 2 ≤ |b.im|
    · refine ((setIntegral_mono (h3.indicator hV) h3 fun p => ?_).trans
        (integral_energy_le h (by linarith) h4)).trans (le_abs_self D)
      exact indicator_le_self' (fun p _ => he0 p) p
    · rw [setIntegral_eq_zero_of_forall_eq_zero fun p hp => indicator_of_notMem (fun h5 => ?_) e]
      · exact abs_nonneg D
      · have h6 : 3 ≤ |p.1.im| := h5
        linarith [h2 hp]
  have hbm (S : ℝ) : MeasurableSet (box ⟨r, c⟩ S) := (isCompact_box _ _).measurableSet
  have h0 {p : ℂ × ℂ} (hp : p ∉ box ⟨r, c⟩ T) : p ∉ tsupport (cutoff r ψ T) := fun h =>
    hp (tsupport_cutoff_subset hψ hT0 h)
  have hbT : box ⟨r, c⟩ T ⊆ box ⟨r, c⟩ (2 * T) := fun p hp =>
    ⟨⟨hp.1.1.trans (by linarith), hp.1.2⟩, hp.2⟩
  obtain ⟨hJ', hJ2⟩ := hinv ⟨r, c⟩ (2 * T) (by positivity)
  set X : ℂ × ℂ → ℝ := (box ⟨r, c⟩ (2 * T)).indicator fun p => ‖p.2‖⁻¹
  have hX : Integrable X := (integrable_indicator_iff (hbm _)).2 hJ'
  have hX0 (p : ℂ × ℂ) : 0 ≤ X p := indicator_nonneg (fun p _ => by positivity) p
  have hX1 : ∫ p, X p ≤ c₁ * (2 * T) := (integral_indicator (hbm _)).trans_le hJ2
  refine ⟨hint hT0 hec, ?_, ?_⟩
  · have h1 : ∫ p, cutoff r ψ T p * e p ≤ ∫ p, K * κ * X p := by
      refine integral_mono_ae (hint hT0 hec) (hX.const_mul _) (ae_snd_ne_zero.mono fun p hp => ?_)
      by_cases hpb : p ∈ box ⟨r, c⟩ T
      · have hpz := mem_closedBall_zero_iff.1 hpb.2
        have h1 := (hE p (him hpb.1) hpz hp).1
        have hXp : X p = ‖p.2‖⁻¹ := indicator_of_mem (hbT hpb) _
        have h2 : 1 ≤ ‖p.2‖⁻¹ := (one_le_inv₀ (norm_pos_iff.2 hp)).2 (by linarith)
        beta_reduce
        rw [hXp]
        exact (mul_le_of_le_one_left (he0 p) (cutoff_le_one hψ)).trans
          (h1.trans (le_mul_of_one_le_right (by positivity) h2))
      · beta_reduce
        rw [image_eq_zero_of_notMem_tsupport (h0 hpb), zero_mul]
        exact mul_nonneg (by positivity) (hX0 p)
    rw [integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hX1 (by positivity : 0 ≤ K * κ)
    have h3 : 0 ≤ (400 + 100 * K + (2 * (K * c₁) + 400 * (N * K * c₁) + 12000 * (N * K) +
      2 * c₁)) * κ * T := by positivity
    have h4 : (400 + 100 * K + R) * κ * T = (400 + 100 * K + (2 * (K * c₁) + 400 * (N * K * c₁) +
        12000 * (N * K) + 2 * c₁)) * κ * T + K * κ * (c₁ * (2 * T)) := by
      rw [hR]
      ring
    rw [h4]
    linarith
  let g (p : ℂ × ℂ) : ℝ := κ * (rayLength k p * (rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)))
  let f (p : ℂ × ℂ) : ℝ := k p.1.im * MovingField.curvature A 2 3 p
  have hf : ContinuousOn f U := (hk.contDiff.continuous.comp
    (continuous_im.comp continuous_fst)).continuousOn.mul fun p hp => (contDiffAt_curvature
      (hsol.contDiffOn_form.contDiffAt (hUo.mem_nhds hp)) 2 3).continuousAt.continuousWithinAt
  have hg : ContinuousOn g U :=
    continuousOn_const.mul ((continuous_rayLength hk.contDiff).continuousOn.mul hd)
  -- Stokes' theorem
  have h1 := integral_mul_add_le (δ := δ) hκ0 hUo hsol hk.contDiff (fun p hp => ⟨by
      rw [← iteratedDeriv_one]
      exact (hk.abs_iteratedDeriv_le _ hp.1 _ (by norm_num)).trans (by linarith),
        hk.abs_iteratedDeriv_le _ hp.1 _ (by norm_num)⟩) (contDiff_cutoff (r := r) (T := T) hψ)
    ((isCompact_box _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_cutoff_subset hψ hT0))
    ((tsupport_cutoff_subset hψ hT0).trans (hbU T)) fun p => cutoff_nonneg hψ
  have h2 : ∫ p, cutoff r ψ T p * (g p + f p) =
      (∫ p, cutoff r ψ T p * g p) + ∫ p, cutoff r ψ T p * f p := by
    rw [← integral_add (hint hT0 hg) (hint hT0 hf)]
    exact integral_congr_ae (.of_forall fun p => mul_add _ _ _)
  change ∫ p, cutoff r ψ T p * (g p + f p) ≤ _ at h1
  rw [h2] at h1
  -- the flux
  have h3 : -(K * (44 * T)) ≤ ∫ p, cutoff r ψ T p * f p := by
    have h3 : ∫ p, cutoff r ψ T p * f p = ∫ x : ℂ, timeBump (T⁻¹ * (x.re - r)) * ψ x.im *
        (k x.im * ∫ z, fibreBump z * MovingField.curvature A 2 3 (x, z)) := by
      refine (integral_prod _ (hint hT0 hf)).trans (integral_congr_ae (.of_forall fun x => ?_))
      simp only [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [cutoff, f]
      ring
    have h4 : ∫ x, (base ⟨r, c⟩ T).indicator (fun _ => K) x = K * (44 * T) := by
      rw [integral_indicator (isClosed_base _ _).measurableSet, setIntegral_const, measureReal_def,
        volume_base _ hT0.le, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
    rw [h3, ← h4]
    refine neg_le_of_abs_le ?_
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_indicator_iff
      (isClosed_base _ _).measurableSet).2 (integrableOn_const (by
        rw [volume_base _ hT0.le]
        exact ENNReal.ofReal_ne_top))) (.of_forall fun x => ?_)
    by_cases hx : x ∈ base ⟨r, c⟩ T
    · have h5 := him hx
      have h6 := hk.abs_iteratedDeriv_le x.im (by linarith) 0 (by norm_num)
      rw [iteratedDeriv_zero] at h6
      have h7 := hflux x (by linarith)
      have h8 : 0 ≤ timeBump (T⁻¹ * (x.re - r)) * ψ x.im := mul_nonneg timeBump.nonneg (hψ.nonneg _)
      have h9 : timeBump (T⁻¹ * (x.re - r)) * ψ x.im ≤ 1 :=
        mul_le_one₀ timeBump.le_one (hψ.nonneg _) (hψ.le_one _)
      rw [indicator_of_mem hx, norm_mul, Real.norm_of_nonneg h8, norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (by positivity) h9).trans ?_
      exact (mul_le_mul (h6.trans (by linarith : δ ≤ 1)) h7 (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    · rw [indicator_of_notMem hx, time_mul_eq_zero hψ hT0 hx, zero_mul, norm_zero]
  -- the terms with the derivatives of the cut-off functions
  have hS (p : ℂ × ℂ) : 0 ≤ ∑ i, ∑ j, |MovingField.curvature A i j p| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM0 {S : ℝ} (p : ℂ × ℂ) : 0 ≤ cutoff r ψ S p * e p := mul_nonneg (cutoff_nonneg hψ) (he0 p)
  set E : ℂ × ℂ → ℝ := (box ⟨r, c⟩ T).indicator (V.indicator e)
  have hE' : Integrable E := (integrable_indicator_iff (hbm _)).2 hI.1
  have hE1 : ∫ p, E p ≤ 120 * T * |D| := (integral_indicator (hbm _)).trans_le hI.2
  have hE0 (p : ℂ × ℂ) : 0 ≤ E p := indicator_nonneg (fun p _ => hV0 p) p
  have hm₁ := hint hT0 hec
  have hm₂ := hint (S := 2 * T) (by positivity) hec
  have h4 : ∫ p, (‖fderiv ℝ (cutoff r ψ T) p‖ * (‖p.2‖ * (|k p.1.im| + ‖p.2‖)) +
      cutoff r ψ T p * (δ * ‖p.2‖ ^ 2)) * ∑ i, ∑ j, |MovingField.curvature A i j p| ≤
        N / T * K * ((∫ p, X p) + ∫ p, cutoff r ψ (2 * T) p * e p) +
          N * K * ((∫ p, X p) + ε * ∫ p, E p) +
            δ * K * ((∫ p, X p) + ∫ p, cutoff r ψ T p * e p) := by
    have i1 : Integrable fun p => X p + cutoff r ψ (2 * T) p * e p := hX.add hm₂
    have i2 : Integrable fun p => X p + ε * E p := hX.add (hE'.const_mul ε)
    have i3 : Integrable fun p => X p + cutoff r ψ T p * e p := hX.add hm₁
    have i12 : Integrable fun p => N / T * K * (X p + cutoff r ψ (2 * T) p * e p) +
      N * K * (X p + ε * E p) := (i1.const_mul _).add (i2.const_mul _)
    rw [← integral_const_mul ε, ← integral_add hX hm₂, ← integral_add hX (hE'.const_mul ε),
      ← integral_add hX hm₁, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _), ← integral_add i12 (i3.const_mul _)]
    refine integral_mono_of_nonneg (.of_forall fun p => mul_nonneg (add_nonneg (mul_nonneg
      (norm_nonneg _) (by positivity)) (mul_nonneg (cutoff_nonneg hψ) (by positivity))) (hS p))
        (i12.add (i3.const_mul _)) (ae_snd_ne_zero.mono fun p hp => ?_)
    by_cases hpb : p ∈ box ⟨r, c⟩ T
    · obtain ⟨-, -, h6, h7, h7'⟩ := hE p (him hpb.1) (mem_closedBall_zero_iff.1 hpb.2) hp
      have hXp : X p = ‖p.2‖⁻¹ := indicator_of_mem (hbT hpb) _
      have hSp := hS p
      set S := ∑ i, ∑ j, |MovingField.curvature A i j p|
      set W := ‖p.2‖ * (|k p.1.im| + ‖p.2‖) with hW
      have hWS : 0 ≤ W * S := mul_nonneg (by positivity) hSp
      have h8 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x * (W * S) ≤ K * (X p + x * e p) := by
        have h8 := mul_le_mul_of_nonneg_left h6 hx0
        have h9 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hX0 p) hx1) hK.le
        rw [← hXp] at h8
        linarith
      have h9 : ‖fderiv ℝ (cutoff r ψ T) p‖ * (W * S) ≤
          N / T * K * (X p + cutoff r ψ (2 * T) p * e p) + N * K * (X p + ε * E p) := by
        have h9 := mul_le_mul_of_nonneg_left (h8 (cutoff_nonneg hψ (r := r) (T := 2 * T) (p := p))
          (cutoff_le_one hψ)) (by positivity : 0 ≤ N / T)
        have h10 : 0 ≤ N * K * (ε * E p) := mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (hE0 p))
        rcases lt_or_ge |p.1.im| 3 with h12 | h12
        · rcases lt_or_ge ‖p.2‖ (1 / 2) with h13 | h13
          · have h11 := mul_le_mul_of_nonneg_right ((hcut (r := r) hψ hT0).2 h12 h13) hWS
            have h14 : 0 ≤ N * K * X p := mul_nonneg (by positivity) (hX0 p)
            linarith
          · have h11 := mul_le_mul_of_nonneg_right (hcut (r := r) (p := p) hψ hT0).1 hWS
            have h14 := mul_le_mul_of_nonneg_left (h7 h13) hN.le
            rw [← hXp] at h14
            linarith
        · have h11 := mul_le_mul_of_nonneg_right (hcut (r := r) (p := p) hψ hT0).1 hWS
          have h14 := mul_le_mul_of_nonneg_left (h7' (hk1 _ (by linarith) (hbU T hpb).1)) hN.le
          have hEp : E p = e p := (indicator_of_mem hpb _).trans (indicator_of_mem (s := V) h12 _)
          rw [← hXp, ← hEp] at h14
          linarith
      have h10 : cutoff r ψ T p * (δ * ‖p.2‖ ^ 2) * S ≤
          δ * K * (X p + cutoff r ψ T p * e p) := by
        have h10 := mul_le_mul_of_nonneg_left (h8 (cutoff_nonneg hψ (r := r) (T := T) (p := p))
          (cutoff_le_one hψ)) hδ0
        have h11 : ‖p.2‖ ^ 2 ≤ W := by
          rw [hW, mul_add, ← sq]
          exact le_add_of_nonneg_left (by positivity)
        have h12 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h11 hSp)
          (mul_nonneg hδ0 (cutoff_nonneg hψ (r := r) (T := T) (p := p)))
        linarith
      linarith
    · have h6 : 0 ≤ cutoff r ψ (2 * T) p * e p := hM0 p
      have h7 : 0 ≤ X p := hX0 p
      have h8 : 0 ≤ E p := hE0 p
      beta_reduce
      rw [fderiv_of_notMem_tsupport ℝ (h0 hpb), image_eq_zero_of_notMem_tsupport (h0 hpb),
        norm_zero, zero_mul, zero_mul, add_zero, zero_mul, zero_mul]
      positivity
  have h5 : ∫ p, cutoff r ψ T p * e p ≤ (∫ p, cutoff r ψ T p * g p) + K * ∫ p, X p := by
    rw [← integral_const_mul, ← integral_add (hint hT0 hg) (hX.const_mul K)]
    refine integral_mono_ae hm₁ ((hint hT0 hg).add (hX.const_mul K))
      (ae_snd_ne_zero.mono fun p hp => ?_)
    by_cases hpb : p ∈ box ⟨r, c⟩ T
    · have h6 := mul_le_mul_of_nonneg_left (hE p (him hpb.1)
        (mem_closedBall_zero_iff.1 hpb.2) hp).2.1 (cutoff_nonneg hψ (r := r) (T := T) (p := p))
      have hXp : X p = ‖p.2‖⁻¹ := indicator_of_mem (hbT hpb) _
      have h7 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hX0 p)
        (cutoff_le_one hψ (r := r) (T := T) (p := p))) hK.le
      rw [← hXp] at h6
      change _ ≤ cutoff r ψ T p * (g p + _) at h6
      linarith
    · beta_reduce
      rw [image_eq_zero_of_notMem_tsupport (h0 hpb), zero_mul, zero_mul, zero_add]
      exact mul_nonneg hK.le (hX0 p)
  set I₀ := ∫ p, X p
  set I₁ := ∫ p, E p
  set M₁ := ∫ p, cutoff r ψ T p * e p
  set M₂ := ∫ p, cutoff r ψ (2 * T) p * e p
  have hM₁ : 0 ≤ M₁ := integral_nonneg hM0
  have hM₂ : 0 ≤ M₂ := integral_nonneg hM0
  have hI₀ : 0 ≤ I₀ := integral_nonneg hX0
  have h6 : ε * I₁ ≤ 120 * T := by
    have h6 := mul_le_mul_of_nonneg_left hE1 (by positivity : 0 ≤ ε)
    have h7 := mul_le_mul_of_nonneg_left hεD (by positivity : 0 ≤ 120 * T)
    linarith
  have h7 : N / T * K * I₀ ≤ 2 * (N * K * c₁) * T := by
    have h7 := mul_le_mul_of_nonneg_left hX1 (by positivity : 0 ≤ N / T * K)
    have h8 : N / T * K * (c₁ * (2 * T)) = 2 * (N * K * c₁) := by field_simp
    have h9 : 2 * (N * K * c₁) ≤ 2 * (N * K * c₁) * T := le_mul_of_one_le_right (by positivity) hT
    linarith
  have h8 : N * K * (I₀ + ε * I₁) ≤ N * K * (c₁ * (2 * T) + 120 * T) := by gcongr
  have h9 := mul_le_mul_of_nonneg_right hδK hM₁
  have h10 := mul_le_mul_of_nonneg_right hδK hI₀
  have h11 := mul_le_mul_of_nonneg_left hX1 hK.le
  have h12 : 100 * (N / T * K * M₂) ≤ (400 + 100 * K + R) / T * M₂ := by
    have h12 : 100 * (N * K) ≤ 400 + 100 * K + R := by
      have : 0 ≤ 4 * (K * c₁) + 400 * (N * K * c₁) + 11900 * (N * K) + 2 * c₁ := by positivity
      linarith
    calc _ = 100 * (N * K) / T * M₂ := by ring
      _ ≤ _ := by gcongr
  have h13 : 0 ≤ K * T := by positivity
  have h14 : (400 + 100 * K + R) * T = 400 * T + 100 * (K * T) + 4 * (K * c₁ * T) +
      400 * (N * K * c₁ * T) + 12000 * (N * K * T) + 2 * (c₁ * T) := by
    rw [hR]
    ring
  rw [h14]
  linarith

/-- **The energy at the first scale** is bounded by one constant for all fields. -/
theorem exists_integral_le_of_isNearRay : ∃ D₀ δ : ℝ, 0 < D₀ ∧ 0 < δ ∧ ∀ D k₁ : ℝ, 0 < k₁ →
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ {L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, K ≤ κ → IsFlatProfile δ L k →
      (∀ t, 1 ≤ |t| → |t| < L → k₁ ≤ |k t|) →
      (∀ s : ℝ, IsNearRay D η L κ k (zoomForm s 1 A) (zoomSection s 1 α) (zoomSection s 1 β)) →
        |b.im| ≤ L - 8 → ∫ p in ball b (1 / 4) ×ˢ ball 0 (1 / 2),
          κ * (rayLength k p * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) ≤ D₀ / 64 := by
  obtain ⟨M, hM, hψ⟩ := exists_isHeight
  obtain ⟨C, hC, H⟩ := exists_integral_cutoff_le hM
  have hC0 : 0 < C := by linarith
  refine ⟨64 * ((2 * C + 1) * (8 * C)), C⁻¹, by positivity, by positivity, fun D k₁ hk₁ => ?_⟩
  obtain ⟨η, K, hη, hK, H⟩ := H D k₁ hk₁
  refine ⟨η, K, hη, hK, fun {L κ k α β A b} hκ hk hk1 h hb => ?_⟩
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨c, ψ, hc, hψ, hψ1⟩ := hψ b.im
  have H {T : ℝ} (hT : 1 ≤ T) := H hκ (mul_inv_cancel₀ hC0.ne').le hk hk1 h (r := b.re)
    (hc.trans hb) hψ hT
  have step (n : ℕ) : ∀ T, 8 * C ≤ T → ∫ p, cutoff b.re ψ T p * energy κ k α β p ≤
      2 * C * T + (1 / 4) ^ n * (C * κ) * T := by
    induction n with
    | zero =>
      intro T hT
      have h1 := (H (T := T) (by linarith)).2.1
      have h3 : 0 ≤ 2 * C * T := mul_nonneg (by positivity) (by linarith)
      linarith
    | succ n ih =>
      intro T hT
      have hT0 : 0 < T := by linarith
      have h1 := (H (T := T) (by linarith)).2.2
      have h2 := ih (2 * T) (by linarith)
      have h3 : C / T ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hT0 (by norm_num)]
        linarith
      have h4 : 0 ≤ ∫ p, cutoff b.re ψ (2 * T) p * energy κ k α β p :=
        integral_nonneg fun p => mul_nonneg (cutoff_nonneg hψ) (energy_nonneg hκ0)
      have h5 := mul_le_mul_of_nonneg_right h3 h4
      have h6 : 0 ≤ C * T := by positivity
      rw [pow_succ]
      linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (C * κ + 1)⁻¹)
    (by norm_num : (1 / 4 : ℝ) < 1)
  have h1 := step n (8 * C) le_rfl
  have h2 : (1 / 4) ^ n * (C * κ) ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_right hn.le (by positivity : 0 ≤ C * κ + 1)
    rw [inv_mul_cancel₀ (by positivity)] at h2
    have h3 : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 8 * C)
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  refine le_trans ?_ (h1.trans (by linarith))
  rw [← integral_indicator (measurableSet_ball.prod measurableSet_ball)]
  refine integral_mono_of_nonneg (.of_forall fun p => indicator_nonneg
    (fun p _ => energy_nonneg hκ0) p) (H (by linarith)).1 (.of_forall fun p => ?_)
  refine indicator_le' (g := fun p => cutoff b.re ψ (8 * C) p * energy κ k α β p) (fun p hp => ?_)
    (fun p _ => mul_nonneg (cutoff_nonneg hψ) (energy_nonneg hκ0)) p
  have h4 := mem_ball_iff_norm.1 hp.1
  have h5 := (abs_re_le_norm _).trans h4.le
  have h6 := (abs_im_le_norm _).trans h4.le
  rw [sub_re] at h5
  rw [sub_im] at h6
  have h7 : (8 * C)⁻¹ * (p.1.re - b.re) ∈ closedBall (0 : ℝ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs, inv_mul_le_iff₀ (by positivity)]
    linarith
  rw [cutoff, timeBump.one_of_mem_closedBall h7, hψ1 _ (by linarith),
    fibreBump.one_of_mem_closedBall (closedBall_subset_closedBall (by norm_num [fibreBump])
      (ball_subset_closedBall hp.2)), one_mul, one_mul, one_mul]
  exact le_rfl

end SeibergWitten.FlatRay
