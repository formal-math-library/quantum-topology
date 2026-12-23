/-
The neck between a point of concentration and its bubble.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleScale
import Canon.Lemmas.Symplectic.GromovCompactness.Neck

/-!
# The neck of a bubble

Outside the chosen squares the neck carries less than the threshold of the neck lemma, so its
middle carries arbitrarily little and has arbitrarily small image: no energy is lost, and the
image shrinks to the value of the outer limit at the origin.

## Main results

* `Symplectic.GromovCompactness.IsCurveSetting.exists_neck_threshold`: the threshold.
* `Symplectic.GromovCompactness.IsBubbleSeq.exists_eventually_neck`: the middle of the neck.
* `Symplectic.GromovCompactness.IsBubbleSeq.exists_eventually_sub_le`: no loss.
* `Symplectic.GromovCompactness.IsBubbleSeq.exists_neck_image`: the image shrinks to `w 0`.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The amount `q` is a threshold of the neck lemma: annuli carrying less have middle parts of
arbitrarily little energy and small image. -/
def IsNeckThreshold (L : Set X) (e : X → W) (Ω : X → W →L[ℝ] W →L[ℝ] ℝ)
    (J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (q : ℝ) :
    Prop :=
  ∀ η > 0, ∃ Λ > 1, ∀ (i : Option ℕ) (S D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X) (c : ℝ × ℝ) (r R : ℝ),
    IsCurveSide S → IsHolomorphicOn L (J i) S D v → IsNeckCentre S c R → 0 < r →
    neckAnnulus c r R ⊆ D → energyOn Ω e S v (neckAnnulus c r R) < ENNReal.ofReal q →
    energyOn Ω e S v (neckAnnulus c (Λ * r) (R / Λ)) ≤ ENNReal.ofReal η ∧
    ∀ z ∈ neckAnnulus c (Λ * r) (R / Λ) ∩ S, ∀ z' ∈ neckAnnulus c (Λ * r) (R / Λ) ∩ S,
      ‖e (v z') - e (v z)‖ ≤ η

variable {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- A setting has a positive threshold. -/
theorem IsCurveSetting.exists_neck_threshold (h : IsCurveSetting L e Ω J) :
    ∃ q > 0, IsNeckThreshold L e Ω J q :=
  h.exists_neck

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A threshold serves a reindexed family. -/
theorem IsNeckThreshold.comp {q : ℝ} (hq : IsNeckThreshold L e Ω J q) (φ : ℕ → ℕ) :
    IsNeckThreshold L e Ω (J ∘ Option.map φ) q := fun η hη =>
  (hq η hη).imp fun _ hΛ => ⟨hΛ.1, fun i => hΛ.2 (Option.map φ i)⟩

variable {S : Set (ℝ × ℝ)} {ρ : ℝ} {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X} {m κ q : ℝ}
  {p : ℕ → ℝ × ℝ} {δ : ℕ → ℝ}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- An admissible centre is a centre of necks of every radius. -/
theorem IsCurveSide.isNeckCentre (hS : IsCurveSide S) {c : ℝ × ℝ} (hc : c ∈ scalingCentres S)
    (R : ℝ) : IsNeckCentre S c R := by
  rcases hS with rfl | rfl
  · exact Or.inr (by simp)
  · rw [scalingCentres_halfPlane] at hc
    exact Or.inl ⟨rfl, hc⟩

omit [FiniteDimensional ℝ E] in
/-- **The middle of the neck** carries little energy and has small image. -/
theorem IsBubbleSeq.exists_eventually_neck (h : IsBubbleSeq L e Ω J S ρ v w m)
    (hq : IsNeckThreshold L e Ω J q) (hκ : κ < q)
    (hsc : IsConcentrationScale (fun n => energyMeasure Ω e S (ball 0 ρ) (v n)) (scalingCentres S)
      0 m (m - κ) p δ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∃ b₀ > 0, ∀ b ∈ Ioc 0 b₀, ∀ᶠ n in atTop, neckAnnulus (p n) (R * δ n) b ⊆ ball 0 ρ ∧
      (energyMeasure Ω e S (ball 0 ρ) (v n)).real (neckAnnulus (p n) (R * δ n) b) ≤ η ∧
      ∀ z ∈ neckAnnulus (p n) (R * δ n) b ∩ S, ∀ z' ∈ neckAnnulus (p n) (R * δ n) b ∩ S,
        ‖e (v n z') - e (v n z)‖ ≤ η := by
  have := h.isFiniteMeasure
  have hκ0 : 0 < κ := by linarith [hsc.lt]
  obtain ⟨ε, hε, hann⟩ := hsc.eventually_real_annulus_le (half_pos (sub_pos.2 hκ))
  obtain ⟨Λ, hΛ, hneck⟩ := hq η hη
  set R₁ := min ε (ρ / 4) with hR₁
  have hR₁0 : 0 < R₁ := lt_min hε (by linarith [h.pos])
  refine ⟨Λ, R₁ / Λ, div_pos hR₁0 (by linarith), fun b hb => ?_⟩
  filter_upwards [hann, hsc.tendsto_radius.eventually_le_const hR₁0,
    eventually_affine_mem_ball hsc.tendsto_center (tendsto_const_nhds (x := (0 : ℝ)))
      (by linarith [h.pos] : 0 < ρ / 4) 0 0] with n hn hδ hp
  have hδ0 := hsc.radius_pos n
  have hp' : ‖p n‖ < ρ / 4 := by simpa using hp (mem_closedBall_self le_rfl)
  have hsub : neckAnnulus (p n) (δ n) R₁ ⊆ ball 0 ρ := fun z hz => by
    rw [mem_neckAnnulus, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    linarith [hz.2, min_le_right ε (ρ / 4), norm_sub_norm_le z (p n), h.pos]
  have hm : MeasurableSet (neckAnnulus (p n) (δ n) R₁) :=
    measurableSet_closedBall.diff measurableSet_ball
  set μ := energyMeasure Ω e S (ball 0 ρ) (v n) with hμ
  have hE : energyOn Ω e S (v n) (neckAnnulus (p n) (δ n) R₁) < ENNReal.ofReal q := by
    rw [← energyMeasure_apply_of_subset (v n) hm hsub, ← hμ,
      ← ofReal_measureReal (measure_ne_top μ _), ENNReal.ofReal_lt_ofReal_iff (hκ0.trans hκ)]
    have h1 : neckAnnulus (p n) (δ n) R₁ ⊆
        (closedBall (p n) ε \ closedBall (p n) (δ n)) ∪ sphere (p n) (δ n) := fun z hz => by
      rw [mem_neckAnnulus] at hz
      rcases eq_or_lt_of_le hz.1 with heq | hlt
      · exact Or.inr heq.symm
      · exact Or.inl ⟨hz.2.trans (min_le_left _ _), fun hle => absurd hlt (not_lt.2 hle)⟩
    have h2 := (measureReal_mono (μ := μ) h1).trans (measureReal_union_le _ _)
    rw [show μ.real (sphere (p n) (δ n)) = 0 by
      simp [measureReal_def, hμ, energyMeasure_sphere], sub_sub_cancel] at *
    linarith
  obtain ⟨hen, him⟩ := hneck (some n) S _ (v n) (p n) (δ n) R₁ h.side (h.holomorphic n)
    (h.side.isNeckCentre (hsc.mem n) _) hδ0 hsub hE
  have hss : neckAnnulus (p n) (Λ * δ n) b ⊆ neckAnnulus (p n) (Λ * δ n) (R₁ / Λ) :=
    neckAnnulus_subset le_rfl hb.2
  have hss' : neckAnnulus (p n) (Λ * δ n) b ⊆ ball 0 ρ := by
    refine hss.trans ((neckAnnulus_subset ?_ ?_).trans hsub)
    · exact le_mul_of_one_le_left hδ0.le hΛ.le
    · exact div_le_self hR₁0.le hΛ.le
  refine ⟨hss', ?_, fun z hz z' hz' => him z ⟨hss hz.1, hz.2⟩ z' ⟨hss hz'.1, hz'.2⟩⟩
  rw [measureReal_def, hμ,
    energyMeasure_apply_of_subset (v n)
      (show MeasurableSet (neckAnnulus (p n) (Λ * δ n) b) from
        measurableSet_closedBall.diff measurableSet_ball) hss']
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((lintegral_mono_set
    (inter_subset_inter_right _ hss)).trans hen)).trans_eq (ENNReal.toReal_ofReal hη.le)

omit [FiniteDimensional ℝ E] in
/-- **No energy is lost.** -/
theorem IsBubbleSeq.exists_eventually_sub_le (h : IsBubbleSeq L e Ω J S ρ v w m)
    (hq : IsNeckThreshold L e Ω J q) (hκ : κ < q)
    (hsc : IsConcentrationScale (fun n => energyMeasure Ω e S (ball 0 ρ) (v n)) (scalingCentres S)
      0 m (m - κ) p δ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ R' ≥ R, ∀ᶠ n in atTop, m - η ≤
      (rescale (p n) (δ n) (energyMeasure Ω e S (ball 0 ρ) (v n))).real (closedBall 0 R') := by
  have := h.isFiniteMeasure
  obtain ⟨R, b, hb, hneck⟩ := h.exists_eventually_neck hq hκ hsc (half_pos hη)
  refine ⟨R, fun R' hR' => ?_⟩
  filter_upwards [hneck b ⟨hb, le_rfl⟩, hsc.eventually_le_real_closedBall (half_pos hη) hb]
    with n hn hfull
  have hδ := hsc.radius_pos n
  rw [rescale_real_closedBall _ _ hδ, smul_zero, add_zero]
  have hsub : closedBall (p n) b ⊆
      closedBall (p n) (δ n * R') ∪ neckAnnulus (p n) (R * δ n) b := fun z hz => by
    rcases le_or_gt (dist z (p n)) (δ n * R') with hd | hd
    · exact Or.inl hd
    · refine Or.inr (mem_neckAnnulus.2 ⟨le_trans ?_ hd.le, hz⟩)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hR' hδ.le
  linarith [(measureReal_mono (μ := energyMeasure Ω e S (ball 0 ρ) (v n)) hsub).trans
    (measureReal_union_le _ _), hn.2.1]

omit [FiniteDimensional ℝ E] in
/-- **The image of the neck shrinks to the value of the outer limit.** -/
theorem IsBubbleSeq.exists_neck_image (h : IsBubbleSeq L e Ω J S ρ v w m) (he : Continuous e)
    (hq : IsNeckThreshold L e Ω J q) (hκ : κ < q)
    (hsc : IsConcentrationScale (fun n => energyMeasure Ω e S (ball 0 ρ) (v n)) (scalingCentres S)
      0 m (m - κ) p δ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∃ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S, R * δ n ≤ dist x (p n) → dist x (p n) ≤ ε →
      dist (e (v n x)) (e (w 0)) ≤ η := by
  obtain ⟨R, b₀, hb₀, hneck⟩ := h.exists_eventually_neck hq hκ hsc (div_pos hη three_pos)
  have h0 : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) ρ ∩ S :=
    ⟨mem_ball_self h.pos, by rcases h.side with hS | hS <;> simp [hS, halfPlane]⟩
  have hw : ContinuousWithinAt (fun z => e (w z)) (ball 0 ρ ∩ S) 0 :=
    (he.comp_continuousOn h.limit.contMDiffOn.continuousOn) 0 h0
  obtain ⟨d, hd, hwd⟩ := Metric.continuousWithinAt_iff.1 hw (η / 3) (div_pos hη three_pos)
  set b := min b₀ (min d ρ) with hb
  have hb0 : 0 < b := lt_min hb₀ (lt_min hd h.pos)
  set x₀ : ℝ × ℝ := (b / 2, 0) with hx₀
  have hx₀n : ‖x₀‖ = b / 2 := by
    simp [hx₀, Prod.norm_def, abs_of_pos hb0, (half_pos hb0).le]
  have hx₀S : x₀ ∈ S := by
    rcases h.side with hS | hS
    · simp [hS]
    · simp [hS, halfPlane, hx₀, (half_pos hb0).le]
  have hx₀ρ : x₀ ∈ ball (0 : ℝ × ℝ) ρ := by
    rw [mem_ball_zero_iff, hx₀n]
    linarith [(min_le_right b₀ (min d ρ)).trans (min_le_right d ρ)]
  have hlim : Tendsto (fun n => e (v n x₀)) atTop (𝓝 (e (w x₀))) := by
    have h1 := ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) W).continuous.tendsto _).comp
      ((h.tendsto 0).tendsto_at (show x₀ ∈ (ball (0 : ℝ × ℝ) ρ \ {0}) ∩ S from
        ⟨⟨hx₀ρ, fun h0' => by rw [mem_singleton_iff.1 h0', norm_zero] at hx₀n; linarith⟩, hx₀S⟩))
    simpa [Function.comp_def, iteratedFDerivWithin_zero_eq_comp] using h1
  refine ⟨R, b, hb0, ?_⟩
  have hdist : Tendsto (fun n => dist x₀ (p n)) atTop (𝓝 (b / 2)) := by
    simpa [hx₀n] using (tendsto_const_nhds (x := x₀)).dist hsc.tendsto_center
  have hrad : Tendsto (fun n => R * δ n) atTop (𝓝 0) := by
    simpa using hsc.tendsto_radius.const_mul R
  filter_upwards [hneck b ⟨hb0, min_le_left _ _⟩,
    Metric.tendsto_nhds.1 hlim _ (div_pos hη three_pos),
    hdist.eventually_le_const (half_lt_self hb0),
    hdist.eventually_const_le (show b / 4 < b / 2 by linarith),
    hrad.eventually_le_const (show 0 < b / 4 by positivity)] with n hn hv hle hge hR x hx hxR hxb
  have h1 := hn.2.2 x ⟨mem_neckAnnulus.2 ⟨hxR, hxb⟩, hx⟩ x₀
    ⟨mem_neckAnnulus.2 ⟨hR.trans hge, hle⟩, hx₀S⟩
  have h2 : dist (e (w x₀)) (e (w 0)) < η / 3 := hwd ⟨hx₀ρ, hx₀S⟩ (by
    rw [dist_zero_right, hx₀n]
    linarith [(min_le_right b₀ (min d ρ)).trans (min_le_left d ρ)])
  rw [← dist_eq_norm, dist_comm] at h1
  linarith [dist_triangle4 (e (v n x)) (e (v n x₀)) (e (w x₀)) (e (w 0))]

end Symplectic.GromovCompactness
