/-
A small translation of the time sets the clock.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Clock

/-!
# Setting the clock

Let `b` measure the time of fields near `φ`. A field `φ'` that is close to `φ` has a small translate
with a given integral of `|φ'|²` against `b`.

## Main results

* `SeibergWitten.VortexSurface.IsTestField.hasDerivAt_integral_translate`: integrals against
  translates.
* `SeibergWitten.VortexSurface.IsTestField.integral_deriv_mul`: integration by parts.
* `SeibergWitten.VortexSurface.IsClock.exists_integral_eq`: a small translate sets the clock.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he in
/-- **Integrals of a test field against the translates of a function** in the time. -/
theorem IsTestField.hasDerivAt_integral_translate {Ω : Set (ℝ × Y)} {b : ℝ → Y → ℝ}
    (hb : IsTestField Ω b) {ψ : ℝ × Y → ℝ} (hψ : Continuous ψ) (s : ℝ) :
    HasDerivAt
      (fun s => ∫ p : ℝ × Y, b p.1 p.2 * ψ (p.1 + s, p.2) ∂(volume.prod (frameVolume e)))
      (-∫ p : ℝ × Y, deriv (fun t => b t p.2) p.1 * ψ (p.1 + s, p.2)
        ∂(volume.prod (frameVolume e))) s := by
  have := isFiniteMeasure_frameVolume he
  have hT (s : ℝ) (F : ℝ × Y → ℝ) : ∫ p : ℝ × Y, F (p.1 + s, p.2) ∂(volume.prod (frameVolume e)) =
      ∫ p, F p ∂(volume.prod (frameVolume e)) :=
    ((measurePreserving_add_right volume s).prod (MeasurePreserving.id _)).integral_comp
      ((MeasurableEquiv.addRight s).prodCongr (MeasurableEquiv.refl Y)).measurableEmbedding F
  have h1 (s : ℝ) : ∫ p : ℝ × Y, b p.1 p.2 * ψ (p.1 + s, p.2) ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, b (p.1 - s) p.2 * ψ p ∂(volume.prod (frameVolume e)) := by
    simpa using hT s fun p => b (p.1 - s) p.2 * ψ p
  have h2 : -∫ p : ℝ × Y, deriv (fun t => b t p.2) p.1 * ψ (p.1 + s, p.2)
      ∂(volume.prod (frameVolume e)) =
        ∫ p : ℝ × Y, -(deriv (fun t => b t p.2) (p.1 - s) * ψ p)
          ∂(volume.prod (frameVolume e)) := by
    rw [integral_neg]
    simpa using hT s fun p => deriv (fun t => b t p.2) (p.1 - s) * ψ p
  rw [funext h1, h2]
  have hd : IsTestField Ω fun t y => deriv (fun t => b t y) t := by
    simpa only [pathDeriv_unit_zero] using hb.pathDeriv he (unit 0)
  have hc {f : ℝ → Y → ℝ} (hf : IsTestField Ω f) (s : ℝ) :
      Continuous fun p : ℝ × Y => f (p.1 - s) p.2 * ψ p :=
    (hf.1.continuous.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).mul hψ
  have hK : IsCompact ((fun q : ℝ × (ℝ × Y) => (q.2.1 + q.1, q.2.2)) ''
      (Metric.closedBall s 1 ×ˢ tsupport fun p : ℝ × Y => deriv (fun t => b t p.2) p.1)) :=
    ((isCompact_closedBall s 1).prod hd.2.1).image (by fun_prop)
  set S := (fun q : ℝ × (ℝ × Y) => (q.2.1 + q.1, q.2.2)) ''
      (Metric.closedBall s 1 ×ˢ tsupport fun p : ℝ × Y => deriv (fun t => b t p.2) p.1)
  have h3 : Continuous fun q : ℝ × (ℝ × Y) => deriv (fun t => b t q.2.2) (q.2.1 - q.1) * ψ q.2 :=
    (hd.1.continuous.comp (f := fun q : ℝ × (ℝ × Y) => (q.2.1 - q.1, q.2.2)) (by fun_prop)).mul
      (hψ.comp continuous_snd)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s 1).prod hK).exists_bound_of_continuousOn
    h3.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s 1)
    (F := fun s p => b (p.1 - s) p.2 * ψ p)
    (F' := fun s p => -(deriv (fun t => b t p.2) (p.1 - s) * ψ p))
    (bound := S.indicator fun _ => C) (Metric.ball_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun s => (hc hb s).aestronglyMeasurable) ?_
    (hc hd s).neg.aestronglyMeasurable (ae_of_all _ fun p σ hσ => ?_) ?_
    (ae_of_all _ fun p σ _ => ?_)).2
  · exact (hc hb s).integrable_of_hasCompactSupport (hb.2.1.comp_homeomorph
      ((Homeomorph.subRight s).prodCongr (Homeomorph.refl Y))).mul_right
  · by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp, norm_neg]
      exact hC (σ, p) ⟨Metric.ball_subset_closedBall hσ, hp⟩
    · have h4 : deriv (fun t => b t p.2) (p.1 - σ) = 0 := by
        by_contra h4
        exact hp ⟨(σ, (p.1 - σ, p.2)), ⟨Metric.ball_subset_closedBall hσ,
          subset_tsupport _ h4⟩, by simp⟩
      simp [h4, Set.indicator_of_notMem hp]
  · exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
  · have h5 := ((IsSmoothFunctionFamily.differentiableAt hb.1 p.2 (p.1 - σ)).hasDerivAt.comp σ
      ((hasDerivAt_id σ).const_sub p.1)).mul_const (ψ p)
    simpa using h5

include he in
/-- **Integration by parts** in the time. -/
theorem IsTestField.integral_deriv_mul {Ω : Set (ℝ × Y)} {b ψ : ℝ → Y → ℝ} (hb : IsTestField Ω b)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ψ p.1 p.2) :
    -∫ p : ℝ × Y, deriv (fun s => b s p.2) p.1 * ψ p.1 p.2 ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, b p.1 p.2 * deriv (fun s => ψ s p.2) p.1 ∂(volume.prod (frameVolume e)) := by
  have hd : IsTestField Ω fun t y => deriv (fun t => b t y) t := by
    simpa only [pathDeriv_unit_zero] using hb.pathDeriv he (unit 0)
  have h1 := (hb.bilin (.mul ℝ ℝ) hψ).hasDerivAt_integral_translate he (ψ := fun _ => 1)
    continuous_const 0
  have h2 := h1.unique (hasDerivAt_const _ _)
  have h3 (p : ℝ × Y) : deriv (fun s => b s p.2 * ψ s p.2) p.1 =
      deriv (fun s => b s p.2) p.1 * ψ p.1 p.2 + b p.1 p.2 * deriv (fun s => ψ s p.2) p.1 :=
    ((IsSmoothFunctionFamily.differentiableAt hb.1 p.2 p.1).hasDerivAt.mul
      (IsSmoothFunctionFamily.differentiableAt hψ p.2 p.1).hasDerivAt).deriv
  have h4 := integral_add ((hd.bilin (.mul ℝ ℝ) hψ).integrable he)
    ((hb.bilin (.mul ℝ ℝ) (g := fun t y => deriv (fun s => ψ s y) t)
      (IsSmoothFunctionFamily.deriv hψ)).integrable he)
  simp only [ContinuousLinearMap.mul_apply', mul_one, h3] at h2 h4
  rw [h4] at h2
  linarith

omit [T2Space Y] in
include he in
/-- Integrals of a test field against close functions. -/
theorem IsTestField.abs_integral_mul_sub_le {Ω : Set (ℝ × Y)} {b : ℝ → Y → ℝ}
    (hb : IsTestField Ω b) {ψ χ : ℝ × Y → ℝ} (hψ : Continuous ψ) (hχ : Continuous χ) {M : ℝ}
    (h : ∀ p ∈ Ω, |ψ p - χ p| ≤ M) :
    |(∫ p : ℝ × Y, b p.1 p.2 * ψ p ∂(volume.prod (frameVolume e))) -
      ∫ p : ℝ × Y, b p.1 p.2 * χ p ∂(volume.prod (frameVolume e))| ≤
        (∫ p : ℝ × Y, |b p.1 p.2| ∂(volume.prod (frameVolume e))) * M := by
  have := isFiniteMeasure_frameVolume he
  have h1 {ψ : ℝ × Y → ℝ} (hψ : Continuous ψ) :
      Integrable (fun p : ℝ × Y => b p.1 p.2 * ψ p) (volume.prod (frameVolume e)) :=
    (hb.1.continuous.mul hψ).integrable_of_hasCompactSupport hb.2.1.mul_right
  rw [← integral_sub (h1 hψ) (h1 hχ), ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hb.integrable he).abs.mul_const M) (ae_of_all _ fun p => ?_)
  rw [← mul_sub, Real.norm_eq_abs, abs_mul]
  by_cases hp : p ∈ Ω
  · exact mul_le_mul_of_nonneg_left (h p hp) (abs_nonneg _)
  · rw [show b p.1 p.2 = 0 from by_contra fun h2 => hp (hb.2.2 (subset_tsupport _ h2)), abs_zero,
      zero_mul, zero_mul]

include he in
/-- **Setting the clock**: a field that is close to `φ` has a small translate in the time with a
given integral of the square of the norm against `b`. -/
theorem IsClock.exists_integral_eq (K : ℝ) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ρ ε c : ℝ) (φ φ' : ℝ → Y → ℍ[ℝ]) (b : ℝ → Y → ℝ), 1 ≤ ρ → 0 ≤ ε →
      ε ≤ ε₀ → IsClock e K ρ φ b →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) →
      (∀ t y, ‖φ t y‖ ≤ K * ρ ∧ |‖φ' t y‖ - ‖φ t y‖| ≤ ε * ρ ∧
        ∀ s, |‖φ (t + s) y‖ - ‖φ t y‖| ≤ K * ρ ^ 2 * |s| + ε * ρ) →
      |c - ∫ p : ℝ × Y, b p.1 p.2 * ‖φ p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))| ≤ ε * ρ ^ 3 →
      ∃ s : ℝ, |s| ≤ C * ε / ρ ∧ ∫ p : ℝ × Y, b p.1 p.2 * ‖φ' (p.1 + s) p.2‖ ^ 2
        ∂(volume.prod (frameVolume e)) = c := by
  rcases le_or_gt K 0 with hK | hK
  · refine ⟨0, 1, one_pos, fun ρ ε c φ φ' b hρ _ _ hb _ _ _ _ => ?_⟩
    have h1 : 0 ≤ K * ρ ^ 2 := (Real.sqrt_nonneg _).trans hb.pathMean_le
    have h2 : K = 0 := hK.antisymm (by
      by_contra h2
      have : K * ρ ^ 2 < 0 := mul_neg_of_neg_of_pos (not_le.1 h2) (by positivity)
      linarith)
    have h3 := hb.le_integral
    rw [h2, zero_mul] at h3
    exact absurd h3 (not_le.2 (by positivity))
  set M := K * (2 * K + 1) + 1 with hM
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  set N := K * (2 * K + 1) * (2 + K * (2 * K * M)) with hN
  have hN0 : 0 < N := by
    rw [hN]
    positivity
  refine ⟨2 * K * M, min 1 (1 / (2 * K * N)), by positivity,
    fun ρ ε c φ φ' b hρ hε hε' hb hφ hφ' h hc => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hε1 : ε ≤ 1 := hε'.trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / (2 * K * N) := hε'.trans (min_le_right _ _)
  have hd : IsTestField Set.univ fun t y => deriv (fun t => b t y) t := by
    simpa only [pathDeriv_unit_zero] using hb.isTestField.pathDeriv he (unit 0)
  have hφ2 : Continuous fun p : ℝ × Y => ‖φ p.1 p.2‖ ^ 2 := hφ.continuous.norm.pow 2
  have hφ'2 : Continuous fun p : ℝ × Y => ‖φ' p.1 p.2‖ ^ 2 := hφ'.continuous.norm.pow 2
  have hsq {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : |x - y| ≤ z) (hy' : y ≤ K * ρ)
      (hx' : x ≤ (K + 1) * ρ) : |x ^ 2 - y ^ 2| ≤ z * ((2 * K + 1) * ρ) := by
    rw [sq_sub_sq, mul_comm, abs_mul, abs_of_nonneg (add_nonneg hx hy)]
    exact mul_le_mul hxy (by linarith) (by positivity) ((abs_nonneg _).trans hxy)
  have hle (t : ℝ) (y : Y) : ‖φ' t y‖ ≤ (K + 1) * ρ := by
    have h1 := (abs_le.1 (h t y).2.1).2
    have h2 := (h t y).1
    have h3 : ε * ρ ≤ 1 * ρ := by gcongr
    linarith
  have hder (s : ℝ) := hb.isTestField.hasDerivAt_integral_translate he hφ'2 s
  set F := fun s : ℝ => ∫ p : ℝ × Y, b p.1 p.2 * ‖φ' (p.1 + s) p.2‖ ^ 2
    ∂(volume.prod (frameVolume e))
  have h0 : |F 0 - c| ≤ M * ε * ρ ^ 3 := by
    have h1 := hb.isTestField.abs_integral_mul_sub_le he hφ'2 hφ2 (M := ε * ρ * ((2 * K + 1) * ρ))
      fun p _ => hsq (norm_nonneg _) (norm_nonneg _) (h p.1 p.2).2.1 (h p.1 p.2).1 (hle p.1 p.2)
    have h2 := mul_le_mul_of_nonneg_right hb.integral_abs_le
      (by positivity : 0 ≤ ε * ρ * ((2 * K + 1) * ρ))
    have h3 : F 0 = ∫ p : ℝ × Y, b p.1 p.2 * ‖φ' p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) := by
      simp [F]
    calc |F 0 - c| ≤ _ := abs_sub_le _ _ _
      _ ≤ K * ρ * (ε * ρ * ((2 * K + 1) * ρ)) + ε * ρ ^ 3 :=
        add_le_add (h3 ▸ h1.trans h2) (abs_sub_comm _ c ▸ hc)
      _ = M * ε * ρ ^ 3 := by ring
  have h1 (s : ℝ) (hs : |s| ≤ 2 * K * M * ε / ρ) : ρ ^ 4 / (2 * K) ≤
      -∫ p : ℝ × Y, deriv (fun t => b t p.2) p.1 * ‖φ' (p.1 + s) p.2‖ ^ 2
        ∂(volume.prod (frameVolume e)) := by
    have h2 : K * ρ ^ 2 * |s| ≤ K * ρ * (2 * K * M * ε) := by
      calc K * ρ ^ 2 * |s| ≤ K * ρ ^ 2 * (2 * K * M * ε / ρ) := by gcongr
        _ = K * ρ * (2 * K * M * ε) := by field_simp
    have h3 := hd.abs_integral_mul_sub_le he (ψ := fun p => ‖φ' (p.1 + s) p.2‖ ^ 2)
      (hφ'2.comp (f := fun p : ℝ × Y => (p.1 + s, p.2)) (by fun_prop)) hφ2
      (M := (2 + K * (2 * K * M)) * ε * ρ * ((2 * K + 1) * ρ)) fun p _ => by
        refine hsq (norm_nonneg _) (norm_nonneg _) ?_ (h p.1 p.2).1 (hle _ p.2)
        refine (abs_sub_le _ ‖φ (p.1 + s) p.2‖ _).trans ((add_le_add (h _ p.2).2.1
          ((h p.1 p.2).2.2 s)).trans ?_)
        linarith
    have h4 := mul_le_mul_of_nonneg_right hb.integral_abs_deriv_le
      (by positivity : 0 ≤ (2 + K * (2 * K * M)) * ε * ρ * ((2 * K + 1) * ρ))
    have h6 : K * ρ ^ 2 * ((2 + K * (2 * K * M)) * ε * ρ * ((2 * K + 1) * ρ)) ≤
        ρ ^ 4 / (2 * K) := by
      calc _ = N * ε * ρ ^ 4 := by ring
        _ ≤ N * (1 / (2 * K * N)) * ρ ^ 4 := by gcongr
        _ = ρ ^ 4 / (2 * K) := by field_simp
    have h7 : ρ ^ 4 / K ≤ -∫ p : ℝ × Y, deriv (fun t => b t p.2) p.1 * ‖φ p.1 p.2‖ ^ 2
        ∂(volume.prod (frameVolume e)) := (div_le_iff₀' hK).2 hb.le_integral
    have h8 := (abs_le.1 (h3.trans (h4.trans h6))).2
    have h9 : ρ ^ 4 / K = ρ ^ 4 / (2 * K) + ρ ^ 4 / (2 * K) := by field_simp; ring
    linarith
  have h2 : ρ ^ 4 / (2 * K) * (2 * K * M * ε / ρ) = M * ε * ρ ^ 3 := by field_simp
  have hR : 0 ≤ 2 * K * M * ε / ρ := by positivity
  set R := 2 * K * M * ε / ρ
  have hm := (convex_Icc (-R) R).mul_sub_le_image_sub_of_le_deriv (f := F)
    (fun s _ => (hder s).continuousAt.continuousWithinAt)
    (fun s _ => (hder s).differentiableAt.differentiableWithinAt) (C := ρ ^ 4 / (2 * K))
    fun s hs => (h1 s (abs_le.2 (Set.mem_Icc.1 (interior_subset hs)))).trans_eq (hder s).deriv.symm
  have h3 := hm 0 ⟨by linarith, hR⟩ R ⟨by linarith, le_rfl⟩ hR
  have h4 := hm (-R) ⟨le_rfl, by linarith⟩ 0 ⟨by linarith, hR⟩ (by linarith)
  rw [sub_zero, h2] at h3
  rw [zero_sub, neg_neg, h2] at h4
  have h5 := abs_le.1 h0
  obtain ⟨s, hs, h6⟩ : c ∈ F '' Set.Icc (-R) R :=
    intermediate_value_Icc (by linarith) (fun s _ => (hder s).continuousAt.continuousWithinAt)
      ⟨by linarith, by linarith⟩
  exact ⟨s, abs_le.2 hs, h6⟩

end SeibergWitten.VortexSurface
