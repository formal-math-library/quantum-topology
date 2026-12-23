/-
Gauges over a part of a three-manifold in which monopoles are near an approximate solution.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndMonopole
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyOver
import Canon.Lemmas.SeibergWitten.VortexSurface.PartPhase
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSum
import Canon.Lemmas.SeibergWitten.VortexSurface.SupBound

/-!
# Monopoles near vortices over a part

Let a monopole differ by phases from a solution near an approximate solution over an open part of a
three-manifold, and let its spinor be large off a smaller part. Then up to a static gauge
transformation it is the sum of the approximate solution and a slowly small variation over the
smaller part.

## Main result

* `SeibergWitten.VortexSurface.exists_isNearbyOver_of_hasPhaseNear`
-/

open Complex Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open MonopoleFloer (gaugeField)
open SeibergWitten.LargeField (IsSameOn)
open SeibergWitten.VortexPosition (HasPhaseNear)
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **A good time** for two functions that are small in the mean. -/
private theorem exists_windowFour_const_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {E : Type*}
    [NormedAddCommGroup E] {f g : ℝ → Y → E} (hf : Continuous fun p : ℝ × Y => f p.1 p.2)
    (hg : Continuous fun p : ℝ × Y => g p.1 p.2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : windowFour e f 0 ≤ a) (h2 : windowFour e g 0 ≤ b) :
    ∃ t, ∀ s, windowFour e (fun _ => f t) s ≤ 2 * a ∧ windowFour e (fun _ => g t) s ≤ 2 * b := by
  have := isFiniteMeasure_frameVolume he
  have key {h : ℝ → Y → E} (hh : Continuous fun p : ℝ × Y => h p.1 p.2) {c : ℝ} (hc : 0 < c)
      (h1 : windowFour e h 0 ≤ c) :
      IntervalIntegrable (fun t => (∫ y, ‖h t y‖ ^ 4 ∂frameVolume e) / c ^ 4) volume 0 1 ∧
        ∫ t in (0 : ℝ)..1, (∫ y, ‖h t y‖ ^ 4 ∂frameVolume e) / c ^ 4 ≤ 1 := by
    have h2 : Continuous fun t => ∫ y in univ, ‖h t y‖ ^ 4 ∂frameVolume e :=
      continuous_parametric_integral_of_continuous (f := fun t y => ‖h t y‖ ^ 4)
        (by exact hh.norm.pow 4) isCompact_univ
    have h3 := integral_eq_windowFour he hh 0
    simp only [Measure.restrict_univ] at h2
    rw [zero_add] at h3
    rw [intervalIntegral.integral_div, h3, div_le_one (by positivity)]
    exact ⟨(h2.div_const _).intervalIntegrable 0 1, pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 4⟩
  have h0 (h : ℝ → Y → E) (t : ℝ) : 0 ≤ ∫ y, ‖h t y‖ ^ 4 ∂frameVolume e :=
    integral_nonneg fun y => by positivity
  obtain ⟨h3, h4⟩ := key hf ha h1
  obtain ⟨h5, h6⟩ := key hg hb h2
  obtain ⟨t, ht⟩ : ∃ t, (∫ y, ‖f t y‖ ^ 4 ∂frameVolume e) / a ^ 4 +
      (∫ y, ‖g t y‖ ^ 4 ∂frameVolume e) / b ^ 4 ≤ 3 := by
    by_contra! h
    have h7 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (continuous_const (y := (3 : ℝ)).intervalIntegrable 0 1) (h3.add h5) fun t _ => (h t).le
    have h8 := intervalIntegral.integral_add h3 h5
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h7
    linarith
  have last {h : ℝ → Y → E} (hh : Continuous fun p : ℝ × Y => h p.1 p.2) {c : ℝ} (hc : 0 < c)
      (h1 : (∫ y, ‖h t y‖ ^ 4 ∂frameVolume e) / c ^ 4 ≤ 3) (s : ℝ) :
      windowFour e (fun _ => h t) s ≤ 2 * c := by
    have h2 := integral_eq_windowFour he (V := fun _ => h t)
      (hh.comp (continuous_const.prodMk continuous_snd)) s
    rw [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] at h2
    rw [div_le_iff₀ (by positivity), h2] at h1
    refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (h1.trans ?_)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h7 := div_nonneg (h0 f t) (pow_nonneg ha.le 4)
  have h8 := div_nonneg (h0 g t) (pow_nonneg hb.le 4)
  exact ⟨t, fun s => ⟨last hf ha (by linarith) s, last hg hb (by linarith) s⟩⟩

/-- **A good time.** At some time a slowly small variation is slowly small as a static variation, up
to a small function. -/
private theorem exists_isSlowlySmall_sub
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρ₀ : ℝ, ∀ (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : Y → Fin 3 → ℝ) (χ : Y → ℝ) (ρ : ℝ)
      (f : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ → IsSlowFrame v m (direction he u) χ →
      (Continuous fun p : ℝ × Y => f p.1 p.2) → (Continuous fun p : ℝ × Y => V p.1 p.2) →
      (∀ t y, |f t y| ≤ ρ ^ (τ - 1)) →
      IsSlowlySmall he u (fun _ => v) (fun _ => m) (6 * τ) ρ (fun _ => χ) V →
      ∃ t, IsSlowlySmall he u (fun _ => v) (fun _ => m) (7 * τ) ρ (fun _ => χ)
        fun _ y => V t y - WithLp.toLp 2 ((f t y : ℍ[ℝ]), 0) := by
  obtain ⟨C, hC⟩ : ∃ C, C = windowFour e (fun _ (_ : Y) => (1 : ℝ)) 0 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ Real.sqrt_nonneg _
  have hC1 (s : ℝ) : windowFour e (fun _ (_ : Y) => (1 : ℝ)) s = C := by
    rw [hC, windowFour_const he continuous_const, windowFour_const he continuous_const]
  obtain ⟨ρ₁, H⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hτ).eventually_ge_atTop (2 + 2 * C))
  refine ⟨max 1 ρ₁, fun u v m χ ρ f V hρ hs hf hV hfρ h => ?_⟩
  obtain ⟨hρ1, hρ₁⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hFc {V : ℝ → Y → SpinorPair} (hV : Continuous fun p : ℝ × Y => V p.1 p.2) :=
    continuous_fastVariation (he := he) (u := u) (v := fun _ => v) (m := fun _ => m)
      (χ := fun _ => χ) hs.continuous_direction
      (hs.continuous_field.comp continuous_snd) (hs.continuous_plane.comp continuous_snd)
      (hs.continuous_cutoff.comp continuous_snd) hV
  obtain ⟨t, ht⟩ := exists_windowFour_const_le he hV (hFc hV) (Real.rpow_pos_of_pos hρ0 _)
    (Real.rpow_pos_of_pos hρ0 _) (h 0).1 (h 0).2
  have ht1 : Continuous fun p : ℝ × Y => (t, p.2) := by fun_prop
  obtain ⟨F, hF⟩ : ∃ F : Y → SpinorPair, F = fun y => WithLp.toLp 2 ((f t y : ℍ[ℝ]), 0) := ⟨_, rfl⟩
  have hF1 (y : Y) : ‖F y‖ ≤ ρ ^ (τ - 1) := by
    rw [hF, WithLp.norm_toLp_fst, Quaternion.norm_coe, Real.norm_eq_abs]
    exact hfρ t y
  have hVF : Continuous fun p : ℝ × Y => V t p.2 - F p.2 := (hV.comp ht1).sub (hF ▸
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.comp
      ((Quaternion.continuous_coe.comp (hf.comp ht1)).prodMk continuous_const))
  have key {a b : ℝ} {x : ℝ} (h1 : a ≤ 2 * ρ ^ (6 * τ - x)) (hx : x ≤ 1)
      (h2 : b ≤ 1 * a + 2 * ρ ^ (τ - 1) * C) : b ≤ ρ ^ (7 * τ - x) := by
    have h3 : ρ ^ (τ - 1) ≤ ρ ^ (6 * τ - x) :=
      Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
    have h4 := mul_le_mul_of_nonneg_right (H ρ hρ₁) (Real.rpow_nonneg hρ0.le (6 * τ - x))
    rw [← Real.rpow_add hρ0, show τ + (6 * τ - x) = 7 * τ - x by ring] at h4
    have h5 := mul_le_mul_of_nonneg_right h3 hC0
    linarith
  have h1 : IsSlowlySmall he u (fun _ => v) (fun _ => m) (7 * τ) ρ (fun _ => χ)
      fun _ y => V t y - F y := by
    refine fun s => ⟨key (ht s).1 (by norm_num) ?_, key (ht s).2 le_rfl ?_⟩ <;> rw [← hC1 s]
    · refine windowFour_le_add he (f := fun _ => V t) (hV.comp ht1) continuous_const hVF zero_le_one
        (by positivity) (fun s y => ?_) s
      rw [norm_one, mul_one, one_mul]
      linarith [norm_sub_le (V t y) (F y), hF1 y, norm_nonneg (F y)]
    · refine windowFour_le_add he (f := fun _ => fastVariation he u (fun _ => v) (fun _ => m)
        (fun _ => χ) V t) ((hFc hV).comp ht1) continuous_const (hFc hVF) zero_le_one (by positivity)
        (fun s y => ?_) s
      have h1 : fastPart v m (direction he u) χ (V t - F) y =
          fastPart v m (direction he u) χ (V t) y - fastPart v m (direction he u) χ F y := by
        simp only [fastPart, Pi.sub_apply, (isLinearMap_slowPart _ _ _).map_sub, smul_sub]
        abel
      rw [norm_one, mul_one, one_mul]
      refine (congrArg norm h1).trans_le ((norm_sub_le _ _).trans (add_le_add le_rfl ?_))
      linarith [hs.norm_fastPart_le F y, hF1 y]
  exact ⟨t, by rwa [hF] at h1⟩

/-- **Monopoles near a start up to gauge.** Over the open set `O` a monopole differs by phases from
a solution near a start, and its spinor is large off `B`. Then over `B` the monopole is the sum of
the start and a slowly small variation in some gauge. The frame of the monopole is that of the start
over `O` only. -/
theorem exists_isNearbyOver_of_hasPhaseNear
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (K : ℝ) {c : ℝ}
    (hc : 0 < c) {B O : Set Y} (hB : IsCompact B) (hO : IsOpen O) (hBO : B ⊆ O) :
    ∃ Q ⊆ O, IsCompact Q ∧ ∀ τ : ℝ, 0 < τ → 4 * τ ≤ 1 → ∀ K₁ : ℝ, ∃ X δ ρ₀ : ℝ, 0 < X ∧ 0 < δ ∧
      ∀ (ρ : ℝ) (w v n : Y → Fin 3 → ℝ) (W : Fin 0 → ℝ → Y → SpinorPair) (A φ : Y → ℍ[ℝ])
        (V : Y → SpinorPair) (x : MonopoleFloer.Field Y), ρ₀ ≤ ρ →
      IsMovingStart he u (fun _ => w) (fun _ => v) (fun _ => n) K τ ρ (fun _ _ => 1) W (fun _ => A)
        (fun _ => φ) →
      IsNearbyEnd e (1 / 16) ρ A φ V x →
      ∀ {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
        (u' : (y : Y) → TangentSpace (𝓡 3) y) (w' : Y → Fin 3 → ℝ) (z : MonopoleFloer.Field Y),
      IsSameOn he he' u u' w w' O →
      FurtherProofs.MonopoleKnot.IsMonopole he' u' (fun _ => (w', 0)) z →
      (∀ t, ∀ y ∈ Q, HasPhaseNear he u K₁ X δ (localScale (fun _ => w) (ρ ^ 2) t y) (fun _ => z)
        (fun _ => x) (t, y)) →
      (∀ y ∈ O \ B, ‖z.2 y‖ ≤ K * ρ ∧ c * ρ ^ 2 + ∑ k, ‖spinorDeriv he' u'
        (fun _ y => imQ (z.1 y)) (fun _ => z.2) 0 y (unit k)‖ ≤ ‖z.2 y‖ ^ 2) →
      ∃ (g : Y → ℂ) (V : Y → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g ∧
        (∀ y ∈ B, ∀ᶠ p in 𝓝 y, ‖g p‖ = 1) ∧
          IsNearbyOver he u v n (7 * τ) ρ A φ B V (gaugeField he u g z) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨Q, hQ, hBQ, hQO⟩ := exists_compact_between hB hO hBO
  obtain ⟨Q', hQ', hBQ', hQ'Q⟩ := exists_compact_between hB isOpen_interior hBQ
  obtain ⟨ε, hε, H⟩ := exists_isSlowlySmall_over (he := he) hu hu0 K (half_pos hc) hB.isClosed
    isOpen_interior hBQ'
  obtain ⟨ρ₂, H2⟩ := exists_le_norm_gaugeField_sq (he := he) hu hu0 K hc
  refine ⟨Q, hQO, hQ, fun τ hτ hτ1 K₁ => ?_⟩
  obtain ⟨ρ₁, H⟩ := H τ hτ hτ1
  obtain ⟨X, δ, ρ₃, hX, hδ, H1⟩ := exists_gauge_of_hasPhaseNear (he := he) hu0 K K₁ hε hQ'.isClosed
    hQ'Q
  obtain ⟨ρ₄, H3⟩ := exists_isSlowlySmall_sub he hτ
  refine ⟨X, δ, max (max ρ₁ ρ₂) (max ρ₃ ρ₄), hX, hδ,
    fun ρ w v n W A φ V x hρ h hx e' he' u' w' z hs hz hph hm => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ₁, hρ₂⟩, hρ₃, hρ₄⟩ := hρ
  obtain ⟨g, hgs, hg⟩ := H1 ρ τ w _ _ _ W A φ V x z hρ₃ h hx hph
  have hQ'O {y : Y} (hy : y ∈ Q') : y ∈ O := hQO (interior_subset (hQ'Q hy))
  obtain ⟨θ, V, hθ, hV, hVs, hVB, hst⟩ := H ρ _ _ _ _ W _ _
    (fun _ p => imQ ((gaugeField he u g z).1 p)) (fun _ => (gaugeField he u g z).2) hρ₁ h
    (fun t y hy => by
      have hy' := interior_subset hy
      obtain ⟨h1, h2⟩ := hg y hy'
      obtain ⟨h3, h4⟩ := contMDiffAt_gaugeField hgs h1 hn hz.smooth t
      refine ⟨h3, h4, pathError_gaugeField_eq_zero hu hu0 hgs h1 hz.smooth ?_, h2 t⟩
      rw [pathError_eq_of_isSameOn hs (hQ'O hy')]
      exact pathError_eq_zero_of_isMonopole hz t y) fun t y hy => by
      have hy' := interior_subset hy.1
      obtain ⟨h1, h2⟩ := hm y ⟨hQ'O hy', hy.2⟩
      refine H2 hρ₂ hgs (hg y hy').1 hz.smooth t h1 (le_of_eq_of_le (congrArg (_ + ·)
        (Finset.sum_congr rfl fun k _ => congrArg norm ?_)) h2)
      rw [spinorDeriv_eq_of_isSameOn hs (hQ'O hy')]
      simp [spinorDeriv, pathDeriv]
  have hst := hst fun t => ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  have hθt : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y =>
      deriv (fun s => θ s p.2) p.1 := by
    refine (contMDiff_pathDeriv he hθ (unit 0)).congr fun p => ?_
    simp [pathDeriv, unit]
  obtain ⟨t, ht⟩ := H3 u v n (fun _ => 1) ρ (fun t y => deriv (fun s => θ s y) t) V hρ₄
    ⟨h.contMDiff_unit.continuous.comp (continuous_const (y := (0 : ℝ)).prodMk continuous_id),
      h.isUniformlyOnto.continuous_plane.comp (continuous_const (y := (0 : ℝ)).prodMk
        continuous_id), hn.continuous, continuous_const, h.dotProduct_unit 0,
      h.isUniformlyOnto.dotProduct_plane_le 0, fun y => dotProduct_direction_self he u (hu0 y),
      fun _ => ⟨zero_le_one, le_rfl⟩⟩ hθt.continuous hV.continuous hst hVs
  have ht1 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (t, y) :=
    contMDiff_const.prodMk contMDiff_id
  have hθ1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t) := hθ.comp ht1
  have hsub (r : ℝ) (V : SpinorPair) : (V - WithLp.toLp 2 ((r : ℍ[ℝ]), 0)).fst = V.fst - r ∧
      (V - WithLp.toLp 2 ((r : ℍ[ℝ]), 0)).snd = V.snd := ⟨rfl, sub_zero _⟩
  refine ⟨fun p => exp (θ t p * I) * g p, _, ?_, fun y hy => ?_, ⟨?_, ht, fun y hy => ?_,
    fun y hy => ?_⟩⟩
  · have h1 := (exp_mem_gaugeGroup hθ1 1).1
    simp only [one_mul] at h1
    exact contDiff_mul.comp_contMDiff (h1.prodMk_space hgs)
  · filter_upwards [(hg y (interior_subset (hBQ' hy))).1] with p hp
    rw [norm_mul, hp, norm_exp_ofReal_mul_I, mul_one]
  · exact (hV.comp ht1).sub
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
        (((algebraMapCLM ℝ ℍ[ℝ]).contMDiff.comp (hθt.comp ht1)).prodMk_space contMDiff_const))
  · have h1 := (hVB t y hy).1
    have h2 : deriv (fun _ : ℝ => θ t y) t = 0 := deriv_const _ _
    rw [pathGradient_eq] at h1
    rw [imQ_gaugeField_mul_exp hgs (hg y (interior_subset (hBQ' hy))).1 hθ1 z t, (hsub _ _).1,
      star_sub, Quaternion.star_coe, pathGradient_eq, h2, Quaternion.coe_zero, zero_add]
    linear_combination (norm := noncomm_ring) -h1
  · rw [(hsub _ _).2, ← (hVB t y hy).2]
    exact (spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (g y) _ (z.2 y)).trans
      (congrArg (spinorSMul _ · _) (mul_comm _ _))

end SeibergWitten.VortexSurface
