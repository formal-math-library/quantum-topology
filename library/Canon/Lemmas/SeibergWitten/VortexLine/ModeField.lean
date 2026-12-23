/-
Fields of zero modes of a vortex with their corrections in a tube about a closed orbit.
-/
import Canon.Lemmas.Analysis.PeriodicLinearEquation
import Canon.Lemmas.SeibergWitten.VortexLine.ModeFlow
import Canon.Lemmas.SeibergWitten.VortexLine.ModeProjection
import Canon.Lemmas.SeibergWitten.VortexLine.VariationField
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Analysis.PeriodicLinearEquation.Fundamental

/-!
# Fields of zero modes with their corrections

If the flow on the zero modes along a closed orbit has no periodic solutions, then the part of a
field along the zero modes, with its correction, is bounded by its image under the extended Hessian,
which is a field of zero modes up to a small error.

## Main result

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_modeField`: this part of a field.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex
open FarTopology.InstantonClosed (FrameFields)
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {κ : ℝ}
  {q α : ℂ → ℂ} {η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {n : ℕ}
  {m : Module.Basis (Fin n) ℂ (zeroModes κ q α)} {A : ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {N : ℝ × ℂ → (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2)}

/-- The linear combinations of decaying functions. -/
private theorem exists_combination (hm : ∀ j, IsDecaying fun _ => m j) :
    ∃ M : ℂ → (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2), HasDecay (fun p : ℝ × ℂ => M p.2) ∧
      ∀ z s, M z s = ∑ j, s j • (m j).1 z := by
  let L (j : Fin n) : EuclideanSpace ℂ (Fin 2) →L[ℝ] (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    ((ContinuousLinearMap.compL ℝ (Fin n → ℂ) ℂ (EuclideanSpace ℂ (Fin 2))).flip
      (ContinuousLinearMap.proj j)).comp (ContinuousLinearMap.lsmul ℝ ℂ).flip
  exact ⟨fun z => ∑ j, L j ((m j).1 z),
    HasDecay.sum _ fun j _ => (isDecaying_iff.1 (hm j)).clm (L j), fun z s => by simp [L]⟩

/-- **The part of a field along the zero modes** with its correction. The extended Hessian maps it
to a field of zero modes up to a small error. -/
theorem LinearTube.IsAdapted.exists_modeField (hT : T.IsAdapted he u v b) (hκ : 0 < κ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hm : ∀ j, IsDecaying fun _ => m j) (hA : IsModeFlow T κ q α η m A N)
    (hq : ∃ C, ∀ z, ‖q z‖ ≤ C) (hη : IsDecaying η) (C : ℝ) :
    ∃ K ρ₀ : ℝ, 0 ≤ K ∧ 1 ≤ ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ (w : MonopoleFloer.Field Y) (hw : IsSmoothField w),
      (∀ p : ℝ × ℂ, ‖p.2‖ < T.radius / 3 → ‖extendedSection (0, w) (T p) -
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 -
        √(2 * κ) • pairValue 0 (η p.1 (ρ * p.2))‖ * ρ ≤ C) →
      ∀ V : FrameFields he SpinorPair, ∃ (V' P : FrameFields he SpinorPair) (σ : ℝ → Fin n → ℂ),
        Continuous σ ∧ (∀ t, σ (t + T.period) = σ t) ∧
        ⇑P = T.extend (T.firstField ρ fun t => ∑ j, σ t j • m j) ∧
        (∀ y ∉ T.image T.radius, V' y = 0) ∧
        (∀ t j, ∫ z in Metric.ball 0 T.radius, inner ℂ ((m j).1 (ρ * z))
          (T.cutoff z • firstPart (V (T (t, z)) - V' (T (t, z)))) = 0) ∧
        ρ * ‖sliceOperator hn isSmoothMap_zero hw V' - P‖ ≤
          K * √(∫ t in 0..T.period, ‖σ t‖ ^ 2) ∧ ‖V'‖ ≤ K * √(∫ t in 0..T.period, ‖σ t‖ ^ 2) := by
  obtain ⟨M, hM, hMs⟩ := exists_combination hm
  have hM' : ContDiff ℝ ∞ M := hM.contDiff.comp (contDiff_prodMk_right (0 : ℝ))
  have hMm (s : Fin n → ℂ) : (fun w => M w s) = (∑ j, s j • m j : zeroModes κ q α).1 :=
    funext fun w => by simp [hMs]
  obtain ⟨K, hK, h1⟩ := hT.exists_norm_sliceOperator_variation_sub_le hκ hn hM hA.hasDecay
    (fun t z => (hA.periodic t z).2) hA.contDiff.continuous (fun t => (hA.periodic t 0).1)
    (fun s z => by rw [hMm]; exact (∑ j, s j • m j : zeroModes κ q α).2.2.2 z)
    (fun t z s => by
      have h := hA.equation t z s
      rw [← hMm, ← hMm] at h
      exact h) hq hη C
  obtain ⟨c, hc, h2⟩ := PeriodicLinearEquation.exists_bound hA.contDiff.continuous
    (fun t => (hA.periodic t 0).1) T.period_pos
    fun w hw hwl t => congrFun (hA.eq_zero w hw hwl) t
  obtain ⟨ρ₀, hρ₀, h3⟩ := T.exists_orthogonal m
  have hl := T.period_pos
  refine ⟨√(K * ((T.period + 1) / c)), max ρ₀ 1, Real.sqrt_nonneg _, le_max_right _ _,
    fun ρ hρ w hw hwv V => ?_⟩
  have hf : ContDiffOn ℝ ∞ (fun p => firstPart (V (T p))) {p : ℝ × ℂ | ‖p.2‖ < T.radius} :=
    fun p hp => (contDiff_firstPart.contDiffAt.comp p (V.contMDiff.contMDiffAt.comp p
      (LinearTube.contMDiffAt hp)).contDiffAt).contDiffWithinAt
  obtain ⟨s, hs, hsl, hso⟩ := h3 ρ ((le_max_left _ _).trans hρ) _ hf fun t z hz => by
    have h := T.apply_add_int_mul (p := (t, z)) 1 hz
    rw [Int.cast_one, one_mul] at h
    rw [h]
  have hsl' (t : ℝ) : deriv s (t + T.period) = deriv s t := by
    rw [← deriv_comp_add_const, funext hsl]
  have hr := T.radius_pos
  set σ : ℝ → Fin n → ℂ := fun t => I • (deriv s t - A t (s t)) with hσ
  have hσs : ContDiff ℝ ∞ σ :=
    ((contDiff_infty_iff_deriv.1 hs).2.sub (hA.contDiff.clm_apply hs)).const_smul I
  have hσl (t : ℝ) : σ (t + T.period) = σ t := by
    simp only [hσ, hsl, hsl', (hA.periodic t 0).1]
  have hF : (T.firstField ρ fun t => ∑ j, σ t j • m j) =
      T.firstField ρ fun t z => I • M z (deriv s t - A t (s t)) := by
    congr 1
    funext t z
    simp [hMs, hσ, Finset.smul_sum, smul_smul]
  have hP1 : ContDiff ℝ ∞ (T.firstField ρ fun t => ∑ j, σ t j • m j) := by
    have h4 : (T.firstField ρ fun t => ∑ j, σ t j • m j) = fun p =>
        (ρ * T.cutoff p.2) • pairEquiv (M (ρ * p.2) (σ p.1), 0) := funext fun p => by
      simp [LinearTube.firstField, hMs, pairEquiv_apply]
    rw [h4]
    exact (contDiff_const.mul (T.contDiff_cutoff.comp contDiff_snd)).smul (pairEquiv.contDiff.comp
      (((hM'.comp (contDiff_const.mul contDiff_snd)).clm_apply
        (hσs.comp contDiff_fst)).prodMk contDiff_const))
  let V' : FrameFields he SpinorPair := FrameFields.mk he (T.extend (T.variation ρ M N s))
    (T.contMDiff_extend he (LinearTube.contDiff_variation hM' hA.hasDecay.contDiff hs)
      (fun t z => by simp only [LinearTube.variation, (hA.periodic t _).2, hsl])
      (show T.radius / 3 < T.radius from div_lt_self hr (by norm_num)) fun p hp =>
          LinearTube.variation_eq_zero hp)
  let P : FrameFields he SpinorPair := FrameFields.mk he
    (T.extend (T.firstField ρ fun t => ∑ j, σ t j • m j))
    (T.contMDiff_extend he hP1 (fun t z => by simp only [LinearTube.firstField, hσl])
      (show 2 * T.radius / 3 < T.radius by linarith) fun p hp => by
        rw [LinearTube.firstField, T.cutoff_eq_zero hp, mul_zero, zero_smul])
  obtain ⟨h4, h5⟩ := h1 ρ ((le_max_right _ _).trans hρ) w hw hwv s hs hsl V' P rfl
    (congrArg T.extend hF)
  set J := ∫ t in 0..T.period, ‖σ t‖ ^ 2 with hJ
  obtain ⟨h6, h7⟩ := h2 s (hs.of_le (by simp)) hsl
  have h8 : ∫ t in 0..T.period, ‖deriv s t - A t (s t)‖ ^ 2 = J := by
    simp only [hJ, hσ, norm_smul, norm_I, one_mul]
  rw [h8] at h7
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hl.le fun t _ => sq_nonneg _
  have hs0 : Continuous fun t => ‖s t‖ ^ 2 := hs.continuous.norm.pow 2
  have hs1 : Continuous fun t => ‖deriv s t‖ ^ 2 := (hs.continuous_deriv (by simp)).norm.pow 2
  have h9 : ∫ t in 0..T.period, ‖s t‖ ^ 2 ≤ T.period / c * J := by
    refine (intervalIntegral.integral_mono_on hl.le (hs0.intervalIntegrable _ _)
      (intervalIntegrable_const (c := J / c)) fun t _ => ?_).trans_eq ?_
    · rw [le_div_iff₀' hc, ← h8]
      exact h6 t
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
  have h10 : ∫ t in 0..T.period, (‖s t‖ ^ 2 + ‖deriv s t‖ ^ 2) ≤ (T.period + 1) / c * J := by
    rw [intervalIntegral.integral_add (hs0.intervalIntegrable _ _) (hs1.intervalIntegrable _ _),
      add_div, add_mul, one_div_mul_eq_div]
    exact add_le_add h9 ((le_div_iff₀' hc).2 h7)
  refine ⟨V', P, σ, hσs.continuous, hσl, rfl, fun y hy => T.extend_eq_zero hy, fun t j => ?_,
    ?_, ?_⟩
  · refine Eq.trans (setIntegral_congr_fun measurableSet_ball fun z hz => ?_) (hso t j)
    have h6 : V' (T (t, z)) = T.variation ρ M N s (t, z) := T.extend_apply
      (fun t z => by simp only [LinearTube.variation, (hA.periodic t _).2, hsl]) (by simpa using hz)
    have h7 (V W : SpinorPair) : firstPart (V - W) = firstPart V - firstPart W :=
      congrArg Prod.fst (map_sub pairEquiv.symm V W)
    simp only [h6, h7, LinearTube.variation, firstPart_pairValue, hMs]
  · rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, mul_assoc]
    exact h4.trans (by gcongr)
  · rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_assoc]
    refine h5.trans ?_
    gcongr
    exact h9.trans (by gcongr; exact le_add_of_nonneg_right zero_le_one)

end SeibergWitten.VortexLine
