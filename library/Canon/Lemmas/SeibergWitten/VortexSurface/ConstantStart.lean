/-
Approximate solutions of the Seiberg-Witten equations that do not change in time.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantPath
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalScale
import Canon.Lemmas.SeibergWitten.VortexSurface.StartShift

/-!
# Constant starts

An approximate solution of the Seiberg-Witten equations on the product of the line with a closed
three-manifold, which does not change before a given time and after another one, has constant paths
as ends. They satisfy the same estimates.

## Main result

* `SeibergWitten.VortexSurface.exists_isMovingStart_const`: these estimates.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w v m : ℝ → Y → Fin 3 → ℝ} {K K' τ ρ : ℝ} {χ : ℝ → Y → ℝ}
  {l : ℕ} {W : Fin l → ℝ → Y → SpinorPair} {A φ : ℝ → Y → ℍ[ℝ]}

omit [T2Space Y] [CompactSpace Y] in
/-- The estimates with a larger constant. -/
theorem FixesTime.mono (h : FixesTime he u K A φ W) (hK : K ≤ K') : FixesTime he u K' A φ W where
  nonneg := h.nonneg.trans hK
  isTestField := h.isTestField
  pathMean_pos := h.pathMean_pos
  eq_zero i t y ht := h.eq_zero i t y (hK.trans ht)
  pathMean_le U hU := (h.pathMean_le U hU).trans (mul_le_mul_of_nonneg_right hK (pathMean_nonneg _))
  pathMean_le_of_forall F B hF hB hFB := (h.pathMean_le_of_forall F B hF hB hFB).trans
    (mul_le_mul_of_nonneg_right hK (add_nonneg hB (norm_nonneg _)))

omit [T2Space Y] [CompactSpace Y] in
/-- Small squares with a larger constant. -/
theorem HasSmallSquares.of_le {Λ : ℝ → Y → ℝ} (h : HasSmallSquares he u v m K τ ρ χ Λ A φ)
    (hK : K ≤ K') : HasSmallSquares he u v m K' τ ρ χ Λ A φ := by
  intro b V δ R hb hbc hV hδ hKδ hVδ h1 h2 h3
  obtain ⟨h4, h5, h6⟩ := h b V δ R hb hbc hV hδ ((mul_le_mul_of_nonneg_right hK hδ).trans hKδ) hVδ
    h1 h2 h3
  have hR := (pathMean_nonneg _).trans h1
  refine ⟨h4, h5, fun U hU => (h6 U hU).trans ?_⟩
  have h7 := pathMean_nonneg (e := e) U
  have h8 := pathMean_nonneg (e := e) (pathHessian he u (-1) A φ U)
  gcongr

omit [T2Space Y] [CompactSpace Y] in
/-- Small means with a larger constant. -/
theorem HasSmallMeans.of_le {Λ : ℝ → Y → ℝ} (h : HasSmallMeans he u K Λ A φ) (hK : K ≤ K') :
    HasSmallMeans he u K' Λ A φ := by
  intro b V δ R hb hbc hV hδ hKδ hVδ h1 h2
  have hR := (pathMean_nonneg _).trans h1
  refine (h b V δ R hb hbc hV hδ ((mul_le_mul_of_nonneg_right hK hδ).trans hKδ) hVδ h1 h2).trans ?_
  gcongr

/-- The estimates with a larger constant. -/
theorem IsMovingStart.mono (h : IsMovingStart he u w v m K τ ρ χ W A φ) (hK : K ≤ K')
    (hρ : 0 < ρ) : IsMovingStart he u w v m K' τ ρ χ W A φ := by
  have hΛ (t : ℝ) (y : Y) : 0 < localScale w (ρ ^ 2) t y := localScale_pos (by positivity)
  refine { h with
    norm_perturbation_le := fun t y => (h.norm_perturbation_le t y).trans (by gcongr)
    norm_pathDeriv_le := fun t y i => (h.norm_pathDeriv_le t y i).trans (by gcongr)
    norm_spinor_le := fun t y => (h.norm_spinor_le t y).trans
      (mul_le_mul_of_nonneg_right hK (hΛ t y).le)
    hasSmallSquares := h.hasSmallSquares.of_le hK
    hasSmallMeans := h.hasSmallMeans.of_le hK
    exists_clock := ?_
    pathMean_scale_le := fun f hf => (h.pathMean_scale_le f hf).trans ?_ }
  · obtain ⟨U, hU, h1, h2⟩ := h.exists_clock
    exact ⟨U, hU, fun i t y => ⟨(h1 i t y).1.trans (mul_le_mul_of_nonneg_right hK
      (pathMean_nonneg _)), fun ht => (h1 i t y).2 (hK.trans ht)⟩, h2.mono hK⟩
  · gcongr

omit [T2Space Y] in
/-- Functions that are not zero have a positive norm. -/
theorem IsCompactPath.pathMean_pos (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → Y → E} (hf : IsCompactPath f) (h0 : f ≠ 0) :
    0 < pathMean e f := by
  have := isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 ht
  exact Real.sqrt_pos.2 ((hf.1.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hf.2.mono fun p hp h => hp (by simp [show f p.1 p.2 = 0 from h])) (fun p => sq_nonneg _)
    (x := (t, y)) (pow_ne_zero 2 (norm_ne_zero_iff.2 hy)))

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The derivative of the clock is a test field. -/
theorem isTestField_clockField {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    {η : Y → Fin 3 → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) :
    IsTestField univ (clockField he b η) := by
  let L : (Fin 3 → ℝ) →L[ℝ] SpinorPair :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm ∘L .inl ℝ ℍ[ℝ] ℍ[ℝ] ∘L ((2 : ℝ) • imQCLM)
  have h1 : clockField he b η =
      fun t y => b t • L fun k => frameCurl he (fun i y => η y i) k y := by
    funext t y
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ (smul_zero _).symm)
    exact (congrArg (· • _) (mul_comm 2 (b t))).trans (mul_smul _ _ _)
  rw [h1]
  exact isTestField_smul (L.contMDiff.comp (FrameHodge.contMDiff_frameCurl_pi he hη)) hb hbc

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Constant starts**: the ends of a start are starts themselves, for any clocks. -/
theorem exists_isMovingStart_const {b : Fin l → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hbc : ∀ i, HasCompactSupport (b i)) {η : Fin l → Y → Fin 3 → ℝ}
    (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i)) (h0 : ∀ i, clockField he (b i) (η i) ≠ 0)
    (K : ℝ) : ∃ K' : ℝ, ∀ (τ ρ : ℝ) (w v m : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) {k : ℕ}
      (W : Fin k → ℝ → Y → SpinorPair) (A φ : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ →
      IsMovingStart he u w v m K τ ρ χ W A φ → ∀ s, s = ρ ^ τ ∨ s = -ρ ^ τ →
        IsMovingStart he u (fun _ => w s) (fun _ => v s) (fun _ => m s) K' τ ρ (fun _ => χ s)
          (fun i => clockField he (b i) (η i)) (fun _ => A s) (fun _ => φ s) := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ i, ∀ t ∈ tsupport (b i), ‖t‖ ≤ R := by
    choose R h1 using fun i => (hbc i).isCompact.isBounded.exists_norm_le
    obtain ⟨R₀, h2⟩ := (finite_range R).bddAbove
    exact ⟨R₀, fun i t ht => (h1 i t ht).trans (h2 ⟨i, rfl⟩)⟩
  refine ⟨max K (|R| + 1), fun τ ρ w v m χ _ W A φ hρ h s hs => ?_⟩
  replace h := h.mono (le_max_left K (|R| + 1)) (by positivity)
  obtain ⟨k, hk⟩ : ∃ k, k = max K (|R| + 1) := ⟨_, rfl⟩
  have hRk : |R| + 1 ≤ k := hk ▸ le_max_right _ _
  rw [← hk] at h ⊢
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ ∈ ({-1, 1} : Set ℝ), s = σ * ρ ^ τ := by
    rcases hs with rfl | rfl
    exacts [⟨1, by simp, by rw [one_mul]⟩, ⟨-1, by simp, by rw [neg_one_mul]⟩]
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have H (R : ℝ) : ∃ c, ∀ t, |t| ≤ R → k ≤ |c + t| ∧ w (c + t) = w (σ * ρ ^ τ) ∧
      v (c + t) = v (σ * ρ ^ τ) ∧ m (c + t) = m (σ * ρ ^ τ) ∧ χ (c + t) = χ (σ * ρ ^ τ) ∧
        A (c + t) = A (σ * ρ ^ τ) ∧ φ (c + t) = φ (σ * ρ ^ τ) := by
    refine ⟨σ * (max (ρ ^ τ) k + R), fun t ht => ?_⟩
    have h1 : σ * (max (ρ ^ τ) k + R) + t = σ * (max (ρ ^ τ) k + R + σ * t) := by
      linear_combination (-t) * hσ2
    have h2 : max (ρ ^ τ) k ≤ max (ρ ^ τ) k + R + σ * t := by
      have h3 := abs_le.1 ht
      rcases hσ with rfl | rfl <;> linarith
    rw [h1]
    refine ⟨?_, h.eq_end σ hσ _ ((le_max_left _ _).trans h2)⟩
    have h3 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [abs_mul, h3, one_mul]
    exact ((le_max_right _ _).trans h2).trans (le_abs_self _)
  obtain ⟨S, hS⟩ : ∃ S, S = σ * ρ ^ τ := ⟨_, rfl⟩
  rw [← hS] at H ⊢
  have hΛ (t : ℝ) (y : Y) : 0 ≤ localScale w (ρ ^ 2) t y := (localScale_pos (by positivity)).le
  have hΛc {t : ℝ} (ht : w t = w S) :
      localScale w (ρ ^ 2) t = localScale (fun _ => w S) (ρ ^ 2) t :=
    funext fun y => by simp only [localScale, ht]
  have hE (R : ℝ) : ∃ c, ∀ t, |t| < R → pathError he u w A φ (c + t) =
      pathError he u (fun _ => w S) (fun _ => A S) (fun _ => φ S) t := by
    obtain ⟨c, hc⟩ := H R
    refine ⟨c, fun t ht => pathError_shift (hc t ht.le).2.1 ?_ ?_⟩ <;>
      filter_upwards [(continuous_abs.tendsto t).eventually (gt_mem_nhds ht)] with s hs
    exacts [(hc s hs.le).2.2.2.2.2.1, (hc s hs.le).2.2.2.2.2.2]
  exact {
    contMDiff_perturbation := h.contMDiff_perturbation.comp (contMDiff_const.prodMk contMDiff_snd)
    contMDiff_unit := h.contMDiff_unit.comp (contMDiff_const.prodMk contMDiff_snd)
    dotProduct_unit := fun _ => h.dotProduct_unit S
    contMDiff_form := h.contMDiff_form.comp (contMDiff_const.prodMk contMDiff_snd)
    contMDiff_spinor := h.contMDiff_spinor.comp (contMDiff_const.prodMk contMDiff_snd)
    eq_end := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    isTame_end := fun _ _ => hS ▸ h.isTame_end σ hσ
    norm_perturbation_le := fun _ => h.norm_perturbation_le S
    norm_pathDeriv_le := fun t y i => by
      obtain ⟨c, hc⟩ := H (|t| + 1)
      rw [← pathDeriv_shift (V := w) (c := c)]
      · exact h.norm_pathDeriv_le _ y i
      · filter_upwards [(continuous_abs.tendsto t).eventually
          (gt_mem_nhds (lt_add_one |t|))] with s hs
        exact (hc s hs.le).2.1
    norm_le := fun t y => by
      obtain ⟨c, hc⟩ := hE (|t| + 1)
      refine ⟨(h.norm_le S y).1, (h.norm_le S y).2.1, ?_⟩
      rw [← hc t (lt_add_one _)]
      exact (h.norm_le _ y).2.2
    norm_spinor_le := fun _ => h.norm_spinor_le S
    windowMean_le := fun s => by
      obtain ⟨c, hc⟩ := hE (|s| + 2)
      refine le_trans (le_of_eq ?_) (h.windowMean_le (c + s))
      rw [← windowMean_comp_add he]
      refine congrArg Real.sqrt
        (setIntegral_congr_fun (measurableSet_Icc.prod .univ) fun p hp => ?_)
      simp only
      rw [hc p.1]
      exact abs_lt.2 ⟨by linarith [neg_abs_le s, hp.1.1], by linarith [le_abs_self s, hp.1.2]⟩
    isUniformlyOnto := h.isUniformlyOnto.of_shift he
      (h.isUniformlyOnto.continuous_cutoff.comp (continuous_const.prodMk continuous_snd))
      (h.isUniformlyOnto.continuous_plane.comp (continuous_const.prodMk continuous_snd))
      fun R => (H R).imp fun c hc t ht => (hc t ht).2.2
    hasSmallSquares := h.hasSmallSquares.of_shift hΛ fun R => (H R).imp fun c hc t ht =>
      ⟨(hc t ht).2.2.1, (hc t ht).2.2.2.1, (hc t ht).2.2.2.2.1, hΛc (hc t ht).2.1,
        (hc t ht).2.2.2.2.2⟩
    hasSmallMeans := h.hasSmallMeans.of_shift hΛ fun R => (H R).imp fun c hc t ht =>
      ⟨hΛc (hc t ht).2.1, (hc t ht).2.2.2.2.2⟩
    exists_clock := by
      obtain ⟨U, -, -, h2⟩ := h.exists_clock
      refine ⟨fun _ _ _ => 0, fun _ => ⟨⟨contMDiff_const, .zero, subset_univ _⟩, fun _ _ => rfl⟩,
        ?_⟩
      have h3 : (fun i t y => clockField he (b i) (η i) t y - pathHessian he u (-1) (fun _ => A S)
          (fun _ => φ S) (fun _ _ => 0) t y) = fun i => clockField he (b i) (η i) := by
        funext i t y
        simp [pathHessian, ← symbolBilin_apply, VortexSurface.pathDeriv, frameDeriv_fun_const,
          fieldTerm]
      have hW (i : Fin l) := isTestField_clockField (he := he) (hb i) (hbc i) (hη i)
      rw [h3]
      refine ⟨fun i t y => ⟨?_, fun _ => rfl⟩, h2.of_shift hu hu0 h.contMDiff_form
        h.contMDiff_spinor (fun R => (H R).imp fun c hc t ht =>
          ⟨(hc t ht).1, (hc t ht).2.2.2.2.2⟩) hW
        (fun i => (hW i).isCompactPath.pathMean_pos he (h0 i)) fun i t y ht => ?_⟩
      · rw [norm_zero]
        exact mul_nonneg (by linarith [abs_nonneg R]) (pathMean_nonneg _)
      · have h4 : b i t = 0 := image_eq_zero_of_notMem_tsupport fun h => by
          linarith [hR i t h, le_abs_self R, Real.norm_eq_abs t]
        simp [clockField, h4]
    pathMean_scale_le := fun f hf => by
      obtain ⟨R, hR⟩ := hf.exists_forall_eq_zero
      obtain ⟨c, hc⟩ := H R
      have h2 (t : ℝ) (y : Y) : f t y = 0 ∨ w (c + t) = w S ∧ φ (c + t) = φ S := by
        by_cases ht : |t| ≤ R
        · exact .inr ⟨(hc t ht).2.1, (hc t ht).2.2.2.2.2.2⟩
        · exact .inl (hR t y (not_le.1 ht))
      have h3 := h.pathMean_scale_le _ (hf.comp_add (-c))
      have h4 (i : Fin 4) := pathMean_comp_add he (-c)
        fun t y => VortexSurface.pathDeriv e f t y (unit i)
      have h5 : pathMean e (fun t y => localScale w (ρ ^ 2) t y * f (-c + t) y) =
          pathMean e fun t y => localScale (fun _ => w S) (ρ ^ 2) t y * f t y :=
        pathMean_shift (c := c) he fun t y => by
          rw [neg_add_cancel_left]
          rcases h2 t y with h | h
          · rw [h, mul_zero, mul_zero]
          · exact congrArg (· * f t y) (congrFun (hΛc h.1) y)
      have h6 : pathMean e (fun t y => ‖φ t y‖ * f (-c + t) y) =
          pathMean e fun t y => ‖φ S y‖ * f t y := pathMean_shift (c := c) he fun t y => by
        rw [neg_add_cancel_left]
        rcases h2 t y with h | h
        · rw [h, mul_zero, mul_zero]
        · rw [h.2]
      simp only [pathDeriv_comp_add, h4] at h3
      rwa [h5, h6] at h3 }

end SeibergWitten.VortexSurface
