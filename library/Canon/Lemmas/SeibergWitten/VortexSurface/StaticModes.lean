/-
Modes of curves that do not move and have the same ends.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndModes
import Canon.Lemmas.SeibergWitten.VortexSurface.EndRules
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.TemporalGauge

/-!
# Modes of curves that do not move

The modes of functions on the strip of a curve that does not move are the same at all times. So if
two such curves have the same limits, then the modes of all functions are near each other, up to a
gauge transformation, and not only those of late functions.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsStatic.mode_shift`: modes at another time.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.five_le_weight`: the weight at the limits.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_static_sub_le`: **the modes are near
  each other.**
-/

open Complex FloerAnalysis Manifold MeasureTheory Set Filter Topology
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

/-- Cut-off functions of both coordinates are bounded, with their derivatives. -/
theorem FloerAnalysis.IsEdgeCutoff.exists_norm_fderiv_le {g : ℕ} {p q : Fin g → Bool → ℝ}
    {η : Fin g → ℝ → ℝ} (hη : IsEdgeCutoff p q η) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {M : ℝ}
    (hψ1 : ∀ t, |ψ t| ≤ 1) (hψ' : ∀ t, |deriv ψ t| ≤ M) : ∃ K, ∀ j (z : ℂ),
      |η j z.re * ψ z.im| ≤ K ∧ ‖fderiv ℝ (fun z : ℂ => η j z.re * ψ z.im) z‖ ≤ K := by
  have h1 (j : Fin g) : HasCompactSupport (η j) := .intro isCompact_Icc fun s hs =>
    hη.eq_zero fun h => hs (Ioo_subset_Icc_self h)
  choose D hD using fun j =>
    (h1 j).deriv.exists_bound_of_continuous ((hη.contDiff j).continuous_deriv (by simp))
  have hM : 0 ≤ M := (abs_nonneg _).trans (hψ' 0)
  refine ⟨∑ j, |D j| + (1 + M), fun j z => ?_⟩
  have h2 : |D j| ≤ ∑ j, |D j| :=
    Finset.single_le_sum (f := fun j => |D j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  have h3 : |η j z.re| ≤ 1 := by
    rw [abs_of_nonneg (hη.mem_Icc j _).1]
    exact (hη.mem_Icc j _).2
  have h4 := hψ1 z.im
  have h5 := (hD j z.re).trans (le_abs_self _)
  rw [Real.norm_eq_abs] at h5
  constructor
  · rw [abs_mul]
    linarith [mul_le_one₀ h3 (abs_nonneg _) h4, abs_nonneg (D j)]
  · have h6 := ((hη.contDiff j).differentiable (by simp) z.re).hasDerivAt.comp_hasFDerivAt z
      reCLM.hasFDerivAt
    have h7 := (hψ.differentiable (by simp) z.im).hasDerivAt.comp_hasFDerivAt z imCLM.hasFDerivAt
    have h8 : HasFDerivAt (fun z : ℂ => η j z.re * ψ z.im) _ z := h6.mul h7
    rw [h8.fderiv]
    refine (norm_add_le _ _).trans ?_
    have h9 := hψ' z.im
    simp only [norm_smul, Function.comp_apply, reCLM_norm, imCLM_norm, Real.norm_eq_abs, mul_one]
    nlinarith [abs_nonneg (D j), abs_nonneg (η j z.re), abs_nonneg (deriv (η j) z.re),
      abs_nonneg (ψ z.im), abs_nonneg (deriv ψ z.im)]

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {c : ℝ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {κ ρ : ℝ} {f : ℂ → ℝ}

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem pathDeriv_static (σ : Y → ℍ[ℝ]) (t t' : ℝ) (y : Y) :
    pathDeriv e (fun _ => σ) t y = pathDeriv e (fun _ => σ) t' y :=
  funext fun h => by simp [pathDeriv]

/-- Modes of a static curve at two times. -/
private theorem mode_static (v : Y → Fin 3 → ℝ) (σ : Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y)
    {w w' : ℝ → Y → ℍ[ℝ]} {t t' : ℝ} {y : Y}
    (h : spread (fun _ => σ) d foot w t y = spread (fun _ => σ) d foot w' t' y) :
    unitMode he u (fun _ => v) κ f (fun _ => σ) d foot w ρ t y =
      unitMode he u (fun _ => v) κ f (fun _ => σ) d foot w' ρ t' y ∧
    unitComode he u κ f (fun _ => σ) d foot w ρ t y =
      unitComode he u κ f (fun _ => σ) d foot w' ρ t' y := by
  simp only [unitMode, unitComode, mode, comode, normalField, normalVector, h,
    pathDeriv_static σ t t' y]
  trivial

/-- **Functions on the strip of a static curve**, at another time. -/
theorem WideCurve.IsStatic.mode_shift {Q : WideCurve Y g} (hQ : Q.IsStatic c) (hc : 0 < c)
    (hR : IsRetraction e Q.σ Q.d Q.foot Q.R) (a : ℂ → EuclideanSpace ℂ (Fin g)) (s t : ℝ) (y : Y) :
    Q.mode he u κ f ρ (fun z => a (z - s * I)) t y = Q.mode he u κ f ρ a (t - c * s) y ∧
      Q.comode he u κ f ρ (fun z => a (z - s * I)) t y = Q.comode he u κ f ρ a (t - c * s) y := by
  have hv : Q.v = fun _ => Q.v 0 := funext hQ.field_eq
  have hσ : Q.σ = fun _ => Q.σ 0 := funext hQ.section_eq
  have h1 {M : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
      (hM : ∀ t y, Q.σ 0 y = 0 → M (t, y) = M (0, y))
      (hML : ∀ y, M (0, y) ≠ 0 → Q.L (0, y) ≠ 0 ∨ Q.L' (0, y) ≠ 0) :
      spread (fun _ => Q.σ 0) Q.d Q.foot (fun t y => M (t, y) (a (Q.π (t, y) - s * I))) t y =
        spread (fun _ => Q.σ 0) Q.d Q.foot (fun t y => M (t, y) (a (Q.π (t, y))))
          (t - c * s) y := by
    have hd := hR.pos
    rw [spread, spread]
    change tubeCutoff Q.σ Q.d 0 y • _ = tubeCutoff Q.σ Q.d 0 y • _
    rcases lt_or_ge ‖Q.σ 0 y‖ Q.d with h2 | h2
    · have h3 : Q.σ 0 (Q.foot (0, y)).2 = 0 := by
        have h4 := hR.eq_zero (0, y) h2
        rwa [hQ.foot_eq 0 y h2] at h4
      rw [hQ.foot_eq t y h2, hQ.foot_eq (t - c * s) y h2]
      generalize (Q.foot (0, y)).2 = y' at h3
      dsimp only
      rw [hM t _ h3, hM (t - c * s) _ h3]
      by_cases h4 : M (0, y') = 0
      · simp only [h4, zero_apply]
      rw [hQ.proj_eq t y' h3 (hML y' h4), hQ.proj_eq (t - c * s) y' h3 (hML y' h4)]
      congr 3
      apply Complex.ext
      · simp
      · simp [sub_div, mul_div_cancel_left₀ s hc.ne']
    · rw [tubeCutoff_eq_zero hd (by linarith), zero_smul, zero_smul]
  have h2 := mode_static (he := he) (u := u) (κ := κ) (ρ := ρ) (f := f) (Q.v 0) (Q.σ 0) Q.d Q.foot
    (h1 (fun t y h => (hQ.lift_eq t y h).1) fun _ => .inl)
  have h3 := mode_static (he := he) (u := u) (κ := κ) (ρ := ρ) (f := f) (Q.v 0) (Q.σ 0) Q.d Q.foot
    (h1 (fun t y h => (hQ.lift_eq t y h).2) fun _ => .inr)
  rw [WideCurve.mode, WideCurve.mode, WideCurve.comode, WideCurve.comode, hv, hσ]
  exact ⟨h2.1, h3.2⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Static functions have ends. -/
private theorem hasEnd_const (x : Y → ℍ[ℝ]) : HasEnd e x fun _ => x := by
  refine ⟨1, one_pos, fun l => ⟨0, fun t _ y => ?_⟩⟩
  have h1 : (fun (_ : ℝ) z => x z - x z) = fun _ _ => 0 := by simp
  rw [h1, pathDerivs_eq_zero isOpen_univ (fun _ _ => rfl) l (t, y) (mem_univ _)]
  simp

variable [MeasurableSpace Y] [BorelSpace Y]

include he in
/-- The mean of a field does not see the time. -/
private theorem pathMean_shift [CompactSpace Y] {W : Type*} [NormedAddCommGroup W]
    (V : ℝ → Y → W) (s : ℝ) : pathMean e (fun t y => V (t - s) y) = pathMean e V := by
  have := isFiniteMeasure_frameVolume he
  have h1 : MeasurePreserving (fun p : ℝ × Y => (p.1 - s, p.2)) (volume.prod (frameVolume e))
      (volume.prod (frameVolume e)) :=
    (measurePreserving_sub_right volume s).prod (.id _)
  have h2 : MeasurableEmbedding fun p : ℝ × Y => (p.1 - s, p.2) :=
    ((MeasurableEquiv.subRight s).prodCongr (.refl Y)).measurableEmbedding
  exact congrArg Real.sqrt (h1.integral_comp h2 fun p => ‖V p.1 p.2‖ ^ 2)

/-- The energy of a function on a strip does not see the time. -/
private theorem integral_strip_shift {α β : ℝ} (a : ℂ → EuclideanSpace ℂ (Fin g)) (s : ℝ) :
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a (z - s * I)‖ ^ 2 +
      ‖fderiv ℝ (fun z => a (z - s * I)) z‖ ^ 2) =
        ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2) := by
  have hs : MeasurableSet {z : ℂ | z.re ∈ Icc α β} := measurableSet_Icc.preimage measurable_re
  rw [← integral_indicator hs, ← integral_indicator hs]
  refine Eq.trans (congrArg _ (funext fun z => ?_)) (integral_sub_right_eq_self _ (s * I : ℂ))
  have h2 : (z - s * I : ℂ).re = z.re := by simp
  simp only [indicator, mem_ofPred_eq, fderiv_comp_sub, h2]

namespace WideCurve

variable {X X₁ : WideCurve Y g} {Q : LiftEnd Y g}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] in
/-- Zeros of a static curve are late zeros. -/
private theorem tendsto_lateZeros_static (hs : X.IsStatic c) {y : Y} (h0 : X.σ 0 y = 0) :
    Tendsto (fun t : ℝ => (t, y)) atTop (lateZeros X.σ 1 y) := by
  refine tendsto_lateZeros.2 ⟨tendsto_id.congr fun t => (one_mul t).symm, tendsto_const_nhds,
    .of_forall fun t => ?_⟩
  rw [hs.section_eq]
  exact h0

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Zeros of a static curve with a field are limits. -/
theorem IsStatic.mem_of_isEnd (hs : X.IsStatic c) {I : Fin g → Set ℝ}
    (hQ : Q.IsEnd e c 1 I X.σ X.π X.L X.L') {t : ℝ} {y : Y}
    (h : (t, y) ∈ stripZeros X.σ X.π X.L X.L' I) : y ∈ Q.Z := by
  obtain ⟨h0, j, b, h1, h2⟩ := h
  dsimp only at h0 h1 h2
  rw [hs.section_eq] at h0
  have h3 := hs.lift_eq t y h0
  rw [h3.1, h3.2] at h2
  have h4 := h2.imp (fun h4 (h5 : X.L (0, y) = 0) => h4 (by rw [h5, zero_apply]))
    fun h4 (h5 : X.L' (0, y) = 0) => h4 (by rw [h5, zero_apply])
  rw [hs.proj_eq t y h0 h4] at h1
  refine hQ.mem ((tendsto_lateZeros_static hs h0).frequently (.of_forall fun t' =>
    ⟨?_, j, b, ?_, ?_⟩))
  · rw [hs.section_eq]
    exact h0
  · rw [hs.proj_eq t' y h0 h4]
    exact h1
  · rwa [(hs.lift_eq t' y h0).1, (hs.lift_eq t' y h0).2]

variable {K κ' A r ℓ α β h K₁ κ₁ A₁ ℓ₁ h₁ : ℝ} {p q q' p₁ q₁ : Fin g → Bool → ℝ}
  {η : Fin g → ℝ → ℝ}

/-- **The weight of a static curve** is large at the limits. -/
theorem IsWide.five_le_weight (hX : X.IsWide he u K κ' A r ℓ α β h p q q')
    (hs : X.IsStatic c) (hZ : X.Z = ∅) {I : Fin g → Set ℝ}
    (hQ : Q.IsEnd e c 1 I X.σ X.π X.L X.L') {y : Y} (hy : y ∈ Q.Z) (h0 : X.σ 0 y = 0) {j : Fin g}
    {b : EuclideanSpace ℂ (Fin g)} (hj : Q.s y ∈ Ioo (q' j false - r) (q' j true + r))
    (hb : pathDeriv e (fun _ => X.σ 0) 0 y (Q.E y b) ≠ 0) (t : ℝ) : 5 ≤ X.w t y := by
  have h1 := tendsto_lateZeros_static hs h0
  obtain ⟨F, F', H, h2⟩ := hQ.exists_motion
  have h3 := h2 y hy
  have h4 : X.L (0, y) b = pathDeriv e (fun _ => X.σ 0) 0 y (Q.E y b) := by
    have h5 := ((derivMap e (fun _ => X.σ 0) (0, y)).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ ℍ[ℝ] b).continuous.tendsto _).comp (h3.motion.comp h1))
    rw [ContinuousLinearMap.apply_apply, derivMap_apply] at h5
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h5
    filter_upwards [h1 h3.eventually_eq] with t h6
    have h7 := (h6 b).1
    rw [(hs.lift_eq t y h0).1, funext hs.section_eq] at h7
    change _ = derivMap e (fun _ => X.σ 0) (0, y) (F (t, y) b)
    rw [h7, derivMap_apply, pathDeriv_static _ 0 t]
  have h5 : X.L (0, y) ≠ 0 := fun h5 => hb (by rw [← h4, h5, zero_apply])
  have h6 (t : ℝ) := hs.proj_eq t y h0 (.inl h5)
  have h7 : (X.π (t, y)).re = Q.s y := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun t' => ?_)
      ((continuous_re.tendsto _).comp (h3.place.comp h1))
    have h8 : (X.π (t, y)).re = (X.π (t', y)).re := by rw [h6 t, h6 t']
    simp [h8]
  refine hX.le_weight t y (by rw [hs.section_eq]; exact h0) j ⟨by simp [hZ], ?_⟩
  rwa [h7]

/-- **Static curves with the same ends have near modes**, up to a gauge transformation. -/
theorem IsWide.exists_pathMean_static_sub_le [T2Space Y] [CompactSpace Y]
    (hX : X.IsWide he u K κ' A r ℓ α β h p q q')
    (hX₁ : X₁.IsWide he u K₁ κ₁ A₁ r ℓ₁ α β h₁ p₁ q₁ q') (hr : 0 < r) (hc : 0 < c)
    (hs : X.IsStatic c) (hs₁ : X₁.IsStatic c) (hZ : X.Z = ∅) (hZ₁ : X₁.Z = ∅)
    (hQ : Q.IsEnd e c 1 (fun j => Icc (q' j false - r / 2) (q' j true + r / 2)) X.σ X.π X.L X.L')
    (hQ₁ : Q.IsEnd e c 1 (fun j => Icc (q' j false - r / 2) (q' j true + r / 2)) X₁.σ X₁.π X₁.L
      X₁.L') (h0 : ∀ y ∈ Q.Z, X.v 0 y = X₁.v 0 y ∧ ∀ᶠ z in 𝓝 y, X.σ 0 z = 0 ↔ X₁.σ 0 z = 0)
    (hQZ : IsClosed Q.Z)
    (hne : ∀ y ∈ Q.Z, ∃ j b, Q.s y ∈ Ioo (q' j false - r) (q' j true + r) ∧
      pathDeriv e (fun _ => X₁.σ 0) 0 y (Q.E y (EuclideanSpace.single j b)) ≠ 0)
    (hf : IsProfile κ f) (hκ : 0 < κ) {p₂ : Fin g → Bool → ℝ} (hη : IsEdgeCutoff p₂ q η) {ε : ℝ}
    (hε : 0 < ε) : ∃ ρ₀ δ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (w : Y → ℂ), ρ₀ ≤ ρ → Continuous w →
      (∀ y, ‖w y‖ = 1) → (∀ t y, 0 < X.w t y → 0 < X₁.w t y →
        ‖√(X.μ t y) • vortexSpinor κ f ρ X.σ X.B t y - spinorSMul (direction he u y) (w y)
          (√(X₁.μ t y) • vortexSpinor κ f ρ X₁.σ X₁.B t y)‖ ≤ δ * ρ) →
      ∀ a : ℂ → EuclideanSpace ℂ (Fin g), ContDiff ℝ ∞ a → HasCompactSupport a →
        let b := cutStrip η 1 a
        let E := √(∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2))
        pathMean e (fun t y => X.mode he u κ f ρ b t y -
          gaugePair (direction he u y) (w y) (X₁.mode he u κ f ρ b t y)) ≤ ε * E ∧
        pathMean e (fun t y => X.comode he u κ f ρ b t y -
          gaugePair (direction he u y) (w y) (X₁.comode he u κ f ρ b t y)) ≤ ε * E := by
  have hS := hX.isCurveSetting
  have hS₁ := hX₁.isCurveSetting
  have e1 (V : WideCurve Y g) (hV : V.IsStatic c) : HasEnd e (V.σ 0) fun t => V.σ (1 * t) := by
    rw [show (fun t => V.σ (1 * t)) = fun _ => V.σ 0 from funext fun t => hV.section_eq _]
    exact hasEnd_const _
  have e2 (V : WideCurve Y g) (hV : V.IsStatic c) :
      HasEnd e (fun y => imQ (V.v 0 y)) fun t y => imQ (V.v (1 * t) y) := by
    rw [show (fun t y => imQ (V.v (1 * t) y)) = fun _ y => imQ (V.v 0 y) from
      funext fun t => by rw [hV.field_eq]]
    exact hasEnd_const _
  have e3 (V : ℝ → Y → ℍ[ℝ])
      (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => V p.1 p.2) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (V 0) := IsSmoothFunctionFamily.contMDiff hV 0
  have e4 {V : ℝ → Y → Fin 3 → ℝ}
      (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => V p.1 p.2) :
      Continuous fun y => imQ (V 0 y) := imQCLM.continuous.comp
    (hV.continuous.comp (by fun_prop : Continuous fun y : Y => ((0 : ℝ), y)))
  -- late functions
  let χ (j : Fin g) (z : ℂ) : ℝ := η j z.re * Real.smoothTransition z.im
  have hχ (j : Fin g) : ContDiff ℝ ∞ (χ j) :=
    ((hη.contDiff j).comp reCLM.contDiff).mul (Real.smoothTransition.contDiff.comp imCLM.contDiff)
  have hχT (j : Fin g) (z : ℂ) (hz : z ∈ tsupport (χ j)) : 0 ≤ 1 * z.im ∧
      z.re ∈ Icc (q' j false - r / 2) (q' j true + r / 2) := by
    rw [one_mul]
    refine closure_minimal (fun z hz => ?_) ((isClosed_Ici.preimage continuous_im).inter
      (isClosed_Icc.preimage continuous_re)) hz
    constructor
    · exact (not_le.1 fun h => hz (mul_eq_zero_of_right _
        (Real.smoothTransition.zero_of_nonpos h))).le
    · have h1 : z.re ∈ Ioo (q j false) (q j true) :=
        by_contra fun h => hz (mul_eq_zero_of_left (hη.eq_zero h) _)
      exact ⟨by linarith [(hX.hasBarriers.left j).2.1, h1.1],
        by linarith [(hX.hasBarriers.right j).2.2.1, h1.2]⟩
  have hχK := hη.exists_norm_fderiv_le Real.smoothTransition.contDiff
    (fun t => (abs_of_nonneg (Real.smoothTransition.nonneg t)).trans_le
      (Real.smoothTransition.le_one t))
    fun t => (abs_of_nonneg (Real.deriv_smoothTransition_nonneg t)).trans_le
      (Real.deriv_smoothTransition_le t)
  obtain ⟨ρ₀, δ, hδ, h1⟩ := hX.exists_pathMean_turned_sub_le hX₁ hr hQ hQ₁ hc abs_one
    (e3 _ hS.isNormalSection.contMDiff).continuous (e1 X hs) (e3 _ hS₁.isNormalSection.contMDiff)
    (e1 X₁ hs₁) (fun y hy => (h0 y hy).2) (e4 hS.contMDiff) (e4 hS₁.contMDiff) (e2 X hs) (e2 X₁ hs₁)
    (fun y hy => congrArg imQ (h0 y hy).1) hQZ hne (T := 0)
    (by simp [hZ, hZ₁]) hf hκ hχ hχT hχK hε
  refine ⟨ρ₀, δ, hδ, fun ρ w hρ hw hw1 hev a ha hac => ?_⟩
  obtain ⟨T, hT⟩ := h1 ρ w hρ hw hw1 (.of_forall fun t y => by
    rw [one_mul]
    exact hev t y)
  intro b E
  -- the function at a late time
  obtain ⟨R, hR⟩ := hac.isCompact.isBounded.exists_norm_le
  obtain ⟨s, hs1⟩ : ∃ s : ℝ, s = |T| + 1 + |R| := ⟨_, rfl⟩
  have k1 {z : ℂ} (hz : z ∈ tsupport fun z => a (z - s * I)) : max T 1 ≤ z.im := by
    have k2 : z - s * I ∈ tsupport a :=
      tsupport_comp_subset_preimage a (f := fun z : ℂ => z - s * I) (by fun_prop) hz
    have k3 := (abs_le.1 ((abs_im_le_norm _).trans (hR _ k2))).1
    rw [show (z - s * I).im = z.im - s by simp] at k3
    exact max_le (by linarith [le_abs_self T, le_abs_self R])
      (by linarith [abs_nonneg T, le_abs_self R])
  have k2 := hT (fun z => a (z - s * I)) (ha.comp (contDiff_id.sub contDiff_const))
    (hac.comp_homeomorph (Homeomorph.subRight (s * I : ℂ))) fun z hz => by
      rw [one_mul]
      exact (le_max_left _ _).trans (k1 hz)
  have k3 : (fun z => .toLp 2 fun j => χ j z • a (z - s * I) j : ℂ → EuclideanSpace ℂ (Fin g)) =
      fun z => b (z - s * I) := by
    funext z
    refine PiLp.ext fun j => ?_
    change χ j z • a (z - s * I) j = (η j (z - s * I).re * 1) • a (z - s * I) j
    by_cases hz : z ∈ tsupport fun z => a (z - s * I)
    · rw [show χ j z = η j z.re * _ from rfl,
        Real.smoothTransition.one_of_one_le ((le_max_right _ _).trans (k1 hz))]
      simp
    · rw [show a (z - s * I) = 0 from
        image_eq_zero_of_notMem_tsupport (f := fun z => a (z - s * I)) hz]
      simp
  dsimp only at k2
  rw [k3, integral_strip_shift] at k2
  have k4 (V : WideCurve Y g) (hV : V.IsStatic c) (h : IsRetraction e V.σ V.d V.foot V.R)
      (t : ℝ) (y : Y) := hV.mode_shift (he := he) (u := u) (κ := κ) (ρ := ρ) (f := f) hc h b s t y
  simp only [k4 X hs hS.isRetraction, k4 X₁ hs₁ hS₁.isRetraction] at k2
  rw [← pathMean_shift (he := he) (fun t y => X.mode he u κ f ρ b t y -
      gaugePair (direction he u y) (w y) (X₁.mode he u κ f ρ b t y)) (c * s),
    ← pathMean_shift (he := he) (fun t y => X.comode he u κ f ρ b t y -
      gaugePair (direction he u y) (w y) (X₁.comode he u κ f ρ b t y)) (c * s)]
  exact k2

end WideCurve

end SeibergWitten.VortexSurface
