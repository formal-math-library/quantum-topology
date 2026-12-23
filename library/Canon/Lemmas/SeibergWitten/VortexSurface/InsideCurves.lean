/-
Static holomorphic curves and their couplings, if the frames change but not near the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CopyModes
import Canon.Lemmas.SeibergWitten.VortexSurface.CouplingDistance
import Canon.Lemmas.SeibergWitten.VortexSurface.InsideLifts
import Canon.Lemmas.SeibergWitten.VortexSurface.InsideSettings

/-!
# Static curves in changed frames

If the frames of a closed three-manifold change, but not near the zeros of a static holomorphic
curve, then this is still a curve with a wide strip, and the modes of functions on the strip are the
same. So its static couplings in the two frames are nearly the same operators.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_inside`: **the curve** in the changed frames.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_norm_coupling_sub_le`: **the couplings.**
-/

open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.DiscSurface SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {g : ℕ} {e e₁ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
  {u₁ : (y : Y) → TangentSpace (𝓡 3) y} {U : Set Y}

/-- The modes of both types do not depend on the frames away from the curve. -/
private theorem unitMode_eq_of_isSameOn (hU : IsSameOn he he₁ u u₁ 0 0 U) {σ : ℝ → Y → ℍ[ℝ]} {d : ℝ}
    (hd : 0 < d) (h : ∀ t y, ‖σ t y‖ ≤ d → y ∈ U) (v : ℝ → Y → Fin 3 → ℝ) (κ : ℝ) (f : ℂ → ℝ)
    (foot : ℝ × Y → ℝ × Y) (w : ℝ → Y → ℍ[ℝ]) (ρ : ℝ) :
    unitMode he₁ u₁ v κ f σ d foot w ρ = unitMode he u v κ f σ d foot w ρ ∧
      unitComode he₁ u₁ κ f σ d foot w ρ = unitComode he u κ f σ d foot w ρ := by
  have h0 (t : ℝ) (y : Y) : unitMode he₁ u₁ v κ f σ d foot w ρ t y =
      unitMode he u v κ f σ d foot w ρ t y ∧
        unitComode he₁ u₁ κ f σ d foot w ρ t y = unitComode he u κ f σ d foot w ρ t y := by
    obtain h1 | h1 := le_total ‖σ t y‖ d
    · have hy := h t y h1
      simp only [unitMode, unitComode, mode, comode, normalField, hU.direction_eq y hy,
        hU.normalVector_eq hy, hU.pathDeriv_eq hy, and_self]
    · obtain ⟨T, T', hT⟩ := exists_linearMap_modes he u v κ f σ d foot ρ t y
      obtain ⟨T₁, T₁', hT₁⟩ := exists_linearMap_modes he₁ u₁ v κ f σ d foot ρ t y
      have h2 : spread σ d foot w t y = 0 := by
        rw [spread, tubeCutoff_eq_zero hd (by linarith), zero_smul]
      simp only [hT, hT₁, h2, map_zero, and_self]
  exact ⟨funext₂ fun t y => (h0 t y).1, funext₂ fun t y => (h0 t y).2⟩

namespace WideCurve

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {X X₁ : WideCurve Y g}

/-- **A static curve with a wide strip** stays wide, with the same modes, if the frames change but
not near its zeros. -/
theorem IsWide.exists_inside {K κ A r ℓ α β k c : ℝ} {p q q' : Fin g → Bool → ℝ}
    (hX : X.IsWide he u K κ A r ℓ α β k p q q') (hs : X.IsStatic c)
    (hU : IsSameOn he he₁ u u₁ 0 0 U) (hn : ∀ y, direction he₁ u₁ y = direction he u y)
    (hu₁ : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u₁ x⟩ : TangentBundle (𝓡 3) Y))) (hu₁0 : ∀ x, u₁ x ≠ 0)
    (hσ : ∀ y, X.σ 0 y = 0 → y ∈ U) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, 2 * d ≤ X.d ∧
      (∀ t y, ‖X.σ t y‖ ≤ d → y ∈ U) ∧ let X₁ := X.inside U d
      X₁.IsWide he₁ u₁ K κ A r ℓ α β k p q q' ∧ X₁.IsStatic c ∧
        ∀ (κ' : ℝ) (f : ℂ → ℝ) (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)),
          X₁.mode he₁ u₁ κ' f ρ a = mode he u κ' f ρ { X with d := d } a ∧
            X₁.comode he₁ u₁ κ' f ρ a = comode he u κ' f ρ { X with d := d } a := by
  obtain ⟨d₀, hd₀, h0⟩ := hX.exists_isCurveSetting_inside hs hU hn hu₁ hu₁0 hσ
  refine ⟨min d₀ (X.d / 2), lt_min hd₀ (half_pos hX.isCurveSetting.isRetraction.pos),
    fun d hd => ?_⟩
  have hdX : 2 * d ≤ X.d := by linarith [hd.2.trans (min_le_right _ _)]
  have hdX' : d ≤ X.d := by linarith [hd.1]
  obtain ⟨h1, h2, h3⟩ := h0 d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩
  have h4 := hX.weight.prodMk he (hX.isCurveSetting.isNormalSection.hasBoundedDerivs.1.comp he
    (contDiff_smoothTransition_norm hd.1))
  refine ⟨hdX, h1, { hX with
    isCurveSetting := h2
    isTransverseSection := h3
    isWideLift := hX.isWideLift_inside hU hn hd.1 hdX h1
    strength := hX.strength.of_frame he he₁
    exists_strength_sub_le := hX.exists_strength_sub_le.imp fun _ h p hp => h p hp.1
    weight := (h4.comp he (contDiff_fst.mul contDiff_snd)).of_frame he he₁
    mem_of_weight_pos := fun t y h => ?_
    le_weight := fun t y h j hj => ?_ },
    { hs with foot_eq := fun t y h => hs.foot_eq t y (h.trans_le hdX') }, fun κ' f ρ a =>
      ⟨(unitMode_eq_of_isSameOn hU hd.1 h1 X.v κ' f X.foot _ ρ).1,
        (unitMode_eq_of_isSameOn hU hd.1 h1 X.v κ' f X.foot _ ρ).2⟩⟩
  · have h5 : ‖X.σ t y‖ ≤ d := le_of_not_ge fun h5 =>
      right_ne_zero_of_mul h.ne' (tubeCutoff_eq_zero hd.1 (by linarith [hd.1]))
    exact ⟨hX.mem_of_weight_pos t y (pos_of_mul_pos_left h (Real.smoothTransition.nonneg _)),
      mem_univ t, h1 t y h5⟩
  · have h5 : ‖X.σ t y‖ = 0 := (congrArg _ h).trans norm_zero
    change 5 ≤ X.w t y * tubeCutoff X.σ d t y
    rw [tubeCutoff_eq_one hd.1 (by linarith [hd.1]), mul_one]
    exact hX.le_weight t y h j hj

variable [T2Space Y]

/-- **The couplings of two curves** in two frames are nearly the same at large scales, if the modes
of `X₁` are those of `X` in a narrow tube. They are fields over `U`, and the bounded operator `L`
does not change such fields. -/
theorem IsWide.exists_norm_coupling_sub_le {Z : StripSize g} (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') {d : ℝ} (hd : 0 < d)
    (hdX : 2 * d ≤ X.d)
    (hX₁ : X₁.IsWide he₁ u₁ Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) (hm : ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)),
      (∀ j, IsPlaneTest (stripPart Z.r X.Z Z.q' j) fun z => a z j) →
        X₁.mode he₁ u₁ (1 / 2) f ρ a = mode he u (1 / 2) f ρ { X with d := d } a ∧
        X₁.comode he₁ u₁ (1 / 2) f ρ a = comode he u (1 / 2) f ρ { X with d := d } a ∧
        tsupport (fun p : ℝ × Y => X₁.mode he₁ u₁ (1 / 2) f ρ a p.1 p.2) ⊆ univ ×ˢ U ∧
        tsupport (fun p : ℝ × Y => X₁.comode he₁ u₁ (1 / 2) f ρ a p.1 p.2) ⊆ univ ×ˢ U)
    {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}
    (hη : IsEdgeCutoff Z.p₁ Z.q η) (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1)
    (hτZ : Disjoint (tsupport τ) X.Z) (hτZ₁ : Disjoint (tsupport τ) X₁.Z) (M : ℝ) : ∃ C ρ₀ : ℝ,
    ∀ {ρ : ℝ} {A φ A₁ φ₁ : ℝ → Y → ℍ[ℝ]} {H H₁ : Type*} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ι₁ : (ℝ → Y → SpinorPair) → SquarePaths H₁}
      {L : H →L[ℝ] H₁} {n n' : IntervalFunctions g Z.α Z.β →L[ℝ] H}
      {k k' : IntervalFunctions g Z.α Z.β →L[ℝ] H₁}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι₁ V, ι₁ W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e₁))) →
      Dense {v | ∃ V, IsTestField univ V ∧ ι V = v} →
      Dense {v | ∃ V, IsTestField univ V ∧ ι₁ V = v} →
      (∀ V, IsTestField (univ ×ˢ U) V → L.compLpL 2 volume (ι V) = ι₁ V) → ‖L‖ ≤ M →
      X.IsNearCoupling he u Z f η τ 0 ρ A φ ι (n.compLpL 2 volume) (n'.compLpL 2 volume) →
      X₁.IsNearCoupling he₁ u₁ Z f η τ 0 ρ A₁ φ₁ ι₁ (k.compLpL 2 volume) (k'.compLpL 2 volume) →
        ‖k - L ∘L n‖ ≤ C / ρ ∧ ‖k' - L ∘L n'‖ ≤ C / ρ := by
  obtain ⟨C, hC, h1⟩ := hX.exists_pathMean_narrow_sub_le hf one_half_pos hd hdX
  obtain ⟨_, -, i1⟩ := hX.exists_abs_integral_mode_sub_le hf one_half_pos
  obtain ⟨_, -, i2⟩ := hX₁.exists_abs_integral_mode_sub_le hf one_half_pos
  obtain ⟨ρ₁, j1⟩ := hX.exists_pathMean_comode_le hf one_half_pos
  obtain ⟨ρ₂, j2⟩ := hX₁.exists_pathMean_comode_le hf one_half_pos
  refine ⟨|M| * C, max 1 (max ρ₁ ρ₂),
    fun {ρ A φ A₁ φ₁ H H₁ _ _ _ _ ι ι₁ L n n' k k'} hρ hι hι₁ hD hD₁ hL hM hn hk => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨r0, r1, r2⟩ := hρ
  have hρ0 := one_pos.trans_le r0
  have key {V V₁ : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hV₁ : IsTestField univ V₁)
      (hVU : IsTestField (univ ×ˢ U) V₁) {c c' : ℝ}
      (h2 : pathMean e (fun t y => V t y - V₁ t y) ≤ C / ρ * c) (h3 : c ≤ c') :
      ‖ι₁ V₁ - L.compLpL 2 volume (ι V)‖ ≤ |M| * C / ρ * c' := by
    rw [← hL V₁ hVU, norm_sub_rev, ← map_sub]
    refine (ContinuousLinearMap.le_of_opNorm_le _ ((ContinuousLinearMap.norm_compLpL_le L).trans
      (hM.trans (le_abs_self M))) _).trans ?_
    rw [norm_sub_eq_pathMean he hι hV hV₁, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) (abs_nonneg M)
  constructor <;> refine norm_sub_comp_le_of_isPlanePath (by positivity) fun a x ha hx => ?_
  all_goals
    obtain ⟨h2, h3, h4⟩ := hX.isPlaneTest_of_isStripTest hη hτ hτ1 hτZ ha hx
    obtain ⟨h5, -, -⟩ := hX₁.isPlaneTest_of_isStripTest hη hτ hτ1 hτZ₁ ha hx
  · have h6 := (i2 ρ _ _ r0 h5 h5).1
    rw [(hn.apply_eq hι hD hα hβ ha hx h3 (j1 ρ _ r1 h2).1).1,
      (hk.apply_eq hι₁ hD₁ hα hβ ha hx h3 (j2 ρ _ r2 h5).1).1]
    obtain ⟨m1, -, m2, -⟩ := hm ρ _ h2
    rw [m1] at h6 m2 ⊢
    exact key (i1 ρ _ _ r0 h2 h2).1 h6 ⟨h6.1, h6.2.1, m2⟩ (h1 ρ _ r0 h2).1 h4
  · have h6 := (j2 ρ _ r2 h5).1
    rw [(hn.apply_eq hι hD hα hβ ha hx h3 (j1 ρ _ r1 h2).1).2,
      (hk.apply_eq hι₁ hD₁ hα hβ ha hx h3 (j2 ρ _ r2 h5).1).2]
    obtain ⟨-, m1, -, m2⟩ := hm ρ _ h2
    rw [m1] at h6 m2 ⊢
    exact key (j1 ρ _ r1 h2).1 h6 ⟨h6.1, h6.2.1, m2⟩ (h1 ρ _ r0 h2).2 h4

end WideCurve

end SeibergWitten.VortexSurface
