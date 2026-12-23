/-
Static holomorphic curves and their couplings in the frames to which an isometry carries them.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedComodes
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedCurveModes
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedStrips
import Canon.Lemmas.SeibergWitten.VortexSurface.CopyModes
import Canon.Lemmas.SeibergWitten.VortexSurface.CouplingDistance
import Canon.Lemmas.SeibergWitten.VortexSurface.NarrowModes

/-!
# Carried static curves and their couplings

An isometry carries a holomorphic curve from one frame of a three-manifold to another one, and with
it the functions on its wide strip. The modes of these functions are nearly the carried ones at
large scales. So the static couplings of both curves are nearly the same operators.

## Main results

* `SeibergWitten.VortexSurface.FrameTurn.Carries.isStatic`: a carried static curve is static.
* `SeibergWitten.VortexSurface.FrameTurn.Carries.exists_isWide`: **the carried curve is wide.**
* `SeibergWitten.VortexSurface.FrameTurn.Carries.exists_norm_coupling_sub_le`: **the couplings.**
-/

open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexLine Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.FrameTurn.Carries

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {T : FrameTurn Y} {g : ℕ} {X : WideCurve Y g}

/-- A carried static curve is static. -/
theorem isStatic {c : ℝ} (hT : T.Carries he u he' u') (h : X.IsStatic c) :
    (T.curve X).IsStatic c := by
  have h0 (y : Y) {L : EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} (hL : T.turn y ∘L L ≠ 0) : L ≠ 0 :=
    fun h0 => hL (by rw [h0, ContinuousLinearMap.comp_zero])
  refine ⟨fun t => funext fun y => ?_, fun t => funext fun y => ?_, fun t y hy => ?_,
    fun t y h1 hL => ?_, fun t y h1 => ?_⟩
  · exact congrArg (fun v => T.matrix y *ᵥ v (T.map y)) (h.field_eq t)
  · exact congrArg (fun σ => T.turn y (σ (T.map y))) (h.section_eq t)
  · have h1 := h.foot_eq t (T.map y) ((hT.norm_turn y _).symm.trans_lt hy)
    exact congrArg (fun p : ℝ × Y => (p.1, T.map.symm p.2)) h1
  · exact h.proj_eq t _ (hT.spinor_eq_zero_iff.1 h1) (hL.imp (h0 y) (h0 y))
  · have h2 := h.lift_eq t _ (hT.spinor_eq_zero_iff.1 h1)
    exact ⟨congrArg (T.turn y ∘L ·) h2.1, congrArg (T.turn y ∘L ·) h2.2⟩

/-- The norm of a carried variation. -/
private theorem norm_pair (hT : T.Carries he u he' u') (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
    ‖T.pair V t y‖ = ‖V t (T.map y)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖rotQ _ _‖ ^ 2 + ‖T.turn y _‖ ^ 2 = _
  rw [norm_rotQ (hT.mul_transpose y), hT.norm_turn]

/-- Carried test fields. -/
private theorem isTestField_pair (hT : T.Carries he u he' u') {V : ℝ → Y → SpinorPair}
    (hV : IsTestField univ V) : IsTestField univ (T.pair V) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 (T.map p.2) :=
    hV.1.comp (contMDiff_fst.prodMk (T.map.contMDiff.comp contMDiff_snd))
  have h2 : IsTestField univ fun t y => V t (T.map y) :=
    ⟨h1, hV.2.1.comp_homeomorph ((Homeomorph.refl ℝ).prodCongr T.map.toHomeomorph), subset_univ _⟩
  have h3 := ((contMDiff_turnSpinor hT.contMDiff_matrix (contMDiff_const (c := 1))).comp
    contMDiff_snd).clm_apply ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h1)
  have h4 := (hT.contMDiff_turn.comp contMDiff_snd).clm_apply
    ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h1)
  refine h2.of_eq_zero (((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ]
    ℍ[ℝ]).symm.toContinuousLinearMap.contMDiff.comp (h3.prodMk_space h4)).congr fun p => ?_)
    fun t y h => by rw [← norm_eq_zero, hT.norm_pair, h, norm_zero]
  exact congrArg (fun x => WithLp.toLp 2 (x, _)) (mul_one _).symm

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The norm in mean square of a carried variation. -/
private theorem pathMean_pair (hT : T.Carries he u he' u') (V : ℝ → Y → SpinorPair) :
    pathMean e' (T.pair V) = pathMean e V := by
  have := isFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he'
  have h1 := (MeasurePreserving.id (volume : Measure ℝ)).prod hT.measurePreserving_map
  have h2 := h1.integral_comp ((Homeomorph.refl ℝ).prodCongr
    T.map.toHomeomorph).measurableEmbedding fun p : ℝ × Y => ‖V p.1 p.2‖ ^ 2
  rw [pathMean, pathMean, ← h2]
  simp only [hT.norm_pair]
  rfl

/-- **The carried curve is wide**, in narrow tubes. -/
theorem exists_isWide {K κ A r ℓ α β k : ℝ} {p q q' : Fin g → Bool → ℝ}
    (hT : T.Carries he u he' u')
    (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y))) (hu0' : ∀ x, u' x ≠ 0)
    (hX : X.IsWide he u K κ A r ℓ α β k p q q')
    (hp : T.IsParallel he u e' X.v X.Ω X.σ) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, 2 * d ≤ X.d ∧
      (T.curve { X with d := d }).IsWide he' u' K κ A r ℓ α β k p q q' := by
  obtain ⟨d₀, hd₀, h1⟩ := hT.exists_isCurveSetting hu' hu0' hX.isCurveSetting hp
  have h2 := hX.isCurveSetting.isRetraction.pos
  refine ⟨min d₀ (X.d / 2), by positivity, fun d hd => ?_⟩
  obtain ⟨hd1, hd2⟩ := le_min_iff.1 hd.2
  have h3 : 2 * d ≤ X.d := by linarith
  have h4 := h1 d ⟨hd.1, hd1⟩
  refine ⟨h3, h4, hT.isTransverseSection hX.isTransverseSection,
    hT.isWideLift (X := { X with d := d }) hp h4 (hX.narrow hd.1 h3), hX.exists_isSlowWall,
    hX.hasBarriers, hX.norm_le, hT.hasBoundedDerivs_comp hX.strength, ?_, ?_,
    hT.hasBoundedDerivs_comp hX.weight,
    fun t y h => hX.mem_of_weight_pos t (T.map y) h,
    fun t y h0 j h => hX.le_weight t _ (hT.spinor_eq_zero_iff.1 h0) j h⟩
  · exact hX.exists_le_strength.imp fun m h => ⟨h.1, fun t y => h.2 t _⟩
  · refine hX.exists_strength_sub_le.imp fun M h p hp => (h _ hp).trans_eq ?_
    exact congrArg (M * · ^ 2) (hT.norm_turn p.2 _).symm

variable [T2Space Y]

/-- **The coupling of the carried curve.** -/
theorem exists_norm_coupling_sub_le (hT : T.Carries he u he' u') {Z : StripSize g} (hα : Z.α ≤ 0)
    (hβ : 1 ≤ Z.β) (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') {d : ℝ}
    (hd : 0 < d) (hdX : 2 * d ≤ X.d)
    (hX' : (T.curve { X with d := d }).IsWide he' u' Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}
    (hη : IsEdgeCutoff Z.p₁ Z.q η) (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1)
    (hτZ : Disjoint (tsupport τ) X.Z) : ∃ C ρ₀ : ℝ,
    ∀ {ρ : ℝ} {A φ A' φ' : ℝ → Y → ℍ[ℝ]} {H H' : Type*} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'}
      {L : H →L[ℝ] H'} {n n' : IntervalFunctions g Z.α Z.β →L[ℝ] H}
      {k k' : IntervalFunctions g Z.α Z.β →L[ℝ] H'}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι' V, ι' W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e'))) →
      Dense {v | ∃ V, IsTestField univ V ∧ ι V = v} →
      Dense {v | ∃ V, IsTestField univ V ∧ ι' V = v} →
      (∀ V, IsTestField univ V → L.compLpL 2 volume (ι V) = ι' (T.pair V)) →
      X.IsNearCoupling he u Z f η τ 0 ρ A φ ι (n.compLpL 2 volume) (n'.compLpL 2 volume) →
      (T.curve { X with d := d }).IsNearCoupling he' u' Z f η τ 0 ρ A' φ' ι' (k.compLpL 2 volume)
        (k'.compLpL 2 volume) → ‖k - L ∘L n‖ ≤ C / ρ ∧ ‖k' - L ∘L n'‖ ≤ C / ρ := by
  have hX₁ := hX.narrow hd hdX
  obtain ⟨C₁, hC₁, h1⟩ := hX.exists_pathMean_narrow_sub_le hf one_half_pos hd hdX
  obtain ⟨C₂, hC₂, h2⟩ := hT.exists_pathMean_mode_sub_le hX₁ hX' hf one_half_pos
  obtain ⟨C₃, hC₃, h3⟩ := hT.exists_pathMean_comode_sub_le hX₁ hX' hf one_half_pos
  obtain ⟨_, -, i1⟩ := hX.exists_abs_integral_mode_sub_le hf one_half_pos
  obtain ⟨_, -, i2⟩ := hX₁.exists_abs_integral_mode_sub_le hf one_half_pos
  obtain ⟨_, -, i3⟩ := hX'.exists_abs_integral_mode_sub_le hf one_half_pos
  obtain ⟨ρ₁, j1⟩ := hX.exists_pathMean_comode_le hf one_half_pos
  obtain ⟨ρ₂, j2⟩ := hX₁.exists_pathMean_comode_le hf one_half_pos
  obtain ⟨ρ₃, j3⟩ := hX'.exists_pathMean_comode_le hf one_half_pos
  refine ⟨C₂ + C₃ + C₁, max (max 1 ρ₁) (max ρ₂ ρ₃),
    fun {ρ A φ A' φ' H H' _ _ _ _ ι ι' L n n' k k'} hρ hι hι' hD hD' hL hn hk => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨r0, r1⟩, r2, r3⟩ := hρ
  have hρ0 := one_pos.trans_le r0
  have key {V V₁ V' : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (hV₁ : IsTestField univ V₁)
      (hV' : IsTestField univ V') {c : ℝ} (h4 : pathMean e (fun t y => V t y - V₁ t y) ≤ C₁ / ρ * c)
      (h5 : pathMean e' (fun t y => V' t y - T.pair V₁ t y) ≤ (C₂ + C₃) / ρ * c) :
      ‖ι' V' - L.compLpL 2 volume (ι V)‖ ≤ (C₂ + C₃ + C₁) / ρ * c := by
    rw [hL V hV, ← sub_add_sub_cancel (ι' V') (ι' (T.pair V₁)), add_div _ C₁, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rwa [norm_sub_eq_pathMean he' hι' hV' (hT.isTestField_pair hV₁)]
    · rw [norm_sub_rev, norm_sub_eq_pathMean he' hι' (hT.isTestField_pair hV)
        (hT.isTestField_pair hV₁)]
      refine (congrArg (pathMean e') (funext₂ fun t y => ?_)).trans_le
        ((hT.pathMean_pair fun t y => V t y - V₁ t y).trans_le h4)
      exact congrArg (WithLp.toLp 2) (Prod.ext (rotQ_sub _ _ _).symm (map_sub (T.turn y) _ _).symm)
  constructor
  · refine norm_sub_comp_le_of_isPlanePath (by positivity) fun a x ha hx => ?_
    obtain ⟨h4, h5, h6⟩ := hX.isPlaneTest_of_isStripTest hη hτ hτ1 hτZ ha hx
    rw [(hn.apply_eq hι hD hα hβ ha hx h5 (j1 ρ _ r1 h4).1).1,
      (hk.apply_eq hι' hD' hα hβ ha hx h5 (j3 ρ _ r3 h4).1).1]
    refine key (i1 ρ _ _ r0 h4 h4).1 (i2 ρ _ _ r0 h4 h4).1 (i3 ρ _ _ r0 h4 h4).1
      ((h1 ρ _ r0 h4).1.trans ?_) ((h2 ρ _ r0 h4).trans ?_)
    · gcongr
    · gcongr
      linarith
  · refine norm_sub_comp_le_of_isPlanePath (by positivity) fun a x ha hx => ?_
    obtain ⟨h4, h5, h6⟩ := hX.isPlaneTest_of_isStripTest hη hτ hτ1 hτZ ha hx
    rw [(hn.apply_eq hι hD hα hβ ha hx h5 (j1 ρ _ r1 h4).1).2,
      (hk.apply_eq hι' hD' hα hβ ha hx h5 (j3 ρ _ r3 h4).1).2]
    refine key (j1 ρ _ r1 h4).1 (j2 ρ _ r2 h4).1 (j3 ρ _ r3 h4).1 ((h1 ρ _ r0 h4).2.trans ?_)
      ((h3 ρ _ r0 h4).trans ?_)
    · gcongr
    · gcongr
      linarith

end SeibergWitten.VortexSurface.FrameTurn.Carries
