/-
Clocks of holomorphic curves with wide strips.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.CutOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockRow
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCuts
import Canon.Lemmas.SeibergWitten.VortexSurface.WideStart

/-!
# Clocks of wide curves

A clock of a holomorphic curve is a product with a normal field along the curve. On the wide strip
of the curve this is a form on functions. It is the product of the modes of the function and of the
normal field, up to small errors.

## Main definition

* `SeibergWitten.VortexSurface.WideCurve.IsClock`: the form of a clock on functions on the strip.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsClock.exists_abs_sub_le`: the clock is a product of
  modes.
* `SeibergWitten.VortexSurface.WideCurve.IsClock.exists_pathMean_le_add`: variations beside the
  fields between the modes of a function and of a clock.
-/

open Complex FloerAnalysis Manifold MeasureTheory Metric FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Linear

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ q q' : ℝ → Y → ℍ[ℝ]}
  {d κ ρ : ℝ} {foot : ℝ × Y → ℝ × Y} {g : ℂ → ℝ}

/-- The modes depend linearly on the normal fields. -/
theorem unitMode_smul_add_smul (s s' t : ℝ) (y : Y) :
    unitMode he u v κ g σ d foot (fun t y => s • q t y + s' • q' t y) ρ t y =
      s • unitMode he u v κ g σ d foot q ρ t y + s' • unitMode he u v κ g σ d foot q' ρ t y := by
  have h1 : normalField he u v σ d foot (fun t y => s • q t y + s' • q' t y) t y =
      s • normalField he u v σ d foot q t y + s' • normalField he u v σ d foot q' t y := by
    simp only [normalField, spread, alphaPart, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      smul_add]
    module
  simp only [unitMode, mode, h1, normalVector_add, normalVector_smul, star_add,
    Quaternion.star_smul, add_mul, smul_mul_assoc, modeValue_add, modeValue_smul]
  rw [smul_add, smul_comm s, smul_comm s']

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Sums of smooth functions with compact supports. -/
theorem IsTestField.smul_add_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : Set (ℝ × Y)} {f f' : ℝ → Y → W} (hf : IsTestField Ω f) (hf' : IsTestField Ω f')
    (s s' : ℝ) : IsTestField Ω fun t y => s • f t y + s' • f' t y := by
  simpa using IsTestField.sum (V := ![fun t y => s • f t y, fun t y => s' • f' t y])
    (Fin.forall_fin_two.2 ⟨hf.smul s, hf'.smul s'⟩)

end Linear

namespace WideCurve

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The form `θ` on the functions on the strip `[0, 1] × ℝ` is the clock `b η` of the curve `X`,
that is the product with its normal field. This field lives over the places `T`. With this clock the
linearised equation on `[0, 1] × ℝ` is invertible. The number `D` bounds the clock and the
solutions. -/
structure IsClock {g : ℕ} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (D : ℝ) (b : ℝ → ℝ) (η : Y → Fin 3 → ℝ) (T : Set ℂ)
    (θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ) (X : WideCurve Y g) : Prop where
  contDiff : ContDiff ℝ ∞ b
  hasCompactSupport : HasCompactSupport b
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η
  tsupport_subset : tsupport (fun p : ℝ × Y => clockField he b η p.1 p.2) ⊆ interior X.Ω
  exists_apply_eq {t : ℝ} {y : Y} (h0 : X.σ t y = 0)
    (h : clockNormal he u X.v X.σ b η t y ≠ 0) : X.π (t, y) ∈ T ∧ (X.π (t, y)).re ∈ Icc 0 1 ∧
      ∃ w, X.L (t, y) w = clockNormal he u X.v X.σ b η t y
  curveIntegral_le :
    curveIntegral e X.σ X.foot (fun t y => ‖clockNormal he u X.v X.σ b η t y‖ ^ 2) ≤ D ^ 2
  apply_eq {α β : ℝ} {a : ℂ → EuclideanSpace ℂ (Fin g)}
    {x : SquarePaths (IntervalFunctions g α β)} (hα : α ≤ 0) (hβ : 1 ≤ β) (ha : IsStripTest α β a)
    (hx : IsPlanePath a x) : θ ((changeInterval α β 0 1).compLpL 2 volume x) 0 =
      curveIntegral e X.σ X.foot fun t y =>
        ⟪clockNormal he u X.v X.σ b η t y, X.L (t, y) (a (X.π (t, y)))⟫
  norm_le : ‖θ‖ ≤ D
  isInvertible :
    (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 X.S) θ).IsInvertible
  norm_le_mul (x : SquarePaths (IntervalFunctions g 0 1)) :
    ‖x‖ ≤ D * ‖clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 X.S) θ x‖

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g n : ℕ} {K K₁ κ A r ℓ α β h κ₀ D : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {Z₀ : Set (ℝ × Y)}
  {G : Fin n → ℝ → ℝ → Y → SpinorPair}
  {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}
  {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ} {T : Set ℂ}
  {θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ}

omit [T2Space Y] [CompactSpace Y] in
/-- A clock has all larger bounds. -/
theorem IsClock.mono (hc : X.IsClock he u D b η T θ) {D' : ℝ} (h : D ≤ D') :
    X.IsClock he u D' b η T θ :=
  { hc with
    curveIntegral_le := hc.curveIntegral_le.trans
      (pow_le_pow_left₀ ((norm_nonneg _).trans hc.norm_le) h 2)
    norm_le := hc.norm_le.trans h
    norm_le_mul := fun x => (hc.norm_le_mul x).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)) }

/-- The normal field of a clock is smooth, and it lives where the weight is positive. -/
theorem IsClock.isTestField (hc : X.IsClock he u D b η T θ)
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 ≤ r) (hT : Disjoint T X.Z) :
    IsTestField univ (clockNormal he u X.v X.σ b η) ∧
      IsTestField X.region (spread X.σ X.d X.foot (clockNormal he u X.v X.σ b η)) ∧
      ∀ t y, imQ (X.v t y) * clockNormal he u X.v X.σ b η t y =
        clockNormal he u X.v X.σ b η t y * imQ (direction he u y) := by
  have hS := hX.isCurveSetting
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have h1 : IsTestField univ (clockNormal he u X.v X.σ b η) :=
    isTestField_clockNormal hX.isTransverseSection.contMDiff hn hS.contMDiff hc.contDiff
      hc.hasCompactSupport hc.contMDiff
  refine ⟨h1, isTestField_spread_of_mem hn hn1 hS.contMDiff hS.dotProduct_self hS.isNormalSection
    hS.isRetraction hS.exists_norm_le (isClosed_le continuous_const hX.weight.contMDiff.continuous)
    (fun p hp => hX.mem_of_weight_pos _ _ (zero_lt_one.trans_le hp)) h1 fun t y h0 h2 => ?_,
    imQ_mul_clockNormal hn1 hS.dotProduct_self⟩
  obtain ⟨h3, h4, w, hw⟩ := hc.exists_apply_eq h0 h2
  obtain ⟨j, -⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h6
    exact h2 (hw.symm.trans ((congrArg _ (PiLp.ext h6)).trans (map_zero _)))
  obtain ⟨-, l1, l2, l3⟩ := hX.hasBarriers.left j
  obtain ⟨r1, r2, r3, -⟩ := hX.hasBarriers.right j
  exact (by norm_num : (1 : ℝ) ≤ 5).trans (hX.le_weight t y h0 j
    ⟨disjoint_left.1 hT h3, by linarith [h4.1], by linarith [h4.2]⟩)

/-- **The clock as a product with a mode**, for functions on the strip that are cut off where the
clock does not see them. -/
theorem IsClock.exists_abs_sub_le (hc : X.IsClock he u D b η T θ)
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 ≤ r) (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀)
    (hT : Disjoint T X.Z) (hα : α ≤ 0) (hβ : 1 ≤ β) : ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ)
      (a a' : ℂ → EuclideanSpace ℂ (Fin g)) (x : SquarePaths (IntervalFunctions g α β)), 1 ≤ ρ →
      IsStripTest α β a → IsPlanePath a x →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a' z j) → (∀ z, ‖a' z‖ ≤ ‖a z‖) →
      (∀ z ∈ T, z.re ∈ Icc (0 : ℝ) 1 → a' z = a z) →
        |(∫ p : ℝ × Y, ⟪unitMode he u X.v κ₀ f X.σ X.d X.foot (clockNormal he u X.v X.σ b η) ρ
            p.1 p.2, X.mode he u κ₀ f ρ a' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
          θ ((changeInterval α β 0 1).compLpL 2 volume x) 0| ≤ C / ρ * ‖x‖ := by
  have hS := hX.isCurveSetting_region
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨C, hC, h1⟩ := hS.exists_abs_integral_unitMode_inner_sub_le hf hκ₀
  obtain ⟨hq, hqΩ, hqv⟩ := hc.isTestField hX hr hT
  refine ⟨C * (|D| * √|K'|), by positivity, fun ρ a a' x hρ ha hx ha' haa' hT' => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨ζ, hζ, hζΩ, hζv, hζa, e1⟩ := hX.exists_mode_eq ha'
  have h2 := h1 ρ (clockNormal he u X.v X.σ b η) ζ hρ hq hqΩ hqv hζ hζΩ hζv
  have h3 : curveIntegral e X.σ X.foot (fun t y => ⟪clockNormal he u X.v X.σ b η t y, ζ t y⟫) =
      θ ((changeInterval α β 0 1).compLpL 2 volume x) 0 := by
    rw [hc.apply_eq hα hβ ha hx]
    refine hS.curveIntegral_congr fun t y h0 => ?_
    rcases eq_or_ne (clockNormal he u X.v X.σ b η t y) 0 with h4 | h4
    · rw [h4, inner_zero_left, inner_zero_left]
    · obtain ⟨h5, h6, -⟩ := hc.exists_apply_eq h0 h4
      rw [hζa t y h0, hT' _ h5 h6]
  have h4 : ∫ z, ‖a' z‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hx.norm_sq_eq ha.contDiff.continuous.aestronglyMeasurable]
    have h5 : Integrable fun z => ‖a z‖ ^ 2 :=
      (ha.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (ha.hasCompactSupport.mono fun z hz h0 => hz (by simp [show a z = 0 from h0]))
    have h6 : Integrable fun z => ‖a' z‖ ^ 2 := by
      refine h5.mono ((contDiff_of_isPlaneTest ha').continuous.norm.pow 2).aestronglyMeasurable
        (.of_forall fun z => ?_)
      simpa using pow_le_pow_left₀ (norm_nonneg _) (haa' z) 2
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {z : ℂ | z.re ∈ Icc α β})
      fun z hz => ?_]
    · exact setIntegral_mono h6.integrableOn h5.integrableOn fun z =>
        pow_le_pow_left₀ (norm_nonneg _) (haa' z) 2
    · have h7 : a' z = 0 := by
        ext j
        by_contra h7
        have h8 := ((ha' j).tsupport_subset (subset_tsupport _ h7)).2
        exact hz ⟨by linarith [(hX.hasBarriers.left j).1, h8.1],
          by linarith [(hX.hasBarriers.right j).2.2.2, h8.2]⟩
      simp [h7]
  rw [e1, ← h3]
  refine h2.trans ?_
  have h5 := Real.sqrt_le_sqrt hc.curveIntegral_le
  rw [Real.sqrt_sq_eq_abs] at h5
  have h6 : √(curveIntegral e X.σ X.foot fun t y => ‖ζ t y‖ ^ 2) ≤ √|K'| * ‖x‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    refine (hL.curveIntegral_le ζ hζ.1.continuous _ ha' (.inl hζa)).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h5 h6 (Real.sqrt_nonneg _) (abs_nonneg _))
    (by positivity)).trans_eq (by ring)

/-- The mode of the normal field of a clock is bounded. -/
theorem IsClock.exists_pathMean_le (hc : X.IsClock he u D b η T θ)
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 ≤ r) (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀)
    (hT : Disjoint T X.Z) : ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
      let F := unitMode he u X.v κ₀ f X.σ X.d X.foot (clockNormal he u X.v X.σ b η) ρ
      IsTestField univ F ∧ pathMean e F ≤ 2 * D := by
  have hS := hX.isCurveSetting_region
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hD : 0 ≤ D := (norm_nonneg θ).trans hc.norm_le
  obtain ⟨C, hC, h1⟩ := hS.exists_abs_integral_unitMode_inner_sub_le hf hκ₀
  obtain ⟨hq, hqΩ, hqv⟩ := hc.isTestField hX hr hT
  refine ⟨max 1 C, fun ρ hρ => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have h2 := isTestField_mode (κ := κ₀) hf hρ0 hn
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff hS.dotProduct_self
    hX.isTransverseSection.contMDiff hX.isTransverseSection.imQ_mul
    (isTestField_normalField (he := he) (u := u) hn hS.contMDiff hqΩ)
  refine ⟨IsTestField.smul ⟨h2.1, h2.2.1, subset_univ _⟩ _, ?_⟩
  have h3 := le_of_abs_le (h1 ρ _ _ hρ1 hq hqΩ hqv hq hqΩ hqv)
  simp only [real_inner_self_eq_norm_sq] at h3
  rw [← pathMean_sq] at h3
  refine le_of_sq_le_sq ?_ (by positivity)
  have h4 := hc.curveIntegral_le
  have h5 := Real.sqrt_le_sqrt h4
  rw [Real.sqrt_sq hD] at h5
  have h6 : C / ρ ≤ 1 := (div_le_one hρ0).2 hρ2
  have h7 := mul_le_mul h6 (mul_le_mul h5 h5 (Real.sqrt_nonneg _) hD) (by positivity) zero_le_one
  linarith [sq_nonneg D]

/-- **Variations beside the fields between** the mode of a function on the strip and the one of the
clock are bounded by the linearised equations and by these fields. -/
theorem IsClock.exists_pathMean_le_add (hc : X.IsClock he u D b η T θ)
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 ≤ r) (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀)
    (hT : Disjoint T X.Z) (hS : X.IsStartClass he u κ₀ f K₁ r q q' Z₀ G Start) :
    ∃ K' δ ρ₀ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (B φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (c : Fin n → ℝ)
      (a : ℂ → EuclideanSpace ℂ (Fin g)) (s s' : ℝ), ρ₀ ≤ ρ → Start δ ρ B φ → IsTestField univ V →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      (∀ j z, z.re ∉ Ioo (q j false) (q j true) → a z j = 0) →
      let F (t : ℝ) (y : Y) := s • X.mode he u κ₀ f ρ a t y + s' •
        unitMode he u X.v κ₀ f X.σ X.d X.foot (clockNormal he u X.v X.σ b η) ρ t y
      pathMean e V + ‖c‖ ≤ K' * pathMean e (fun t y =>
        borderedHessian he u B φ (fun i => G i ρ) V c t y + F t y) + (K₁ + 1) * pathMean e F := by
  obtain ⟨hq, hqΩ, hqv⟩ := hc.isTestField hX hr hT
  obtain ⟨K', δ, ρ₀, hδ, h1⟩ := hX.exists_pathMean_le_unitMode hf hκ₀ hS
  refine ⟨K', δ, ρ₀, hδ, fun ρ B φ V c a s s' hρ hst hV ha ha0 => ?_⟩
  obtain ⟨ζ, hζ, hζΩ, hζv, hζa, e1⟩ := hX.exists_mode_eq ha
  have h2 (t : ℝ) (y : Y) : s • X.mode he u κ₀ f ρ a t y + s' •
      unitMode he u X.v κ₀ f X.σ X.d X.foot (clockNormal he u X.v X.σ b η) ρ t y =
      unitMode he u X.v κ₀ f X.σ X.d X.foot
        (fun t y => s • ζ t y + s' • clockNormal he u X.v X.σ b η t y) ρ t y := by
    rw [e1, unitMode_smul_add_smul]
  simp only [h2]
  refine h1 ρ B φ V c _ hρ hst hV (hζ.smul_add_smul hq s s') ?_ (fun t y => ?_)
    fun t y h0 h3 => ?_
  · convert hζΩ.smul_add_smul hqΩ s s' using 3 with t y
    simp only [spread]
    module
  · rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hζv, hqv]
  · have h4 : clockNormal he u X.v X.σ b η t y = 0 := by
      by_contra h4
      obtain ⟨h6, h5, w, hw⟩ := hc.exists_apply_eq h0 h4
      refine h4 (hw.symm.trans (hS.apply_eq_zero h0 h3 fun j hj => absurd ?_
        (hj.resolve_left (disjoint_left.1 hT h6))))
      obtain ⟨-, l1, l2, l3⟩ := hX.hasBarriers.left j
      obtain ⟨r1, r2, r3, -⟩ := hX.hasBarriers.right j
      exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
    rw [h4, hζa t y h0, hS.apply_eq_zero h0 h3 fun j h5 => h5.elim (fun h6 =>
      image_eq_zero_of_notMem_tsupport (f := fun z => a z j) fun h7 =>
        ((ha j).tsupport_subset h7).1 h6) (ha0 j _), smul_zero, smul_zero, add_zero]

end WideCurve

end SeibergWitten.VortexSurface
