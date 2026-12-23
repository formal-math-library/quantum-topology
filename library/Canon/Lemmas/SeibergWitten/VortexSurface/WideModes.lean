/-
Modes of functions on a wide strip.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SolutionMean
import Canon.Lemmas.SeibergWitten.VortexSurface.StripModes
import Canon.Lemmas.SeibergWitten.VortexSurface.StripOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# Modes of functions on a wide strip

Functions on a wide strip are normal fields along a holomorphic curve, and have modes of both types.
We bound their products, and those with the linearised Seiberg-Witten equations.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_abs_integral_mode_sub_le`: the products of
  modes of the first type.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_comode_le`: the modes of the second
  type.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.continuous_operator`: the linearised equation of the
  curve maps smooth functions to continuous ones.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_abs_integral_hessian_sub_le`: the linearised
  Seiberg-Witten equations.
-/

open Complex FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

/-- **The linearised equations** of the vortices and of the curve: the product of the formal adjoint
of the first ones with the variation for a function `a` on the strip is the product with the one of
the second type for the value of the linearised equation of the curve. -/
private theorem exists_abs_integral_strip_sub_le {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
    {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ K : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    {f : ℂ → ℝ} {μ w : ℝ → Y → ℝ} {g : ℕ} {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ}
    {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C) (hf : IsProfile κ f) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω)
    (hW : ∀ j t y, σ t y = 0 → π (t, y) ∈ W j → 5 ≤ w t y) :
    ∃ M : ℝ, 0 < M ∧ ∀ α > 0, M * α ≤ 1 → ∃ C₁ ρ₀ : ℝ, ∀ (ρ : ℝ) (A₀ φ : ℝ → Y → ℍ[ℝ])
      (V : ℝ → Y → SpinorPair) (a : ℂ → EuclideanSpace ℂ (Fin g)), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A₀ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω,
        ‖A₀ p.1 p.2 - (vortexForm he u v f ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ α ∧
          ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ α) → IsTestField univ V →
      (∀ j, IsPlaneTest (W j) fun z => a z j) →
        |(∫ p : ℝ × Y, ⟪pathHessian he u (-1) A₀ φ V p.1 p.2, unitMode he u v κ f σ d foot
              (fun t y => L (t, y) (a (π (t, y)))) ρ p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
            ∫ p : ℝ × Y, ⟪V p.1 p.2, unitComode he u κ f σ d foot
              (fun t y => L' (t, y) (planeOperator A A' C a (π (t, y)))) ρ p.1 p.2⟫
                ∂(volume.prod (frameVolume e))| ≤
          (M * α + C₁ / ρ) * (pathMean e V + pathMean e (pathHessian he u (-1) A₀ φ V)) *
            √(curveIntegral e σ foot fun t y => ‖L (t, y) (a (π (t, y)))‖ ^ 2 +
              ‖L' (t, y) (planeOperator A A' C a (π (t, y)))‖ ^ 2) := by
  obtain ⟨M, hM, h1⟩ := hS.exists_abs_integral_unitMode_sub_le hσ hf hκ hμ hm hμm hμσ hw hwΩ
  refine ⟨M, hM, fun α hα hMα => ?_⟩
  obtain ⟨C₁, ρ₀, h2⟩ := h1 α hα hMα
  refine ⟨C₁, ρ₀, fun ρ A₀ φ V a hρ hA hφ hAφ hV ha => ?_⟩
  obtain ⟨η, x, hη, hx, hηv, h3, -⟩ := h.exists_field a ha
  have h4 := h2 ρ A₀ φ η x V hρ hA hφ hAφ hV hη hηv (fun t y h0 hη0 => ?_) hx
    fun t y h0 => (h3 t y h0).2.2
  · have e1 : normalField he u v σ d foot (fun t y => L (t, y) (a (π (t, y)))) =
        normalField he u v σ d foot η := funext₂ fun t y => by
      rw [normalField, normalField, hS.isRetraction.spread_congr fun t y h0 => (h3 t y h0).1.symm]
    have e2 : unitMode he u v κ f σ d foot (fun t y => L (t, y) (a (π (t, y)))) ρ =
        unitMode he u v κ f σ d foot η ρ := funext₂ fun t y => by rw [unitMode, unitMode, e1]
    have e3 : unitComode he u κ f σ d foot
        (fun t y => L' (t, y) (planeOperator A A' C a (π (t, y)))) ρ =
          unitComode he u κ f σ d foot x ρ := funext₂ fun t y => by
      rw [unitComode, unitComode, hS.isRetraction.spread_congr fun t y h0 => (h3 t y h0).2.1.symm]
    rw [e2, e3, hS.curveIntegral_congr (g := fun t y => ‖η t y‖ ^ 2 + ‖x t y‖ ^ 2)
      fun t y h0 => by rw [(h3 t y h0).1, (h3 t y h0).2.1]]
    exact h4
  · obtain ⟨j, hj⟩ : ∃ j, a (π (t, y)) j ≠ 0 := by
      by_contra! h4
      have h5 : a (π (t, y)) = 0 := PiLp.ext h4
      exact hη0 (by rw [(h3 t y h0).1, h5, map_zero])
    exact hW j t y h0 ((ha j).tsupport_subset (subset_tsupport _ hj))

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {K κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g}

/-- The part of the tube over the places of positive weight. -/
abbrev region (X : WideCurve Y g) : Set (ℝ × Y) :=
  curveRegion X.σ X.d X.foot {p | 1 ≤ X.w p.1 p.2}

/-- The curve over the places of positive weight. -/
theorem IsWide.isCurveSetting_region (hX : X.IsWide he u K κ A r ℓ α β h p q q') :
    IsCurveSetting he u X.v X.region X.σ X.P X.B X.d X.foot X.R :=
  { hX.isCurveSetting with
    isNormalSection := hX.isCurveSetting.isNormalSection_curveRegion hX.isTransverseSection
      hX.weight hX.mem_of_weight_pos }

omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The support of a function is the union of those of its components. -/
private theorem exists_mem_tsupport {a : ℂ → EuclideanSpace ℂ (Fin g)} {z : ℂ}
    (hz : z ∈ tsupport a) : ∃ j, z ∈ tsupport fun z => a z j := by
  have h1 : tsupport a ⊆ ⋃ j, tsupport fun z => a z j := by
    refine closure_minimal (fun z hz => ?_) (isClosed_iUnion_of_finite fun j => isClosed_tsupport _)
    by_contra h2
    simp only [mem_iUnion, not_exists] at h2
    exact hz (PiLp.ext fun j => Function.notMem_support.1 fun h3 => h2 j (subset_tsupport _ h3))
  exact mem_iUnion.1 (h1 hz)

omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Functions with smooth components are smooth. -/
theorem contDiff_of_isPlaneTest {W : Fin g → Set ℂ} {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ j, IsPlaneTest (W j) fun z => a z j) : ContDiff ℝ ∞ a :=
  contDiff_piLp' 2 fun j => (ha j).contDiff

/-- Functions whose components have compact supports have compact support. -/
theorem hasCompactSupport_of_isPlaneTest {W : Fin g → Set ℂ}
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ j, IsPlaneTest (W j) fun z => a z j) :
    HasCompactSupport a :=
  (isCompact_iUnion fun j => (ha j).hasCompactSupport.isCompact).of_isClosed_subset
    (isClosed_tsupport _) fun _ hz => mem_iUnion.2 (exists_mem_tsupport hz)

/-- Fields given by functions on the strip extend to the tube. -/
theorem IsWide.isTestField_spread (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    {η : ℝ → Y → ℍ[ℝ]} (hη : IsTestField univ η) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j)
    (h : ∀ t y, X.σ t y = 0 → η t y ≠ 0 → X.π (t, y) ∈ tsupport a) :
    IsTestField X.region (spread X.σ X.d X.foot η) := by
  have hS := hX.isCurveSetting
  refine isTestField_spread_of_mem (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff hS.dotProduct_self
    hS.isNormalSection hS.isRetraction hS.exists_norm_le
    (isClosed_le continuous_const hX.weight.contMDiff.continuous)
    (fun p hp => hX.mem_of_weight_pos _ _ (zero_lt_one.trans_le hp)) hη fun t y h0 h1 => ?_
  obtain ⟨j, hj⟩ := exists_mem_tsupport (h t y h0 h1)
  exact (by norm_num : (1 : ℝ) ≤ 5).trans (hX.le_weight t y h0 j ((ha j).tsupport_subset hj))

/-- The mode of a function on the strip as the mode of a smooth field. -/
theorem IsWide.exists_mode_eq (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) :
    ∃ η : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧ IsTestField X.region (spread X.σ X.d X.foot η) ∧
      (∀ t y, imQ (X.v t y) * η t y = η t y * imQ (direction he u y)) ∧
      (∀ t y, X.σ t y = 0 → η t y = X.L (t, y) (a (X.π (t, y)))) ∧
      ∀ κ₀ f ρ, X.mode he u κ₀ f ρ a = unitMode he u X.v κ₀ f X.σ X.d X.foot η ρ := by
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨η, w, hη, -, hηv, h1, -⟩ := hL.exists_field a ha
  have h2 (t y) (h0 : X.σ t y = 0) := (h1 t y h0).1
  refine ⟨η, hη, hX.isTestField_spread hη ha fun t y h0 h3 => subset_tsupport _ fun h4 => h3 (by
    rw [h2 t y h0, h4, map_zero]), hηv, h2, fun κ₀ f ρ => ?_⟩
  have h3 : normalField he u X.v X.σ X.d X.foot η =
      normalField he u X.v X.σ X.d X.foot fun t y => X.L (t, y) (a (X.π (t, y))) := by
    ext1 t
    ext1 y
    rw [normalField, normalField, hX.isCurveSetting.isRetraction.spread_congr h2]
  ext1 t
  ext1 y
  rw [mode, unitMode, unitMode, h3]

/-- The mode of the second type of a function on the strip as the mode of a smooth field. -/
theorem IsWide.exists_comode_eq (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) :
    ∃ w : ℝ → Y → ℍ[ℝ], IsTestField univ w ∧ IsTestField X.region (spread X.σ X.d X.foot w) ∧
      IsConormal he u X.v X.σ w ∧
      (∀ t y, X.σ t y = 0 → w t y = X.L' (t, y) (a (X.π (t, y)))) ∧
      ∀ κ₀ f ρ, X.comode he u κ₀ f ρ a = unitComode he u κ₀ f X.σ X.d X.foot w ρ := by
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨w, hw, hwc, h1, -⟩ := hL.exists_conormal a ha
  refine ⟨w, hw, hX.isTestField_spread hw ha fun t y h0 h3 => subset_tsupport _ fun h4 => h3 (by
    rw [h1 t y h0, h4, map_zero]), hwc, h1, fun κ₀ f ρ => ?_⟩
  ext1 t
  ext1 y
  rw [comode, unitComode, unitComode, hX.isCurveSetting.isRetraction.spread_congr h1]

/-- **The products of the modes** of functions on the strip are nearly those of the normal
fields. -/
theorem IsWide.exists_abs_integral_mode_sub_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) : ∃ C, 0 ≤ C ∧
    ∀ (ρ : ℝ) (a b : ℂ → EuclideanSpace ℂ (Fin g)), 1 ≤ ρ →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => b z j) →
        IsTestField univ (X.mode he u κ₀ f ρ a) ∧
        |(∫ p : ℝ × Y, ⟪X.mode he u κ₀ f ρ a p.1 p.2, X.mode he u κ₀ f ρ b p.1 p.2⟫
            ∂(volume.prod (frameVolume e))) - curveIntegral e X.σ X.foot fun t y =>
              ⟪X.L (t, y) (a (X.π (t, y))), X.L (t, y) (b (X.π (t, y)))⟫| ≤
          C / ρ * (√(∫ z, ‖a z‖ ^ 2) * √(∫ z, ‖b z‖ ^ 2)) := by
  have hS := hX.isCurveSetting_region
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨C, hC, h1⟩ := hS.exists_abs_integral_unitMode_inner_sub_le hf hκ₀
  refine ⟨C * |K'|, by positivity, fun ρ a b hρ ha hb => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨η, hη, hηΩ, hηv, hηa, e1⟩ := hX.exists_mode_eq ha
  obtain ⟨ζ, hζ, hζΩ, hζv, hζb, e2⟩ := hX.exists_mode_eq hb
  rw [e1, e2]
  constructor
  · have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
    have h2 := isTestField_mode (κ := κ₀) hf hρ0 hn
      (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff hS.dotProduct_self
      hX.isTransverseSection.contMDiff hX.isTransverseSection.imQ_mul
      (isTestField_normalField (he := he) (u := u) hn hS.contMDiff hηΩ)
    exact IsTestField.smul ⟨h2.1, h2.2.1, subset_univ _⟩ _
  · have h2 := h1 ρ η ζ hρ hη hηΩ hηv hζ hζΩ hζv
    have h3 (η : ℝ → Y → ℍ[ℝ]) (hη : IsTestField univ η) (a : ℂ → EuclideanSpace ℂ (Fin g))
        (ha : ∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j)
        (hηa : ∀ t y, X.σ t y = 0 → η t y = X.L (t, y) (a (X.π (t, y)))) :
        √(curveIntegral e X.σ X.foot fun t y => ‖η t y‖ ^ 2) ≤ √|K'| * √(∫ z, ‖a z‖ ^ 2) := by
      rw [← Real.sqrt_mul (abs_nonneg _)]
      refine Real.sqrt_le_sqrt ((hL.curveIntegral_le η hη.1.continuous a ha (.inl hηa)).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun _ => sq_nonneg _)
    rw [hS.curveIntegral_congr fun t y h0 => by rw [hηa t y h0, hζb t y h0]] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul (h3 η hη a ha hηa) (h3 ζ hζ b hb hζb)
      (Real.sqrt_nonneg _) (by positivity)) (by positivity)).trans_eq ?_)
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (abs_nonneg _)]
    ring

/-- **The modes of the second type** are bounded, with a constant that does not depend on `X.Z`. -/
theorem IsWide.exists_pathMean_comode_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) : ∃ ρ₀ : ℝ,
    ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)), ρ₀ ≤ ρ →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
        IsTestField univ (X.comode he u κ₀ f ρ a) ∧
          pathMean e (X.comode he u κ₀ f ρ a) ^ 2 ≤ 2 * K * ∫ z, ‖a z‖ ^ 2 := by
  have hS := hX.isCurveSetting_region
  obtain ⟨C, hC, h1⟩ := hS.exists_abs_pathMean_unitMode_sub_le hf hκ₀
  refine ⟨max 1 C, fun ρ a hρ ha => ?_⟩
  obtain ⟨hρ1, hρC⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨w, hw, hwΩ, hwc, hwa, e1⟩ := hX.exists_comode_eq ha
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  rw [e1]
  constructor
  · have h2 := isTestField_comode (κ := κ₀) (ρ := ρ) (he := he) hf hρ0 hn hn1 hS.contMDiff
      hS.dotProduct_self hX.isTransverseSection.contMDiff hX.isTransverseSection.imQ_mul hwΩ
    exact IsTestField.smul ⟨h2.1, h2.2.1, subset_univ _⟩ _
  · have h2 := le_of_abs_le ((h1 ρ w hρ1 hw hwΩ).2 hwc)
    have h3 := curveIntegral_norm_sq_nonneg hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le
      hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hw hwΩ
    have h4 := mul_le_mul_of_nonneg_right ((div_le_one hρ0).2 hρC) h3
    have h5 := hX.isWideLift.curveIntegral_value_le (contDiff_of_isPlaneTest ha).continuous
      (hasCompactSupport_of_isPlaneTest ha) fun j => (ha j).tsupport_subset
    rw [hS.curveIntegral_congr (f := fun t y => ‖w t y‖ ^ 2) fun t y h0 => by rw [hwa t y h0]]
      at h2 h3 h4
    linarith

omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The linearised equation does not enlarge supports. -/
private theorem operator_eq_zero {a : ℂ → EuclideanSpace ℂ (Fin g)} {z : ℂ} (hz : z ∉ tsupport a) :
    X.operator a z = 0 := by
  have h1 : fderiv ℝ a z = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.1 hz).fderiv_eq]
    exact fderiv_const_apply _
  simp [operator, planeOperator, h1, image_eq_zero_of_notMem_tsupport hz]

omit [T2Space Y] [CompactSpace Y] in
/-- The linearised equation of the curve maps smooth functions on the strip to continuous functions,
whose components have supports in the same sets. -/
theorem IsWide.continuous_operator (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 ≤ r)
    {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) :
    Continuous (X.operator a) ∧ HasCompactSupport (X.operator a) ∧
      ∀ j, tsupport (fun z => X.operator a z j) ⊆ stripPart r X.Z q' j := by
  have hW := hX.isWideLift
  have h0 := contDiff_of_isPlaneTest ha
  have hd : Continuous (fderiv ℝ a) := h0.continuous_fderiv (by simp)
  have h1 (b : ℂ) : Continuous fun z => fderiv ℝ a z b := hd.clm_apply continuous_const
  have hop (z : ℂ) : X.operator a z =
      -(I • fderiv ℝ a z 1) + X.A z (fderiv ℝ a z I) + X.C z (a z) := rfl
  have h2 {z : ℂ} (hz : a z = 0) (hz' : fderiv ℝ a z = 0) : X.operator a z = 0 := by
    simp [hop, hz, hz']
  have h3 {z : ℂ} (hz : z ∉ tsupport a) : a z = 0 ∧ fderiv ℝ a z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hz, by
      rw [(notMem_tsupport_iff_eventuallyEq.1 hz).fderiv_eq]
      exact fderiv_const_apply _⟩
  have hZ {z : ℂ} (hz : z ∈ tsupport a) : z ∉ X.Z := by
    obtain ⟨j, hj⟩ := exists_mem_tsupport hz
    exact ((ha j).tsupport_subset hj).1
  have h4 : closure X.Z ⊆ {z | a z = 0} ∩ {z | fderiv ℝ a z = 0} :=
    closure_minimal (fun z hz => h3 fun h => hZ h hz)
      ((isClosed_eq h0.continuous continuous_const).inter (isClosed_eq hd continuous_const))
  -- behind the edges the components are not mixed
  have h5 {z : ℂ} {j : Fin g} (hz : z.re ∉ Icc 0 1) (hj : z ∉ tsupport fun z => a z j) :
      X.operator a z j = 0 := by
    have k1 : a z j = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => a z j) hj
    have k2 (b : ℂ) : fderiv ℝ a z b j = 0 := by
      let L : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ :=
        (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin g) →L[ℂ] ℂ).restrictScalars ℝ
      have k3 : HasFDerivAt (fun z => a z j) (L ∘L fderiv ℝ a z) z :=
        L.hasFDerivAt.comp z (h0.differentiable (by simp) z).hasFDerivAt
      have k4 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (F := ℂ)
        (notMem_tsupport_iff_eventuallyEq.1 hj)
      rw [k3.fderiv] at k4
      exact (DFunLike.congr_fun k4 b).trans (by simp)
    have k5 := (hW.norm_layer_le hz j (fderiv ℝ a z I)).1
    have k6 := (hW.norm_layer_le hz j (a z)).2.1
    rw [k2, norm_zero, zero_div, norm_le_zero_iff, PiLp.sub_apply, k2, sub_zero] at k5
    rw [k1, norm_zero, mul_zero, norm_le_zero_iff, PiLp.sub_apply, sub_eq_zero] at k6
    rw [hop, PiLp.add_apply, PiLp.add_apply, k5, k6, wallField_apply, wallMap_apply]
    simp [k1, k2]
  have h6 (j : Fin g) : tsupport (fun z => X.operator a z j) ⊆
      (tsupport fun z => a z j) ∪ (tsupport a ∩ {z | z.re ∈ Icc 0 1}) := by
    refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport _).union
      ((isClosed_tsupport _).inter (isClosed_Icc.preimage continuous_re)))
    by_contra h7
    simp only [mem_union, mem_inter_iff, not_or, not_and] at h7
    by_cases h8 : z ∈ tsupport a
    · exact hz (h5 (h7.2 h8) h7.1)
    · exact hz (by simp [h2 (h3 h8).1 (h3 h8).2])
  have h7 (j : Fin g) : tsupport (fun z => X.operator a z j) ⊆ stripPart r X.Z q' j := by
    intro z hz
    obtain h8 | ⟨h8, h9, h10⟩ := h6 j hz
    · exact (ha j).tsupport_subset h8
    · have k1 := hX.hasBarriers.left j
      have k2 := hX.hasBarriers.right j
      exact ⟨hZ h8, by linarith, by linarith⟩
  refine ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_of_tsupport
    fun z hz => ?_), (hasCompactSupport_of_isPlaneTest ha).mono' fun z hz => ?_, h7⟩
  · have h8 := h7 j hz
    have key {T : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
        (hT : ∀ b, ContinuousOn (fun z => T z b j) (stripPart r X.Z q' j))
        {c : ℂ → EuclideanSpace ℂ (Fin g)} (hc : Continuous c) :
        ContinuousOn (fun z => T z (c z) j) (stripPart r X.Z q' j) := by
      have k1 := (continuousOn_clm_apply (f := fun z =>
        (EuclideanSpace.proj j : _ →L[ℂ] ℂ).restrictScalars ℝ ∘L T z)).2 hT
      exact k1.clm_apply hc.continuousOn
    have h9 : ContinuousOn (fun z => X.operator a z j) (stripPart r X.Z q' j) := by
      simp only [hop, PiLp.add_apply]
      exact ((((EuclideanSpace.proj j : _ →L[ℂ] ℂ).continuous.comp
        ((h1 1).const_smul I).neg).continuousOn).add
          (key (fun b => (hW.continuousOn b j).1) (h1 I))).add
            (key (fun b => (hW.continuousOn b j).2) h0.continuous)
    have h10 : ContinuousWithinAt (fun z => X.operator a z j) X.Z z := by
      by_cases h11 : z ∈ closure X.Z
      · refine (continuousWithinAt_const (b := (0 : ℂ))).congr (fun x hx => ?_) ?_
        · simp [h2 (h4 (subset_closure hx)).1 (h4 (subset_closure hx)).2]
        · simp [h2 (h4 h11).1 (h4 h11).2]
      · exact continuousWithinAt_of_notMem_closure h11
    refine ((h9 z h8).union h10).continuousAt (Filter.mem_of_superset
      ((isOpen_Ioo.preimage continuous_re).mem_nhds h8.2) fun x hx => ?_)
    by_cases h11 : x ∈ X.Z
    · exact .inr h11
    · exact .inl ⟨h11, hx⟩
  · by_contra h8
    exact hz (h2 (h3 h8).1 (h3 h8).2)

/-- **The linearised equations and functions on the strip**: near the vortices along the curve, the
product of the formal adjoint of the linearised equations with the mode of a function is that of the
variation with the mode of the second type of the value of `X.operator`. -/
theorem IsWide.exists_abs_integral_hessian_sub_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hr : 0 ≤ r) (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) : ∀ ε > 0, ∃ δ ρ₀ : ℝ, 0 < δ ∧
    ∀ (ρ : ℝ) (B φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (a : ℂ → EuclideanSpace ℂ (Fin g)),
      ρ₀ ≤ ρ → X.IsNear he u κ₀ f δ ρ B φ → IsTestField univ V →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
        |(∫ p : ℝ × Y, ⟪pathHessian he u (-1) B φ V p.1 p.2, X.mode he u κ₀ f ρ a p.1 p.2⟫
              ∂(volume.prod (frameVolume e))) -
            ∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ₀ f ρ (X.operator a) p.1 p.2⟫
              ∂(volume.prod (frameVolume e))| ≤
          ε * (pathMean e V + pathMean e (pathHessian he u (-1) B φ V)) *
            (√(∫ z, ‖a z‖ ^ 2) + √(∫ z, ‖X.operator a z‖ ^ 2)) := by
  have hS := hX.isCurveSetting_region
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨m₀, hm, hμm⟩ := hX.exists_le_strength
  obtain ⟨M, hM, h1⟩ := exists_abs_integral_strip_sub_le hX.isCurveSetting hX.isTransverseSection
    hL hf hκ₀ hX.strength hm hμm hX.exists_strength_sub_le hX.weight hX.mem_of_weight_pos
      fun j t y h0 hj => hX.le_weight t y h0 j hj
  intro ε hε
  obtain ⟨N, hN, hN0⟩ : ∃ N : ℝ, |K'| + |K| ≤ N ^ 2 ∧ 0 < N :=
    ⟨√(|K'| + |K|) + 1, by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ |K'| + |K|), Real.sqrt_nonneg (|K'| + |K|)],
      by positivity⟩
  have hδ : 0 < min (1 / M) (ε / (2 * M * N)) := by positivity
  obtain ⟨C, ρ₀, h2⟩ := h1 _ hδ (by
    rw [mul_comm, ← le_div_iff₀ hM]
    exact min_le_left _ _)
  refine ⟨_, max (max 1 ρ₀) (2 * |C| * N / ε), hδ, fun ρ B φ V a hρ hB hV ha => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, r1⟩, r2⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  refine (h2 ρ B φ V a r1 hB.contMDiff_form hB.contMDiff_spinor hB.norm_sub_le hV ha).trans ?_
  have h3 : √(curveIntegral e X.σ X.foot fun t y => ‖X.L (t, y) (a (X.π (t, y)))‖ ^ 2 +
      ‖X.L' (t, y) (X.operator a (X.π (t, y)))‖ ^ 2) ≤
        N * (√(∫ z, ‖a z‖ ^ 2) + √(∫ z, ‖X.operator a z‖ ^ 2)) := by
    obtain ⟨k1, k2, k3⟩ := hX.continuous_operator hr ha
    obtain ⟨η, w, hη, hw, -, k4, -⟩ := hL.exists_field a ha
    have hηΩ := hX.isTestField_spread hη ha fun t y h0 h5 => subset_tsupport _ fun h6 => h5 (by
      rw [(k4 t y h0).1, h6, map_zero])
    have hwΩ := hX.isTestField_spread hw ha fun t y h0 h5 => by_contra fun h6 => h5 (by
      rw [(k4 t y h0).2.1]
      exact (congrArg _ (operator_eq_zero (X := X) h6)).trans (map_zero _))
    have k5 := hL.curveIntegral_le η hη.1.continuous a ha (.inl fun t y h0 => (k4 t y h0).1)
    have k6 := hX.isWideLift.curveIntegral_value_le k1 k2 k3
    rw [← hS.curveIntegral_congr (f := fun t y => ‖w t y‖ ^ 2) fun t y h0 => by
      rw [(k4 t y h0).2.1]; rfl] at k6
    rw [curveIntegral_add hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self
      hS.isNormalSection hS.isRetraction hS.exists_norm_le
      (isCurveFunction_norm_sq hS.isRetraction hη hηΩ)
      (isCurveFunction_norm_sq hS.isRetraction hw hwΩ) 1 1 fun t y h0 => by
        rw [one_mul, one_mul, (k4 t y h0).1, (k4 t y h0).2.1]; rfl, one_mul, one_mul]
    have k7 : 0 ≤ ∫ z, ‖a z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have k8 : 0 ≤ ∫ z, ‖X.operator a z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    refine Real.sqrt_le_iff.2 ⟨by positivity, (add_le_add k5 k6).trans ?_⟩
    calc K' * (∫ z, ‖a z‖ ^ 2) + K * ∫ z, ‖X.operator a z‖ ^ 2
        ≤ N ^ 2 * (∫ z, ‖a z‖ ^ 2) + N ^ 2 * ∫ z, ‖X.operator a z‖ ^ 2 := by
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ k7) (mul_le_mul_of_nonneg_right ?_ k8)
          · linarith [le_abs_self K', abs_nonneg K]
          · linarith [le_abs_self K, abs_nonneg K']
      _ = N ^ 2 * (√(∫ z, ‖a z‖ ^ 2) ^ 2 + √(∫ z, ‖X.operator a z‖ ^ 2) ^ 2) := by
          rw [Real.sq_sqrt k7, Real.sq_sqrt k8, mul_add]
      _ ≤ _ := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg N)
          linarith [add_sq (√(∫ z, ‖a z‖ ^ 2)) (√(∫ z, ‖X.operator a z‖ ^ 2)),
            mul_nonneg (Real.sqrt_nonneg (∫ z, ‖a z‖ ^ 2))
              (Real.sqrt_nonneg (∫ z, ‖X.operator a z‖ ^ 2))]
  have h4 : (M * min (1 / M) (ε / (2 * M * N)) + |C| / ρ) * N ≤ ε := by
    have k1 : M * min (1 / M) (ε / (2 * M * N)) * N ≤ ε / 2 := by
      calc M * min (1 / M) (ε / (2 * M * N)) * N ≤ M * (ε / (2 * M * N)) * N := by
            gcongr
            exact min_le_right _ _
        _ = ε / 2 := by field_simp
    have k2 : |C| / ρ * N ≤ ε / 2 := by
      rw [div_le_iff₀ hε] at r2
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hρ0 two_pos]
      linarith
    linarith [add_mul (M * min (1 / M) (ε / (2 * M * N))) (|C| / ρ) N]
  have hP : 0 ≤ pathMean e V + pathMean e (pathHessian he u (-1) B φ V) :=
    add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  have h5 : C / ρ ≤ |C| / ρ := by gcongr; exact le_abs_self C
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_right h5 _) hP) h3
    (Real.sqrt_nonneg _) (by positivity)).trans ?_
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hP)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  ring

end SeibergWitten.VortexSurface.WideCurve
