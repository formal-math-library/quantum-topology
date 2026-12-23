/-
Modes along two holomorphic curves that are exchanged.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedModes
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedStripComodes
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedStripModes

/-!
# Modes along exchanged curves

Two copies of a three-manifold have holomorphic curves, and are exchanged in the cores, near the
ends of these curves. The complex structure on the fields over both copies maps the modes of two
functions on the wide strips to those of the exchanged functions, up to small terms: between the
edges of the strips the fields are turned, and behind them the modes of both copies are the same.

## Main results

* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.eventually_pathMean_mode_le`: both types of
  modes.
-/

open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten.DiscSurface SeibergWitten.VortexLine
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {g m m' : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {G : Fin m → ℝ → ℝ → Y → SpinorPair}
  {G' : Fin m' → ℝ → ℝ → Y → SpinorPair}

omit [T2Space Y] in
/-- The integrals of carried functions. -/
private theorem integral_indicator_comp_le {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {j : OpenPartialHomeomorph Y Y} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (hj : IsFrameIdentification e e' j) {f : ℝ × Y → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (h0 : ∀ p, 0 ≤ f p) :
    Integrable (fun p : ℝ × Y => j.source.indicator (fun y => f (p.1, j y)) p.2)
      (volume.prod (frameVolume e)) ∧
    ∫ p : ℝ × Y, j.source.indicator (fun y => f (p.1, j y)) p.2 ∂(volume.prod (frameVolume e)) ≤
      ∫ p, f p ∂(volume.prod (frameVolume e')) := by
  have := isFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he'
  have hm := hj.aemeasurable (frameVolume e)
  obtain ⟨k, hk, hjk⟩ := hm
  have h1 : ((volume : Measure ℝ).prod ((frameVolume e).restrict j.source)).map (Prod.map id k) =
      (volume.prod (frameVolume e')).restrict (univ ×ˢ j.target) := by
    rw [← Measure.map_prod_map _ _ measurable_id hk, Measure.map_id, ← Measure.map_congr hjk,
      hj.map_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
  have h2 : Integrable f (volume.prod (frameVolume e')) := hf.integrable_of_hasCompactSupport hfc
  have h3 : (fun p : ℝ × Y => f (p.1, j p.2)) =ᵐ[(volume.prod (frameVolume e)).restrict
      (univ ×ˢ j.source)] f ∘ Prod.map id k := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hjk] with p hp
    exact congrArg (fun y => f (p.1, y)) hp
  have h4 (p : ℝ × Y) : j.source.indicator (fun y => f (p.1, j y)) p.2 =
      (univ ×ˢ j.source).indicator (fun p : ℝ × Y => f (p.1, j p.2)) p := by
    by_cases h : p.2 ∈ j.source <;> simp [h]
  have h5 : MeasurableSet ((univ : Set ℝ) ×ˢ j.source) :=
    MeasurableSet.univ.prod j.open_source.measurableSet
  have h6 : Integrable (f ∘ Prod.map id k) ((volume.prod (frameVolume e)).restrict
      (univ ×ˢ j.source)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    refine Integrable.comp_aemeasurable ?_ (measurable_id.prodMap hk).aemeasurable
    rw [h1]
    exact h2.restrict
  simp only [h4]
  refine ⟨(integrable_indicator_iff h5).2 (h6.congr h3.symm), ?_⟩
  rw [integral_indicator h5, integral_congr_ae h3, ← Measure.prod_restrict, Measure.restrict_univ]
  have h7 := integral_map (μ := (volume : Measure ℝ).prod ((frameVolume e).restrict j.source))
    (measurable_id.prodMap hk).aemeasurable (f := f) hf.aestronglyMeasurable
  refine h7.symm.trans_le ?_
  rw [h1]
  exact setIntegral_le_integral h2 (.of_forall h0)

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
private theorem ExchangeSide.Mixes.exists_ne_zero
    {E : ExchangeSide Y g} {B : Bool → Matrix (Fin g) (Fin g) ℝ} (hB : E.Mixes B) (s : Bool)
    (i : Fin g) : ∃ j, B s i j ≠ 0 := by
  by_contra! h
  have h1 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin g) ℝ).1
    (hB.mem_orthogonalGroup s)) i) i
  simp [Matrix.mul_apply, h] at h1

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
private theorem ExchangeSide.Mixes.abs_le_one
    {E : ExchangeSide Y g} {B : Bool → Matrix (Fin g) (Fin g) ℝ} (hB : E.Mixes B) (s : Bool)
    (i j : Fin g) : |B s i j| ≤ 1 := by
  have h1 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin g) ℝ).1
    (hB.mem_orthogonalGroup s)) i) i
  have h2 : ∑ k, B s i k ^ 2 = 1 := by simpa [Matrix.mul_apply, sq] using h1
  exact (sq_le_one_iff_abs_le_one _).1 (h2 ▸ Finset.single_le_sum
    (f := fun k => B s i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j))

namespace CurveCopy

variable {P P' : CurveCopy Y g} {τ : Bool} {a a' b b' : ℂ → EuclideanSpace ℂ (Fin g)} {ρ t : ℝ}
  {y : Y}

/-- The modes of both types of a function on the strip. -/
private def typeMode (P : CurveCopy Y g) (f : ℂ → ℝ) (τ : Bool) (ρ : ℝ)
    (a : ℂ → EuclideanSpace ℂ (Fin g)) : ℝ → Y → SpinorPair :=
  bif τ then P.curve.mode P.isFrame P.field (1 / 2) f ρ a else
    P.curve.comode P.isFrame P.field (1 / 2) f ρ a

/-- The values of both types of functions on the strip. -/
private def typeLift (P : CurveCopy Y g) (τ : Bool) :
    ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ] :=
  bif τ then P.curve.L else P.curve.L'

/-- The numbers of the strip. -/
private def HasSize (P : CurveCopy Y g) (Z : StripSize g) : Prop :=
  P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q'

/-- Test functions on the strip. -/
private def IsTest (P : CurveCopy Y g) (Z : StripSize g) (a : ℂ → EuclideanSpace ℂ (Fin g)) :
    Prop :=
  ∀ j, IsPlaneTest (stripPart Z.r P.curve.Z Z.q' j) fun z => a z j

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem exists_typeMode_eq (P : CurveCopy Y g) (f : ℂ → ℝ) (τ : Bool) (ρ t : ℝ) (y : Y) :
    ∃ T : ℍ[ℝ] →ₗ[ℝ] SpinorPair, ∀ a, P.typeMode f τ ρ a t y =
      T (tubeCutoff P.curve.σ P.curve.d t y •
        P.typeLift τ (P.curve.foot (t, y)) (a (P.curve.π (P.curve.foot (t, y))))) := by
  obtain ⟨T, T', hT⟩ := exists_linearMap_modes P.isFrame P.field P.curve.v (1 / 2) f P.curve.σ
    P.curve.d P.curve.foot ρ t y
  cases τ
  · exact ⟨T', fun a => (hT _).2⟩
  · exact ⟨T, fun a => (hT _).1⟩

/-- The modes of both types are concentrated on the curve. -/
private theorem exists_typeMode_le (hX : P.HasSize Z) (hf : IsProfile (1 / 2) f) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 1 ≤ ρ₀ ∧ ∀ τ ρ a, ρ₀ ≤ ρ → P.IsTest Z a →
      IsTestField univ (P.typeMode f τ ρ a) ∧
        pathMean P.frame (fun t y => ‖P.curve.σ t y‖ • P.typeMode f τ ρ a t y) ≤
          C / ρ * √(∫ z, ‖a z‖ ^ 2) := by
  have hS := hX.isCurveSetting_region
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨C, hC, h1⟩ := hS.exists_pathMean_unitMode_le hf one_half_pos
  obtain ⟨_, -, h2⟩ := hX.exists_abs_integral_mode_sub_le hf one_half_pos
  obtain ⟨ρ₀, h3⟩ := hX.exists_pathMean_comode_le hf one_half_pos
  refine ⟨C * √(max |K'| |Z.K|), max 1 ρ₀, by positivity, le_max_left _ _, fun τ ρ a hρ ha => ?_⟩
  obtain ⟨hρ1, hρ2⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have key {w : ℝ → Y → ℍ[ℝ]} {m : ℝ → Y → SpinorPair} (hw : IsTestField univ w)
      (hwΩ : IsTestField P.curve.region (spread P.curve.σ P.curve.d P.curve.foot w))
      (hm : m ∈ ({unitMode P.isFrame P.field P.curve.v (1 / 2) f P.curve.σ P.curve.d P.curve.foot w
        ρ, unitComode P.isFrame P.field (1 / 2) f P.curve.σ P.curve.d P.curve.foot w ρ} :
          Set (ℝ → Y → SpinorPair)))
      {D : ℝ} (hD : D ≤ max |K'| |Z.K|)
      (h : curveIntegral P.frame P.curve.σ P.curve.foot (fun t y => ‖w t y‖ ^ 2) ≤
        D * ∫ z, ‖a z‖ ^ 2) :
      pathMean P.frame (fun t y => ‖P.curve.σ t y‖ • m t y) ≤
        C * √(max |K'| |Z.K|) / ρ * √(∫ z, ‖a z‖ ^ 2) := by
    have h4 := (h1 ρ 1 w (fun t y => ‖P.curve.σ t y‖) hρ1 zero_le_one hw hwΩ
      (fun t y _ => by rw [abs_norm, one_mul]) m hm).2
    rw [div_mul_eq_mul_div, le_div_iff₀' hρ0, mul_assoc, ← Real.sqrt_mul (by positivity)]
    refine h4.trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_right hD
      (integral_nonneg fun _ => sq_nonneg _)))) hC
  cases τ
  · obtain ⟨w, hw, hwΩ, -, hwa, e1⟩ := hX.exists_comode_eq ha
    refine ⟨(h3 ρ a hρ2 ha).1, ?_⟩
    have h4 := hX.isWideLift.curveIntegral_value_le
      (WideCurve.contDiff_of_isPlaneTest ha).continuous
      (WideCurve.hasCompactSupport_of_isPlaneTest ha) fun j => (ha j).tsupport_subset
    rw [← hS.curveIntegral_congr (f := fun t y => ‖w t y‖ ^ 2) fun t y h0 => by rw [hwa t y h0]]
      at h4
    exact key hw hwΩ (.inr (e1 _ f ρ)) ((le_abs_self Z.K).trans (le_max_right _ _)) h4
  · obtain ⟨w, hw, hwΩ, -, hwa, e1⟩ := hX.exists_mode_eq ha
    exact ⟨(h2 ρ a a hρ1 ha ha).1, key hw hwΩ (.inl (e1 _ f ρ))
      ((le_abs_self K').trans (le_max_left _ _))
      (hL.curveIntegral_le w hw.1.continuous a ha (.inl hwa))⟩

omit [T2Space Y] in
/-- Two fields, one of which is turned. -/
private theorem pathMean_turn_sub_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {c s : ℝ → Y → ℝ}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hc : HasBoundedDerivs e c) (hs : HasBoundedDerivs e s) {U U' V V' W : ℝ → Y → SpinorPair}
    (hU : IsTestField univ U) (hU' : IsTestField univ U') (hV : IsTestField univ V)
    (hV' : IsTestField univ V') (hW : ∀ t y, W t y = V t y - V' t y) {x x' : ℝ}
    (hx : pathMean e (fun t y => (0 : ℝ) • U t y +
      s t y • turnPair (v t y) (direction he u y) (U t y) - V t y) ≤ x)
    (hx' : pathMean e (fun t y => c t y • U' t y +
      (0 : ℝ) • turnPair (v t y) (direction he u y) (U' t y) - V' t y) ≤ x') :
    IsTestField univ (fun t y => s t y • turnPair (v t y) (direction he u y) (U t y) -
      c t y • U' t y - W t y) ∧
    pathMean e (fun t y => s t y • turnPair (v t y) (direction he u y) (U t y) -
      c t y • U' t y - W t y) ≤ x + x' := by
  simp only [zero_smul, zero_add, add_zero] at hx hx'
  have h0 {q : ℝ → Y → ℝ} {F : ℝ → Y → SpinorPair} (hq : HasBoundedDerivs e q)
      (hF : IsTestField univ F) : IsTestField univ fun t y => q t y • F t y :=
    hF.of_eq_zero (hq.contMDiff.smul hF.1) fun t y h => by rw [h, smul_zero]
  have h1 := (h0 hs (hU.turnPair (he := he) hu hu0 hv)).sub hV
  have h2 := (h0 hc hU').sub hV'
  have h3 (t : ℝ) (y : Y) : s t y • turnPair (v t y) (direction he u y) (U t y) -
      c t y • U' t y - W t y = s t y • turnPair (v t y) (direction he u y) (U t y) - V t y -
        (c t y • U' t y - V' t y) := by
    rw [hW]
    abel
  simp only [h3]
  refine ⟨h1.sub h2, ?_⟩
  have h4 := h1.pathMean_le_add he h2 zero_le_one zero_le_one
    (F := fun t y => s t y • turnPair (v t y) (direction he u y) (U t y) - V t y -
        (c t y • U' t y - V' t y))
    fun t y => by
      rw [one_mul, one_mul]
      exact norm_sub_le _ _
  linarith

/-- The modes of both types of functions on a wide strip, turned and multiplied by functions. -/
private theorem exists_pathMean_turn_sub_le (hX : P.HasSize Z) (hf : IsProfile (1 / 2) f)
    {c s : ℝ → Y → ℝ} (hc : HasBoundedDerivs P.frame c) (hs : HasBoundedDerivs P.frame s) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ τ ρ a a' b b', ρ₀ ≤ ρ → P.IsTest Z a → P.IsTest Z a' → P.IsTest Z b →
      P.IsTest Z b' → (∀ t y, P.curve.σ t y = 0 →
        P.typeLift τ (t, y) (b (P.curve.π (t, y))) = s t y •
          (P.typeLift τ (t, y) (a (P.curve.π (t, y))) * imQ (direction P.isFrame P.field y)) ∧
        P.typeLift τ (t, y) (b' (P.curve.π (t, y))) =
          c t y • P.typeLift τ (t, y) (a' (P.curve.π (t, y)))) →
      let F t y := s t y • turnPair (P.curve.v t y) (direction P.isFrame P.field y)
        (P.typeMode f τ ρ a t y) - c t y • P.typeMode f τ ρ a' t y - P.typeMode f τ ρ (b - b') t y
      IsTestField univ F ∧
        pathMean P.frame F ≤ C / ρ * (√(∫ z, ‖a z‖ ^ 2) + √(∫ z, ‖a' z‖ ^ 2)) := by
  have hS := hX.isCurveSetting
  have h0 : HasBoundedDerivs P.frame fun (_ : ℝ) (_ : Y) => (0 : ℝ) :=
    hasBoundedDerivs_const P.isFrame contMDiff_const
  obtain ⟨C₁, hC₁, h1⟩ := hX.exists_pathMean_turn_mode_le hf one_half_pos h0 hs
  obtain ⟨C₂, hC₂, h2⟩ := hX.exists_pathMean_turn_mode_le hf one_half_pos hc h0
  obtain ⟨C₃, hC₃, h3⟩ := hX.exists_pathMean_turn_comode_le hf one_half_pos h0 hs
  obtain ⟨C₄, hC₄, h4⟩ := hX.exists_pathMean_turn_comode_le hf one_half_pos hc h0
  obtain ⟨_, ρ₀, -, hρ₀, h5⟩ := exists_typeMode_le hX hf
  refine ⟨C₁ + C₂ + C₃ + C₄, ρ₀, by positivity, fun τ ρ a a' b b' hρ ha ha' hb hb' hab => ?_⟩
  have hρ1 := hρ₀.trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  -- modes are linear
  have h7 (t : ℝ) (y : Y) : P.typeMode f τ ρ (b - b') t y =
      P.typeMode f τ ρ b t y - P.typeMode f τ ρ b' t y := by
    obtain ⟨T, hT⟩ := exists_typeMode_eq P f τ ρ t y
    rw [hT, hT, hT, ← map_sub, ← smul_sub, ← map_sub]
    rfl
  have h8 {x x' : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') {D D' : ℝ} (hD : D ≤ C₁ + C₂ + C₃ + C₄)
      (hD' : D' ≤ C₁ + C₂ + C₃ + C₄) :
      D / ρ * x + D' / ρ * x' ≤ (C₁ + C₂ + C₃ + C₄) / ρ * (x + x') := by
    rw [mul_add]
    gcongr
  have h9 {x x' : ℝ} := pathMean_turn_sub_le (he := P.isFrame) (x := x) (x' := x')
    hS.contMDiff_field hS.field_ne_zero hS.contMDiff hc hs (h5 τ ρ a hρ ha).1 (h5 τ ρ a' hρ ha').1
    (h5 τ ρ b hρ hb).1 (h5 τ ρ b' hρ hb').1 h7
  cases τ
  · obtain ⟨h6, h6'⟩ := h9
      (h3 ρ a b hρ1 ha fun t y h0 => by rw [zero_smul, zero_add]; exact (hab t y h0).1)
      (h4 ρ a' b' hρ1 ha' fun t y h0 => by rw [zero_smul, add_zero]; exact (hab t y h0).2)
    exact ⟨h6, h6'.trans
      (h8 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by linarith) (by linarith))⟩
  · obtain ⟨h6, h6'⟩ := h9
      (h1 ρ a b hρ1 ha fun t y h0 => by rw [zero_smul, zero_add]; exact (hab t y h0).1)
      (h2 ρ a' b' hρ1 ha' fun t y h0 => by rw [zero_smul, add_zero]; exact (hab t y h0).2)
    exact ⟨h6, h6'.trans
      (h8 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by linarith) (by linarith))⟩

omit [T2Space Y] [CompactSpace Y] in
/-- Where a function on the strip has a value, the angle is that on the strip. -/
private theorem IsExchangeable.angle_eq_of_ne_zero (hP : P.IsExchangeable Z f G)
    (ha : P.IsTest Z a) (h0 : P.curve.σ t y = 0)
    (h : P.typeLift τ (t, y) (a (P.curve.π (t, y))) ≠ 0) :
    P.curve.IsOverStrip Z (t, y) ∧ P.cosine y = P.cosine₁ (P.curve.π (t, y)).re ∧
      P.sine y = P.sine₁ (P.curve.π (t, y)).re := by
  obtain ⟨j, hj⟩ : ∃ j, P.typeLift τ (t, y) (.single j (a (P.curve.π (t, y)) j)) ≠ 0 := by
    by_contra! h1
    refine h ?_
    have h2 : ∑ j, EuclideanSpace.single j (a (P.curve.π (t, y)) j) = a (P.curve.π (t, y)) := by
      ext i
      simp
    rw [← h2, map_sum]
    exact Finset.sum_eq_zero fun j _ => h1 j
  have h1 : P.curve.π (t, y) ∈ stripPart Z.r P.curve.Z Z.q' j := by
    refine (ha j).tsupport_subset (subset_tsupport _ fun h => hj ?_)
    have h2 : EuclideanSpace.single j (0 : ℂ) = 0 := by
      ext i
      simp
    rw [h, h2, map_zero]
  have h2 : P.curve.L (t, y) (.single j (a (P.curve.π (t, y)) j)) ≠ 0 ∨
      P.curve.L' (t, y) (.single j (a (P.curve.π (t, y)) j)) ≠ 0 := by
    cases τ
    exacts [.inr hj, .inl hj]
  exact ⟨⟨j, _, ⟨notMem_empty _, h1.2⟩, h2⟩, hP.angle_eq h0 h1 ⟨_, h2⟩⟩

omit [T2Space Y] [CompactSpace Y] in
/-- The values of functions on the strip are turned and multiplied as the functions. -/
private theorem IsExchangeable.typeLift_smul (hP : P.IsExchangeable Z f G) (ha : P.IsTest Z a)
    (h0 : P.curve.σ t y = 0) :
    P.typeLift τ (t, y) ((P.sine₁ (P.curve.π (t, y)).re * P.unit) • a (P.curve.π (t, y))) =
      P.sine y • (P.typeLift τ (t, y) (a (P.curve.π (t, y))) *
        imQ (direction P.isFrame P.field y)) ∧
    P.typeLift τ (t, y) (P.cosine₁ (P.curve.π (t, y)).re • a (P.curve.π (t, y))) =
      P.cosine y • P.typeLift τ (t, y) (a (P.curve.π (t, y))) := by
  have h1 : P.typeLift τ (t, y) (P.unit • a (P.curve.π (t, y))) =
      P.typeLift τ (t, y) (a (P.curve.π (t, y))) * imQ (direction P.isFrame P.field y) := by
    by_cases h : ∃ j, P.curve.π (t, y) ∈ stripPart Z.r P.curve.Z Z.q' j
    · obtain ⟨j, hj⟩ := h
      cases τ
      exacts [(hP.lift_smul h0 hj _).2, (hP.lift_smul h0 hj _).1]
    · have h2 : a (P.curve.π (t, y)) = 0 := by
        ext j
        by_contra hj
        exact h ⟨j, (ha j).tsupport_subset (subset_tsupport _ hj)⟩
      simp [h2]
  rw [mul_smul, Complex.coe_smul, map_smul, h1, map_smul]
  by_cases h : P.typeLift τ (t, y) (a (P.curve.π (t, y))) = 0
  · simp [h]
  · obtain ⟨-, h2, h3⟩ := hP.angle_eq_of_ne_zero ha h0 h
    rw [h2, h3]
    exact ⟨rfl, rfl⟩

omit [T2Space Y] [CompactSpace Y] in
/-- Mixed functions on the strip of the second copy are functions on the strip of the first one. -/
private theorem AreExchanged.exists_mixed_eq (h : P.AreExchanged Z P') (hX : P.HasSize Z)
    (hZ : ∃ δ > 0, ∀ z ∈ P.curve.Z, z.re ∈ Icc δ (1 - δ)) {B : Bool → Matrix (Fin g) (Fin g) ℝ}
    (hB : P.Mixes B) (ha' : P'.IsTest Z a') : ∃ a, P.IsTest Z a ∧ (∀ z, ‖a z‖ ≤ 2 * ‖a' z‖) ∧
      ∀ z : ℂ, z.re ∉ Icc (0 : ℝ) 1 → a z = realMatrix (B (decide (1 / 2 < z.re))) (a' z) := by
  obtain ⟨δ', hδ', hZ⟩ := hZ
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, δ < δ' ∧ δ < 1 / 2 :=
    ⟨min (δ' / 2) (1 / 4), by positivity, (min_le_left _ _).trans_lt (half_lt_self hδ'),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  let χ (s : Bool) (z : ℂ) : ℝ :=
    Real.smoothTransition (bif s then (z.re - (1 - δ)) / δ else (δ - z.re) / δ)
  have hχ (s : Bool) : ContDiff ℝ ∞ (χ s) := by
    have h1 : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    cases s
    exacts [Real.smoothTransition.contDiff.comp ((contDiff_const.sub h1).div_const _),
      Real.smoothTransition.contDiff.comp ((h1.sub contDiff_const).div_const _)]
  -- where the first cut-off function is not zero
  let E (s : Bool) : Set ℂ := bif s then {z | 1 - δ ≤ z.re} else {z | z.re ≤ δ}
  have hE (s : Bool) : IsClosed (E s) := by
    cases s
    exacts [isClosed_le Complex.continuous_re continuous_const,
      isClosed_le continuous_const Complex.continuous_re]
  have hχE (s : Bool) (z : ℂ) (hz : χ s z ≠ 0) : z ∈ E s := by
    by_contra h1
    refine hz (Real.smoothTransition.zero_of_nonpos ?_)
    cases s
    · have h2 : ¬z.re ≤ δ := h1
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    · have h2 : ¬1 - δ ≤ z.re := h1
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h0 : ContDiff ℝ ∞ a' := WideCurve.contDiff_of_isPlaneTest ha'
  refine ⟨fun z => ∑ s, χ s z • realMatrix (B s) (a' z), fun i => ⟨?_, ?_, ?_⟩, fun z => ?_,
    fun z hz => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun z => ∑ s, χ s z • realMatrix (B s) (a' z) :=
      ContDiff.sum fun s _ => (hχ s).smul ((realMatrix (B s)).contDiff.comp h0)
    exact ContDiff.comp (g := fun v : EuclideanSpace ℂ (Fin g) => v i)
      ((EuclideanSpace.proj i : _ →L[ℂ] ℂ).restrictScalars ℝ).contDiff h1
  · refine (WideCurve.hasCompactSupport_of_isPlaneTest ha').mono fun z hz h => hz ?_
    simp [h]
  · have h1 : IsClosed (⋃ s, ⋃ j ∈ {j | B s i j ≠ 0}, E s ∩ tsupport fun z => a' z j) :=
      isClosed_iUnion_of_finite fun s => (toFinite _).isClosed_biUnion fun j _ =>
        (hE s).inter (isClosed_tsupport _)
    refine (closure_minimal (fun z hz => ?_) h1).trans fun z hz => ?_
    · have h2 : ∑ s, χ s z * ∑ j, B s i j * a' z j ≠ 0 := by
        intro h2
        refine hz ?_
        simpa [realMatrix_apply] using h2
      obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hs)
      simp only [mem_iUnion]
      exact ⟨s, j, fun h => hj (by simp [h]), hχE s z fun h => hs (by simp [h]),
        subset_tsupport _ (right_ne_zero_of_mul hj)⟩
    · simp only [mem_iUnion] at hz
      obtain ⟨s, j, hj, hzE, hz⟩ := hz
      have h2 := (ha' j).tsupport_subset hz
      have h3 := h.q'_eq (hB.mixed hj)
      have h4 := hX.hasBarriers.left i
      have h5 := hX.hasBarriers.right i
      have h6 := Z.r_pos
      have h7 := h2.2.1
      have h8 := h2.2.2
      cases s
      · have h9 : z.re ≤ δ := hzE
        exact ⟨fun h => by linarith [(hZ z h).1], by linarith, by linarith⟩
      · have h9 : 1 - δ ≤ z.re := hzE
        exact ⟨fun h => by linarith [(hZ z h).2], by linarith, by linarith⟩
  · have h1 (s : Bool) : ‖χ s z • realMatrix (B s) (a' z)‖ ≤ ‖a' z‖ := by
      rw [norm_smul, norm_realMatrix (hB.mem_orthogonalGroup s), Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    beta_reduce
    rw [Fintype.sum_bool, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (h1 _) (h1 _))
  · have h1 : z.re < 0 ∨ 1 < z.re := by
      by_contra! h
      exact hz h
    beta_reduce
    rw [Fintype.sum_bool]
    obtain h1 | h1 := h1
    · rw [decide_eq_false (by linarith)]
      have h2 : χ true z = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
      have h3 : χ false z = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
      rw [h2, h3, zero_smul, zero_add, one_smul]
    · rw [decide_eq_true (by linarith)]
      have h2 : χ false z = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
      have h3 : χ true z = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))
      rw [h2, h3, zero_smul, add_zero, one_smul]

omit [T2Space Y] [CompactSpace Y] in
/-- Where modes do not vanish, the angle at the foot is that on the strip. -/
private theorem IsExchangeable.foot_of_typeMode_ne_zero (hP : P.IsExchangeable Z f G)
    (hX : P.HasSize Z) (ha : P.IsTest Z a) (h : P.typeMode f τ ρ a t y ≠ 0) :
    let p := P.curve.foot (t, y)
    ‖P.curve.σ t y‖ < P.curve.d ∧ P.typeLift τ p (a (P.curve.π p)) ≠ 0 ∧
      P.curve.IsOverStrip Z p ∧ P.cosine p.2 = P.cosine₁ (P.curve.π p).re := by
  obtain ⟨T, hT⟩ := exists_typeMode_eq P f τ ρ t y
  have hd := hX.isCurveSetting.isRetraction
  have h1 : ‖P.curve.σ t y‖ < P.curve.d := by
    by_contra! h1
    exact h (by rw [hT, tubeCutoff_eq_zero hd.pos (by linarith [hd.pos]), zero_smul, map_zero])
  have h2 : P.typeLift τ (P.curve.foot (t, y)) (a (P.curve.π (P.curve.foot (t, y)))) ≠ 0 :=
    fun h2 => h (by rw [hT, h2, smul_zero, map_zero])
  have h3 := hP.angle_eq_of_ne_zero (t := (P.curve.foot (t, y)).1) (y := (P.curve.foot (t, y)).2) ha
    (hd.eq_zero (t, y) h1) h2
  exact ⟨h1, h2, h3.1, h3.2.1⟩

omit [T2Space Y] [CompactSpace Y] in
/-- Modes are turned by the unit field of the curve. -/
private theorem IsExchangeable.turn_typeMode (hP : P.IsExchangeable Z f G) (hX : P.HasSize Z)
    (ha : P.IsTest Z a) :
    P.sine y • turnPair (P.turn t y) (direction P.isFrame P.field y) (P.typeMode f τ ρ a t y) =
      P.sine y • turnPair (P.curve.v t y) (direction P.isFrame P.field y)
        (P.typeMode f τ ρ a t y) := by
  obtain h0 | h0 := eq_or_ne (P.sine y) 0
  · rw [h0, zero_smul, zero_smul]
  obtain h1 | h1 := eq_or_ne (P.typeMode f τ ρ a t y) 0
  · simp [h1, turnPair]
  obtain ⟨h2, -, h3, -⟩ := hP.foot_of_typeMode_ne_zero hX ha h1
  rw [hP.turn_eq h2 h3 h0]

omit [T2Space Y] [CompactSpace Y] in
/-- Over the strip, copies that are exchanged have the same curve. -/
private theorem AreExchanged.isOverStrip (h : P.AreExchanged Z P') (hX : P.HasSize Z)
    {i j : Fin g} {s : Bool} (hij : P.mixed s i j) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (P.handle i s).source) (hx0 : P.cosine (P.handle i s x) ≠ 0)
    (hσ : ‖P'.curve.σ t (P'.handle j s x)‖ < min P.curve.d P'.curve.d)
    (ha' : P'.IsTest Z a') (h0 : P'.typeLift τ (P'.curve.foot (t, P'.handle j s x))
      (a' (P'.curve.π (P'.curve.foot (t, P'.handle j s x)))) ≠ 0)
    (h1 : P'.curve.IsOverStrip Z (P'.curve.foot (t, P'.handle j s x))) :
    P.curve.σ t (P.handle i s x) = P'.curve.σ t (P'.handle j s x) ∧
      P.curve.IsOverStrip Z (P.curve.foot (t, P.handle i s x)) ∧
      P'.curve.π (P'.curve.foot (t, P'.handle j s x)) =
        P.curve.π (P.curve.foot (t, P.handle i s x)) := by
  obtain ⟨h2, -, t₀, x₀, -, h3, h4, h5, h6, h7⟩ := h.curve_eq hij hx hx0 t (.inr ⟨hσ, h1⟩)
  rw [h4] at h0
  rw [h3, h4]
  have h8 {b b' : EuclideanSpace ℂ (Fin g)} (hb : b i = b' j) :
      P'.typeLift τ (t₀, P'.handle j s x₀) b' = P.typeLift τ (t₀, P.handle i s x₀) b := by
    cases τ
    exacts [(h7 b b' hb).2, (h7 b b' hb).1]
  refine ⟨h2.self_of_nhds.symm, ⟨i, a' (P'.curve.π (t₀, P'.handle j s x₀)) j, ?_, ?_⟩, h5⟩
  · have h9 := (ha' j).tsupport_subset (subset_tsupport _ fun h9 => h0 (by
      rw [h8 (b := 0) h9.symm, map_zero]))
    have h10 := h9.2.1
    have h11 := h9.2.2
    have h12 := hX.hasBarriers.left i
    have h13 := hX.hasBarriers.right i
    have h14 := Z.r_pos
    have h15 := h.q'_eq hij
    rw [h5] at h10 h11
    refine ⟨notMem_empty _, ?_⟩
    cases s
    · have h16 := of_decide_eq_false h6
      exact ⟨by linarith, by linarith⟩
    · have h16 := of_decide_eq_true h6
      exact ⟨by linarith, by linarith⟩
  · rw [h8 (b := .single i (a' (P'.curve.π (t₀, P'.handle j s x₀)) j)) (by simp)] at h0
    cases τ
    exacts [.inr h0, .inl h0]

omit [T2Space Y] [CompactSpace Y] in
/-- Near the curve and behind the edges, the modes of both copies agree in the cores. -/
private theorem AreExchanged.sum_typeMode_eq (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G') (hX : P.HasSize Z)
    (hX' : P'.HasSize Z) {B : Bool → Matrix (Fin g) (Fin g) ℝ} (hB : P.Mixes B) {i : Fin g}
    {s : Bool} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (P.handle i s).source)
    (hx0 : P.cosine (P.handle i s x) ≠ 0)
    (hσ : ‖P.curve.σ t (P.handle i s x)‖ ≤ min P.curve.d P'.curve.d / 3)
    (hS : P.curve.IsOverStrip Z (P.curve.foot (t, P.handle i s x)))
    (ha : a (P.curve.π (P.curve.foot (t, P.handle i s x))) =
      realMatrix (B (decide (1 / 2 < (P.curve.π (P.curve.foot (t, P.handle i s x))).re)))
        (a' (P.curve.π (P.curve.foot (t, P.handle i s x))))) :
    ∑ j, B s i j • P'.typeMode f τ ρ a' t (P'.handle j s x) =
      P.typeMode f τ ρ a t (P.handle i s x) := by
  have hd := hX.isCurveSetting.isRetraction.pos
  have hd' := hX'.isCurveSetting.isRetraction.pos
  have hd0 : 0 < min P.curve.d P'.curve.d := lt_min hd hd'
  have h1 {j : Fin g} (hj : B s i j ≠ 0) :=
    h.curve_eq (hB.mixed hj) hx hx0 t (.inl ⟨by linarith, hS⟩)
  have h2 := WideCurve.sum_mode_eq (he := P.isFrame) (he' := P'.isFrame) (u := P.field)
    (u' := P'.field) (κ := 1 / 2) (f := f) (ρ := ρ) (X := P.curve) (X' := P'.curve) (a := a)
    (a' := a') (t := t) (H := P.handle i s) (H' := fun j => P'.handle j s) (i := i) (B := B s i)
    (hB.exists_ne_zero s i) hx (fun j hj => ?_) hd hd'
    (hσ.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
    (hσ.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))) ?_ ?_
  · cases τ
    exacts [h2.2, h2.1]
  · obtain ⟨h3, hv, t₀, x₀, -, h4, h5, h6, -, h7⟩ := h1 hj
    rw [h4, h5]
    exact ⟨by rwa [h.source_eq i j s s], h.isFrameIdentification (hB.mixed hj),
      (h.eq (hB.mixed hj) hx).1, hv, h3, h6, h7⟩
  · exact ((hX.isTransverseSection.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)).mdifferentiableAt
  · obtain ⟨j, hj⟩ := hB.exists_ne_zero s i
    obtain ⟨-, -, t₀, x₀, -, h4, -, -, h5, -⟩ := h1 hj
    rw [h4] at ha ⊢
    rw [ha, h5, realMatrix_apply]

open Classical in
/-- In the cores the modes of both copies differ little. -/
private theorem AreExchanged.exists_norm_sub_le (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G') (hX : P.HasSize Z)
    (hX' : P'.HasSize Z) : ∃ D, 0 ≤ D ∧ ∀ τ ρ B a a', P.Mixes B → P.IsTest Z a →
      P'.IsTest Z a' →
      (∀ z : ℂ, z.re ∉ Icc (0 : ℝ) 1 → a z = realMatrix (B (decide (1 / 2 < z.re))) (a' z)) →
      ∀ t i s, ∀ x ∈ (P.handle i s).source,
        ‖P.cosine (P.handle i s x) • (P.typeMode f τ ρ a t (P.handle i s x) -
            ∑ j, B s i j • P'.typeMode f τ ρ a' t (P'.handle j s x))‖ ≤
          D * (‖‖P.curve.σ t (P.handle i s x)‖ • P.typeMode f τ ρ a t (P.handle i s x)‖ +
            ∑ j with B s i j ≠ 0, ‖‖P'.curve.σ t (P'.handle j s x)‖ •
              P'.typeMode f τ ρ a' t (P'.handle j s x)‖) := by
  obtain ⟨D₁, hD₁⟩ := hX.isCurveSetting.exists_abs_sub_foot_le hX.isTransverseSection
    (hasBoundedDerivs_const P.isFrame hP.contMDiff_cosine)
  obtain ⟨D₂, hD₂⟩ := hX'.isCurveSetting.exists_abs_sub_foot_le hX'.isTransverseSection
    (hasBoundedDerivs_const P'.isFrame hP'.contMDiff_cosine)
  have hd : 0 < min P.curve.d P'.curve.d :=
    lt_min hX.isCurveSetting.isRetraction.pos hX'.isCurveSetting.isRetraction.pos
  set d := min P.curve.d P'.curve.d with hd'
  let D := max (max |D₁| |D₂|) (3 / d)
  refine ⟨D, by positivity, fun τ ρ B a a' hB ha ha' haa' t i s x hx => ?_⟩
  obtain hx0 | hx0 := eq_or_ne (P.cosine (P.handle i s x)) 0
  · rw [hx0, zero_smul, norm_zero]
    positivity
  have h0 : |P.cosine (P.handle i s x)| ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).1 (by nlinarith [hP.sq_add_sq (P.handle i s x)])
  have h1 {b : ℝ} (hb : d / 3 < b) : |P.cosine (P.handle i s x)| ≤ D * b := by
    refine h0.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  by_cases h2 : ‖P.curve.σ t (P.handle i s x)‖ ≤ d / 3 ∧
      P.curve.IsOverStrip Z (P.curve.foot (t, P.handle i s x)) ∧
        (P.curve.π (P.curve.foot (t, P.handle i s x))).re ∉ Icc (0 : ℝ) 1
  · rw [h.sum_typeMode_eq hP hP' hX hX' hB hx hx0 h2.1 h2.2.1 (haa' _ h2.2.2), sub_self, smul_zero,
      norm_zero]
    positivity
  -- the modes of the first copy
  have h3 : |P.cosine (P.handle i s x)| * ‖P.typeMode f τ ρ a t (P.handle i s x)‖ ≤
      D * ‖‖P.curve.σ t (P.handle i s x)‖ • P.typeMode f τ ρ a t (P.handle i s x)‖ := by
    obtain h3 | h3 := eq_or_ne (P.typeMode f τ ρ a t (P.handle i s x)) 0
    · simp [h3]
    obtain ⟨h4, -, h5, h6⟩ := hP.foot_of_typeMode_ne_zero hX ha h3
    rw [norm_smul, norm_norm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases h7 : ‖P.curve.σ t (P.handle i s x)‖ ≤ d / 3
    · have h8 : (P.curve.π (P.curve.foot (t, P.handle i s x))).re ∈ Icc (0 : ℝ) 1 := by
        by_contra h8
        exact h2 ⟨h7, h5, h8⟩
      have h9 := hD₁ t (P.handle i s x) h4
      rw [h6, hP.cosine₁_eq_zero h8, sub_zero] at h9
      exact h9.trans (mul_le_mul_of_nonneg_right ((le_abs_self D₁).trans
        ((le_max_left _ _).trans (le_max_left _ _))) (norm_nonneg _))
    · exact h1 (not_le.1 h7)
  -- the modes of the second copy
  have h4 (j : Fin g) (hj : B s i j ≠ 0) :
      |P.cosine (P.handle i s x)| * ‖P'.typeMode f τ ρ a' t (P'.handle j s x)‖ ≤
        D * ‖‖P'.curve.σ t (P'.handle j s x)‖ • P'.typeMode f τ ρ a' t (P'.handle j s x)‖ := by
    obtain h3 | h3 := eq_or_ne (P'.typeMode f τ ρ a' t (P'.handle j s x)) 0
    · simp [h3]
    obtain ⟨h4, h4', h5, h6⟩ := hP'.foot_of_typeMode_ne_zero hX' ha' h3
    rw [norm_smul, norm_norm, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases h7 : ‖P'.curve.σ t (P'.handle j s x)‖ ≤ d / 3
    · obtain ⟨h8, h9, h10⟩ := h.isOverStrip hX (hB.mixed hj) hx hx0 (by linarith) ha' h4' h5
      have h11 : (P'.curve.π (P'.curve.foot (t, P'.handle j s x))).re ∈ Icc (0 : ℝ) 1 := by
        rw [h10]
        by_contra h11
        exact h2 ⟨by rwa [h8], h9, h11⟩
      have h12 := hD₂ t (P'.handle j s x) h4
      rw [h6, hP'.cosine₁_eq_zero h11, sub_zero, (h.eq (hB.mixed hj) hx).2.1, abs_neg] at h12
      exact h12.trans (mul_le_mul_of_nonneg_right ((le_abs_self D₂).trans
        ((le_max_right _ _).trans (le_max_left _ _))) (norm_nonneg _))
    · exact h1 (not_le.1 h7)
  have h5 : ‖∑ j, B s i j • P'.typeMode f τ ρ a' t (P'.handle j s x)‖ ≤
      ∑ j with B s i j ≠ 0, ‖P'.typeMode f τ ρ a' t (P'.handle j s x)‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hB.abs_le_one s i j)
    · simp [not_not.1 hj]
  rw [norm_smul, Real.norm_eq_abs, mul_add, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_right h5 _))
    (abs_nonneg _)).trans ?_
  rw [mul_add, Finset.mul_sum]
  exact add_le_add h3 (Finset.sum_le_sum fun j hj => h4 j (Finset.mem_filter.1 hj).2)

omit [T2Space Y] in
/-- Fields whose lengths are bounded by functions on both copies. -/
private theorem AreExchanged.pathMean_sq_le (h : P.AreExchanged Z P') {F : ℝ → Y → SpinorPair}
    {q q' : ℝ × Y → ℝ} {c : ℝ} (hq : Integrable q (volume.prod (frameVolume P.frame)))
    (hq' : Continuous q') (hc : HasCompactSupport q') (h0 : ∀ p, 0 ≤ q' p) (hc0 : 0 ≤ c)
    {J : Fin g → Bool → Finset (Fin g)} (hJ : ∀ i s, ∀ j ∈ J i s, P.mixed s i j)
    (hF : ∀ t y, ‖F t y‖ ^ 2 ≤ q (t, y) + c * ∑ i, ∑ s, ∑ j ∈ J i s,
      ((P.handle i s).symm.trans (P'.handle j s)).source.indicator
        (fun y => q' (t, (P.handle i s).symm.trans (P'.handle j s) y)) y) :
    pathMean P.frame F ^ 2 ≤ ∫ p, q p ∂(volume.prod (frameVolume P.frame)) +
      c * (2 * g ^ 2 * ∫ p, q' p ∂(volume.prod (frameVolume P'.frame))) := by
  have h1 (i s j) (hj : j ∈ J i s) := integral_indicator_comp_le P.isFrame P'.isFrame
    (h.symm.isFrameIdentification ((h.mixed_iff s i j).2 (hJ i s j hj))) hq' hc h0
  have h2 (i s) := integrable_finsetSum _ fun j hj => (h1 i s j hj).1
  have h3 (i) := integrable_finsetSum Finset.univ fun s _ => h2 i s
  have h4 := integrable_finsetSum Finset.univ fun i _ => h3 i
  rw [pathMean_sq]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hq.add (h4.const_mul c))
    (.of_forall fun p => hF p.1 p.2)).trans ?_
  rw [integral_add' hq (h4.const_mul c), integral_const_mul]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hc0) _
  have h5 (i s) : ∫ p : ℝ × Y, ∑ j ∈ J i s,
      ((P.handle i s).symm.trans (P'.handle j s)).source.indicator
        (fun y => q' (p.1, (P.handle i s).symm.trans (P'.handle j s) y)) p.2
          ∂(volume.prod (frameVolume P.frame)) ≤
        g * ∫ p, q' p ∂(volume.prod (frameVolume P'.frame)) := by
    rw [integral_finsetSum _ fun j hj => (h1 i s j hj).1]
    refine (Finset.sum_le_card_nsmul _ _ _ fun j hj => (h1 i s j hj).2).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg h0)
    exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin g).le
  rw [integral_finsetSum _ fun i _ => h3 i]
  refine (Finset.sum_le_sum fun i _ => (integral_finsetSum _ fun s _ => h2 i s).trans_le
    (Finset.sum_le_sum fun s _ => h5 i s)).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  ring

open Classical in
/-- The square of the difference of the modes of both copies. -/
private theorem AreExchanged.exists_norm_sub_sq_le (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G') (hX : P.HasSize Z)
    (hX' : P'.HasSize Z) : ∃ D, 0 ≤ D ∧ ∀ τ ρ B a a' t (W : Y → SpinorPair), P.Mixes B →
      P.IsTest Z a → P'.IsTest Z a' →
      (∀ z : ℂ, z.re ∉ Icc (0 : ℝ) 1 → a z = realMatrix (B (decide (1 / 2 < z.re))) (a' z)) →
      (∀ i s, ∀ x ∈ (P.handle i s).source, W (P.handle i s x) =
        ∑ j, B s i j • P'.typeMode f τ ρ a' t (P'.handle j s x)) →
      ∀ y, ‖P.cosine y • (P.typeMode f τ ρ a t y - W y)‖ ^ 2 ≤
        D * (‖‖P.curve.σ t y‖ • P.typeMode f τ ρ a t y‖ ^ 2 +
          ∑ i, ∑ s, ∑ j with B s i j ≠ 0,
            ((P.handle i s).symm.trans (P'.handle j s)).source.indicator
              (fun y => ‖‖P'.curve.σ t ((P.handle i s).symm.trans (P'.handle j s) y)‖ •
                P'.typeMode f τ ρ a' t ((P.handle i s).symm.trans (P'.handle j s) y)‖ ^ 2) y) := by
  obtain ⟨D, hD, h1⟩ := h.exists_norm_sub_le (f := f) hP hP' hX hX'
  refine ⟨2 * D ^ 2 * (g + 1), by positivity, fun τ ρ B a a' t W hB ha ha' haa' hW y => ?_⟩
  have h2 (i s) : 0 ≤ ∑ j with B s i j ≠ 0,
      ((P.handle i s).symm.trans (P'.handle j s)).source.indicator
        (fun y => ‖‖P'.curve.σ t ((P.handle i s).symm.trans (P'.handle j s) y)‖ •
          P'.typeMode f τ ρ a' t ((P.handle i s).symm.trans (P'.handle j s) y)‖ ^ 2) y :=
    Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => h2 i s
  obtain hx0 | hx0 := eq_or_ne (P.cosine y) 0
  · rw [hx0, zero_smul, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) h3)
  obtain ⟨i, s, hy⟩ : ∃ i s, y ∈ (P.handle i s).target := by
    simpa only [mem_iUnion] using hP.tsupport_subset (subset_tsupport _ hx0)
  have hx := (P.handle i s).map_target hy
  have h4 := h1 τ ρ B a a' hB ha ha' haa' t i s _ hx
  rw [← hW i s _ hx, (P.handle i s).right_inv hy] at h4
  refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
  have h5 := (Finset.single_le_sum (fun s _ => h2 i s) (Finset.mem_univ s)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun s _ => h2 i s) (Finset.mem_univ i))
  have h6 (j) : ((P.handle i s).symm.trans (P'.handle j s)).source.indicator
      (fun y => ‖‖P'.curve.σ t ((P.handle i s).symm.trans (P'.handle j s) y)‖ •
        P'.typeMode f τ ρ a' t ((P.handle i s).symm.trans (P'.handle j s) y)‖ ^ 2) y =
      ‖‖P'.curve.σ t (P'.handle j s ((P.handle i s).symm y))‖ •
        P'.typeMode f τ ρ a' t (P'.handle j s ((P.handle i s).symm y))‖ ^ 2 :=
    indicator_of_mem (by simp [hy, h.source_eq i j s s]) _
  simp only [h6] at h5
  have h7 := sq_sum_le_card_mul_sum_sq (s := {j | B s i j ≠ 0}) (f := fun j =>
    ‖‖P'.curve.σ t (P'.handle j s ((P.handle i s).symm y))‖ •
      P'.typeMode f τ ρ a' t (P'.handle j s ((P.handle i s).symm y))‖)
  have h8 : (Finset.card {j | B s i j ≠ 0} : ℝ) ≤ g := by
    exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin g).le
  have h9 := (h7.trans (mul_le_mul_of_nonneg_right h8
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg g))
  rw [mul_pow, mul_comm 2, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (add_sq_le.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two))
    (sq_nonneg D)
  refine (add_le_add_right h9 _).trans ?_
  rw [add_mul, one_mul, mul_add]
  have h10 := mul_nonneg (Nat.cast_nonneg (α := ℝ) g)
    (sq_nonneg ‖‖P.curve.σ t y‖ • P.typeMode f τ ρ a t y‖)
  linarith

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Exchanged functions on the strip, written with functions on the strip of one copy. -/
private theorem IsExchangeable.turnStrip_eq {B : Bool → Matrix (Fin g) (Fin g) ℝ}
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, P.cosine₁ x = 0)
    (h : ∀ z : ℂ, z.re ∉ Icc (0 : ℝ) 1 → b z = realMatrix (B (decide (1 / 2 < z.re))) (a' z)) :
    P.turnStrip B a a' =
      (fun z => (P.sine₁ z.re * P.unit) • a z) - fun z => P.cosine₁ z.re • b z := by
  funext z
  ext i
  by_cases hz : z.re ∈ Icc (0 : ℝ) 1
  · simp [ExchangeSide.turnStrip, h0 _ hz]
  · simp [ExchangeSide.turnStrip, h z hz, realMatrix_apply]

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem IsTest.smul {q : ℂ → ℂ} (hq : ContDiff ℝ ∞ q) (ha : P.IsTest Z a) :
    P.IsTest Z fun z => q z • a z := fun j =>
  ⟨hq.mul (ha j).contDiff, (ha j).hasCompactSupport.mul_left,
    (tsupport_mul_subset_right (f := q) (g := fun z => a z j)).trans (ha j).tsupport_subset⟩

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem IsTest.sqrt_integral_le (ha : P.IsTest Z a) (h : ∀ z, ‖b z‖ ≤ 2 * ‖a z‖) :
    √(∫ z, ‖b z‖ ^ 2) ≤ 2 * √(∫ z, ‖a z‖ ^ 2) := by
  have h0 : Integrable fun z => ‖a z‖ ^ 2 :=
    ((WideCurve.contDiff_of_isPlaneTest ha).continuous.norm.pow 2).integrable_of_hasCompactSupport
      ((WideCurve.hasCompactSupport_of_isPlaneTest ha).mono fun z hz h0 => hz (by simp [h0]))
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (h0.const_mul _)
    (.of_forall fun z => ?_)
  exact (pow_le_pow_left₀ (norm_nonneg _) (h z) 2).trans_eq (mul_pow _ _ _)

open Classical in
/-- Both types of modes along the curves are exchanged as the functions on the strips. -/
private theorem AreExchanged.exists_pathMean_typeMode_le (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G') (hX : P.HasSize Z)
    (hX' : P'.HasSize Z) (hf : IsProfile (1 / 2) f)
    (hZ : ∃ δ > 0, ∀ z ∈ P.curve.Z, z.re ∈ Icc δ (1 - δ)) : ∃ C ρ₀ : ℝ,
    ∀ τ ρ B a a' (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ → P.Mixes B → P.IsTest Z a → P'.IsTest Z a' →
      (∀ t, P.Turns P' B t (P.typeMode f τ ρ a t) (P'.typeMode f τ ρ a' t) (U t)) →
        pathMean P.frame (fun t y => U t y - P.typeMode f τ ρ (P.turnStrip B a a') t y) ≤
          C / ρ * (√(∫ z, ‖a z‖ ^ 2) + √(∫ z, ‖a' z‖ ^ 2)) := by
  obtain ⟨C₁, ρ₁, hC₁, h1⟩ := exists_pathMean_turn_sub_le hX hf
    (hasBoundedDerivs_const P.isFrame hP.contMDiff_cosine)
    (hasBoundedDerivs_const P.isFrame hP.contMDiff_sine)
  obtain ⟨C₂, ρ₂, hC₂, hρ₂, h2⟩ := exists_typeMode_le hX hf
  obtain ⟨C₃, ρ₃, hC₃, hρ₃, h3⟩ := exists_typeMode_le hX' hf
  obtain ⟨D, hD, h4⟩ := h.exists_norm_sub_sq_le (f := f) hP hP' hX hX'
  have hC : 0 ≤ 8 * C₁ ^ 2 + 2 * D * (4 * C₂ ^ 2 + 2 * g ^ 2 * C₃ ^ 2) := by positivity
  refine ⟨√(8 * C₁ ^ 2 + 2 * D * (4 * C₂ ^ 2 + 2 * g ^ 2 * C₃ ^ 2)), max ρ₁ (max ρ₂ ρ₃),
    fun τ ρ B a a' U hρ hB ha ha' hU => ?_⟩
  obtain ⟨hρ1, hρ'⟩ := max_le_iff.1 hρ
  obtain ⟨hρ2, hρ3⟩ := max_le_iff.1 hρ'
  have hρ0 : 0 < ρ := one_pos.trans_le (hρ₂.trans hρ2)
  obtain ⟨b, hb, hba, hb'⟩ := h.exists_mixed_eq hX hZ hB ha'
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have h5 : P.IsTest Z fun z => P.cosine₁ z.re • b z := by
    simpa using hb.smul (Complex.ofRealCLM.contDiff.comp (hP.contDiff_cosine₁.comp hre))
  obtain ⟨h6, h7⟩ := h1 τ ρ a b _ _ hρ1 ha hb
    (ha.smul ((Complex.ofRealCLM.contDiff.comp (hP.contDiff_sine₁.comp hre)).mul contDiff_const))
    h5 fun t y h0 => ⟨(hP.typeLift_smul ha h0).1, (hP.typeLift_smul hb h0).2⟩
  rw [IsExchangeable.turnStrip_eq (fun x hx => hP.cosine₁_eq_zero hx) hb']
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Y → SpinorPair, F = fun t y => P.sine y • turnPair (P.curve.v t y)
    (direction P.isFrame P.field y) (P.typeMode f τ ρ a t y) - P.cosine y • P.typeMode f τ ρ b t y -
      P.typeMode f τ ρ ((fun z => (P.sine₁ z.re * P.unit) • a z) - fun z => P.cosine₁ z.re • b z)
        t y := ⟨_, rfl⟩
  replace h6 : IsTestField univ F := hF ▸ h6
  replace h7 : pathMean P.frame F ≤ C₁ / ρ * (√(∫ z, ‖a z‖ ^ 2) + √(∫ z, ‖b z‖ ^ 2)) := hF ▸ h7
  choose W hW hU using hU
  -- lengths
  have := isFiniteMeasure_frameVolume P.isFrame
  have h8 := (h2 τ ρ b hρ2 hb).1
  have h9 := (h3 τ ρ a' hρ3 ha').1
  have h10 : Integrable (fun p : ℝ × Y => ‖‖P.curve.σ p.1 p.2‖ • P.typeMode f τ ρ b p.1 p.2‖ ^ 2)
      (volume.prod (frameVolume P.frame)) :=
    ((hX.isTransverseSection.contMDiff.continuous.norm.smul
      h8.1.continuous).norm.pow 2).integrable_of_hasCompactSupport
        (h8.2.1.mono fun p hp h0 => hp (by simp [h0]))
  have h11 := h.pathMean_sq_le (c := 2 * D) (q' := fun p =>
      ‖‖P'.curve.σ p.1 p.2‖ • P'.typeMode f τ ρ a' p.1 p.2‖ ^ 2)
    (((h6.integrable_norm_sq P.isFrame).const_mul 2).add (h10.const_mul (2 * D)))
    ((hX'.isTransverseSection.contMDiff.continuous.norm.smul h9.1.continuous).norm.pow 2)
    (h9.2.1.mono fun p hp h0 => hp (by simp [h0])) (fun _ => sq_nonneg _) (by positivity)
    (J := fun i s => {j | B s i j ≠ 0}) (fun i s j hj => hB.mixed (Finset.mem_filter.1 hj).2)
    (F := fun t y => U t y - P.typeMode f τ ρ
      ((fun z => (P.sine₁ z.re * P.unit) • a z) - fun z => P.cosine₁ z.re • b z) t y)
    fun t y => ?_
  · rw [integral_add' ((h6.integrable_norm_sq P.isFrame).const_mul 2) (h10.const_mul _),
      integral_const_mul, integral_const_mul] at h11
    have h12 := (pathMean_sq (e := P.frame)
      fun t y => ‖P.curve.σ t y‖ • P.typeMode f τ ρ b t y).symm
    have h13 := (pathMean_sq (e := P'.frame)
      fun t y => ‖P'.curve.σ t y‖ • P'.typeMode f τ ρ a' t y).symm
    rw [h12, h13, (pathMean_sq (e := P.frame) F).symm] at h11
    refine (sq_le_sq₀ (pathMean_nonneg _) (by positivity)).1 (h11.trans ?_)
    rw [mul_pow, div_pow, Real.sq_sqrt hC]
    set S := √(∫ z, ‖a z‖ ^ 2) + √(∫ z, ‖a' z‖ ^ 2)
    have hS1 : 0 ≤ √(∫ z, ‖a z‖ ^ 2) := Real.sqrt_nonneg _
    have hS2 : 0 ≤ √(∫ z, ‖a' z‖ ^ 2) := Real.sqrt_nonneg _
    have h14 := ha'.sqrt_integral_le hba
    have h15 : pathMean P.frame F ≤ C₁ / ρ * (2 * S) :=
      h7.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h16 := (h2 τ ρ b hρ2 hb).2.trans (mul_le_mul_of_nonneg_left
      (h14.trans (by linarith : _ ≤ 2 * S)) (by positivity))
    have h17 := (h3 τ ρ a' hρ3 ha').2.trans
      (mul_le_mul_of_nonneg_left (by linarith : _ ≤ S) (by positivity))
    refine (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pathMean_nonneg _) h15 2) zero_le_two)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pathMean_nonneg _) h16 2) (by positivity)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (pathMean_nonneg _) h17 2) (by positivity)) (by positivity))).trans_eq ?_
    ring
  · have h12 := h4 τ ρ B b a' t (W t) hB hb ha' hb' (hW t) y
    have h13 (x x' x₁ x₂ : SpinorPair) : x - x' - x₁ = x - x₂ - x₁ + (x₂ - x') := by abel
    rw [hU, hP.turn_typeMode hX ha, h13 _ _ _ (P.cosine y • P.typeMode f τ ρ b t y), ← smul_sub,
      Pi.add_apply]
    have h14 := congrFun (congrFun hF t) y
    beta_reduce at h14
    rw [← h14]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans ?_)
    linarith

/-- **The modes along two exchanged curves are exchanged as the functions on the wide strips**, up
to small terms, for both types of modes. -/
theorem AreExchanged.eventually_pathMean_mode_le (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G') (hf : IsProfile (1 / 2) f)
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hZ : ∃ δ > 0, ∀ z ∈ P.curve.Z, z.re ∈ Icc δ (1 - δ)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ρ in atTop,
    ∀ B, P.Mixes B → ∀ (a a' : ℂ → EuclideanSpace ℂ (Fin g)) (U : ℝ → Y → SpinorPair),
      (∀ j, IsPlaneTest (stripPart Z.r P.curve.Z Z.q' j) fun z => a z j) →
      (∀ j, IsPlaneTest (stripPart Z.r P'.curve.Z Z.q' j) fun z => a' z j) →
      ((∀ t, P.Turns P' B t (P.curve.mode P.isFrame P.field (1 / 2) f ρ a t)
          (P'.curve.mode P'.isFrame P'.field (1 / 2) f ρ a' t) (U t)) →
        pathMean P.frame (fun t y => U t y - P.curve.mode P.isFrame P.field (1 / 2) f ρ
          (P.turnStrip B a a') t y) ≤ ε * (√(∫ z, ‖a z‖ ^ 2) + √(∫ z, ‖a' z‖ ^ 2))) ∧
      ((∀ t, P.Turns P' B t (P.curve.comode P.isFrame P.field (1 / 2) f ρ a t)
          (P'.curve.comode P'.isFrame P'.field (1 / 2) f ρ a' t) (U t)) →
        pathMean P.frame (fun t y => U t y - P.curve.comode P.isFrame P.field (1 / 2) f ρ
          (P.turnStrip B a a') t y) ≤ ε * (√(∫ z, ‖a z‖ ^ 2) + √(∫ z, ‖a' z‖ ^ 2))) := by
  obtain ⟨C, ρ₀, h1⟩ := h.exists_pathMean_typeMode_le hP hP' hX hX' hf hZ
  filter_upwards [eventually_ge_atTop ρ₀,
    (tendsto_id.const_div_atTop C).eventually_le_const hε] with ρ hρ hε B hB a a' U ha ha'
  have h2 := mul_le_mul_of_nonneg_right hε
    (by positivity : 0 ≤ √(∫ z, ‖a z‖ ^ 2) + √(∫ z, ‖a' z‖ ^ 2))
  exact ⟨fun hU => (h1 true ρ B a a' U hρ hB ha ha' hU).trans h2,
    fun hU => (h1 false ρ B a a' U hρ hB ha ha' hU).trans h2⟩

end CurveCopy

end SeibergWitten.VortexSurface
