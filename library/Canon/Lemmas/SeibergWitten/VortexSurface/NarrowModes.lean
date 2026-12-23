/-
Modes in narrower tubes about a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NarrowTubes
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModes

/-!
# Modes in narrower tubes

The modes of functions on a wide strip are cut off at the boundary of a tube about the curve. They
are concentrated near the curve, so the width of the tube hardly matters.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.narrow`: the tube may be narrower.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_narrow_sub_le`: **the modes in a
  narrower tube** are near those in the wide one.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.VortexLine Set Topology
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Fields

variable {Y : Type*} {σ : ℝ → Y → ℍ[ℝ]} {d d' : ℝ}

/-- Where the function of a narrow tube is not zero, that of the wide one is one. -/
private theorem tubeCutoff_mul (hd : 0 < d') (h : 2 * d' ≤ d) (t : ℝ) (y : Y) :
    tubeCutoff σ d' t y * tubeCutoff σ d t y = tubeCutoff σ d' t y := by
  obtain h1 | h1 := le_total ‖σ t y‖ (d / 3)
  · rw [tubeCutoff_eq_one (by linarith) h1, mul_one]
  · rw [tubeCutoff_eq_zero hd (by linarith), zero_mul]

/-- Functions that are constant on normal discs, in a narrower tube. -/
private theorem spread_narrow {W : Type*} [AddCommGroup W] [Module ℝ W] (hd : 0 < d')
    (h : 2 * d' ≤ d) {foot : ℝ × Y → ℝ × Y} (η : ℝ → Y → W) (t : ℝ) (y : Y) :
    spread σ d' foot η t y = tubeCutoff σ d' t y • spread σ d foot η t y := by
  rw [spread, spread, smul_smul, tubeCutoff_mul hd h]

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Smooth functions that are constant on normal discs, in a narrower tube. -/
private theorem isTestField_spread_narrow (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun p : ℝ × Y => σ p.1 p.2) (hd : 0 < d') (h : 2 * d' ≤ d) {foot : ℝ × Y → ℝ × Y}
    {η : ℝ → Y → ℍ[ℝ]} {Ω : Set (ℝ × Y)}
    (hη : IsTestField (Ω ∪ {p | d' ≤ ‖σ p.1 p.2‖}) (spread σ d foot η)) :
    IsTestField Ω (spread σ d' foot η) := by
  have h1 : (fun p : ℝ × Y => spread σ d' foot η p.1 p.2) =
      fun p : ℝ × Y => tubeCutoff σ d' p.1 p.2 • spread σ d foot η p.1 p.2 :=
    funext fun p => spread_narrow hd h η p.1 p.2
  have h2 := hη.of_eq_zero (g := spread σ d' foot η) (h1 ▸ (contMDiff_tubeCutoff hσ hd).smul hη.1)
    fun t y h3 => by rw [spread_narrow hd h, h3, smul_zero]
  refine ⟨h2.1, h2.2.1, fun p hp => (h2.2.2 hp).resolve_right fun h3 => ?_⟩
  have h4 : ‖σ p.1 p.2‖ ≤ 2 * d' / 3 := by
    refine closure_minimal (t := {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ 2 * d' / 3}) (fun p h4 => ?_)
      (isClosed_le hσ.continuous.norm continuous_const) hp
    by_contra h5
    exact h4 (by simp only [spread, tubeCutoff_eq_zero hd (le_of_not_ge h5), zero_smul])
  have h5 : d' ≤ ‖σ p.1 p.2‖ := h3
  linarith

end Fields

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Functions on a strip as fields along a curve, with a narrower tube. -/
private theorem IsStripLift.narrow {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    {d d' : ℝ} {foot : ℝ × Y → ℝ × Y} {K : ℝ} {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ}
    {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) (hd : 0 < d')
    (hdd : 2 * d' ≤ d) : IsStripLift he u v Ω σ P B d' foot K W π L L' A A' C := by
  have h1 {a : ℂ → EuclideanSpace ℂ (Fin g)} {η : ℝ → Y → ℍ[ℝ]} (h2 : ∀ Ω' : Set (ℝ × Y),
      (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → π (foot p) ∈ tsupport a → p ∈ Ω') →
        IsTestField Ω' (spread σ d foot η)) (Ω' : Set (ℝ × Y))
      (h3 : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d' → π (foot p) ∈ tsupport a → p ∈ Ω') :
      IsTestField Ω' (spread σ d' foot η) :=
    isTestField_spread_narrow hσ hd hdd (h2 _ fun p _ hp =>
      (lt_or_ge ‖σ p.1 p.2‖ d').imp (h3 p · hp) id)
  refine { h with
    exists_field := fun a ha => ?_
    exists_conormal := fun a ha => ?_ }
  · obtain ⟨η, w, h2, h3, h4, h5, h6⟩ := h.exists_field a ha
    refine ⟨η, w, h2, h3, h4, fun t y h0 => ⟨(h5 t y h0).1, (h5 t y h0).2.1,
      (h5 t y h0).2.2.trans (curveOperator_congr ?_)⟩, h1 h6⟩
    have h7 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), ‖σ p.1 p.2‖ < d' / 3 :=
      hσ.continuous.norm.continuousAt.eventually_lt_const (by simpa [h0] using by positivity)
    filter_upwards [h7] with p hp
    rw [normalField, normalField, spread_narrow hd hdd, tubeCutoff_eq_one hd hp.le, one_smul]
  · obtain ⟨w, h2, h3, h4, h5⟩ := h.exists_conormal a ha
    exact ⟨w, h2, h3, h4, h1 h5⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The modes of the first type in a narrower tube. -/
private theorem unitMode_narrow {v : ℝ → Y → Fin 3 → ℝ} {κ : ℝ} {f : ℂ → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
    {d d' : ℝ} (hd : 0 < d') (h : 2 * d' ≤ d) {foot : ℝ × Y → ℝ × Y} (w : ℝ → Y → ℍ[ℝ]) (ρ t : ℝ)
    (y : Y) : unitMode he u v κ f σ d' foot w ρ t y =
      tubeCutoff σ d' t y • unitMode he u v κ f σ d foot w ρ t y := by
  have h1 : normalField he u v σ d' foot w t y =
      tubeCutoff σ d' t y • normalField he u v σ d foot w t y := by
    rw [normalField, normalField, spread_narrow hd h]
    exact map_smul (alphaMap (v t y) (direction he u y)) _ _
  rw [unitMode, unitMode, smul_comm, mode, mode, h1, normalVector_smul, Quaternion.star_smul,
    smul_mul_assoc, modeValue_smul]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The modes of the second type in a narrower tube. -/
private theorem unitComode_narrow {κ : ℝ} {f : ℂ → ℝ} {σ : ℝ → Y → ℍ[ℝ]} {d d' : ℝ} (hd : 0 < d')
    (h : 2 * d' ≤ d) {foot : ℝ × Y → ℝ × Y} (w : ℝ → Y → ℍ[ℝ]) (ρ t : ℝ) (y : Y) :
    unitComode he u κ f σ d' foot w ρ t y =
      tubeCutoff σ d' t y • unitComode he u κ f σ d foot w ρ t y := by
  rw [unitComode, unitComode, smul_comm, comode, comode, spread_narrow hd h,
    ← modeValue_smul (c := tubeCutoff σ d' t y), smul_comm (tubeCutoff σ d' t y) (-(1 / 2 : ℝ))]
  simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, Quaternion.im_smul]

namespace WideCurve

variable {K κ A r ℓ α β b : ℝ} {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g}

/-- **The tube about a wide curve may be narrower.** -/
theorem IsWide.narrow (hX : X.IsWide he u K κ A r ℓ α β b p q q') {d : ℝ} (hd : 0 < d)
    (h : 2 * d ≤ X.d) : IsWide he u K κ A r ℓ α β b p q q' { X with d := d } :=
  { hX with
    isCurveSetting := hX.isCurveSetting.mono hd (by linarith)
    isWideLift :=
      { hX.isWideLift with
        exists_isStripLift := hX.isWideLift.exists_isStripLift.imp fun _ h1 =>
          h1.narrow hX.isTransverseSection.contMDiff hd h } }

variable [T2Space Y] [CompactSpace Y]

/-- **The modes in a narrower tube** are near those in the wide one, at large scales. -/
theorem IsWide.exists_pathMean_narrow_sub_le (hX : X.IsWide he u K κ A r ℓ α β b p q q') {κ' : ℝ}
    {f : ℂ → ℝ} (hf : IsProfile κ' f) (hκ : 0 < κ') {d : ℝ} (hd : 0 < d) (h : 2 * d ≤ X.d) :
    ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)), 1 ≤ ρ →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      let X' : WideCurve Y g := { X with d := d }
      pathMean e (fun t y => X.mode he u κ' f ρ a t y - X'.mode he u κ' f ρ a t y) ≤
          C / ρ * √(∫ z, ‖a z‖ ^ 2) ∧
        pathMean e (fun t y => X.comode he u κ' f ρ a t y - X'.comode he u κ' f ρ a t y) ≤
          C / ρ * √(∫ z, ‖a z‖ ^ 2) := by
  obtain ⟨C, D, hC, h1⟩ := hX.isCurveSetting_region.exists_isConcentratedField (Z := univ)
    hX.isTransverseSection hf hκ
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  have hχ : HasBoundedDerivs e fun t y => 1 - tubeCutoff X.σ d t y :=
    (hX.isCurveSetting.isNormalSection.hasBoundedDerivs.1.comp he
      (contDiff_smoothTransition_norm hd)).comp he (contDiff_const.sub contDiff_id)
  refine ⟨|D fun t y => 1 - tubeCutoff X.σ d t y| * (C * √|K'|), by positivity, ?_⟩
  intro ρ a hρ ha X'
  have key {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField univ w)
      (hwΩ : IsTestField X.region (spread X.σ X.d X.foot w))
      (hwa : (∀ t y, X.σ t y = 0 → w t y = X.L (t, y) (a (X.π (t, y)))) ∨
        ∀ t y, X.σ t y = 0 → w t y = X.L' (t, y) (a (X.π (t, y)))) {m : ℝ → Y → SpinorPair}
      (hm : m ∈ ({unitMode he u X.v κ' f X.σ X.d X.foot w ρ,
        unitComode he u κ' f X.σ X.d X.foot w ρ} : Set (ℝ → Y → SpinorPair))) :
      pathMean e (fun t y => (1 - tubeCutoff X.σ d t y) • m t y) ≤
        |D fun t y => 1 - tubeCutoff X.σ d t y| * (C * √|K'|) / ρ * √(∫ z, ‖a z‖ ^ 2) := by
    have h2 := (h1 ρ w hρ hw hwΩ (fun _ _ _ _ => trivial) m hm).mul_pathMean_smul_le _ hχ
      fun t y _ h2 => by rw [tubeCutoff_eq_one hd (by rw [h2, norm_zero]; positivity), sub_self]
    have h3 : √(curveIntegral e X.σ X.foot fun t y => ‖w t y‖ ^ 2) ≤
        √|K'| * √(∫ z, ‖a z‖ ^ 2) := by
      rw [← Real.sqrt_mul (abs_nonneg _)]
      refine Real.sqrt_le_sqrt ((hL.curveIntegral_le w hw.1.continuous a ha hwa).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun _ => sq_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ (one_pos.trans_le hρ), mul_comm]
    refine h2.trans ((mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left h3 hC)
      (by positivity) (abs_nonneg _)).trans_eq ?_)
    ring
  constructor
  · obtain ⟨w, hw, hwΩ, -, hwa, h2⟩ := hX.exists_mode_eq ha
    refine (congrArg (pathMean e) (funext₂ fun t y => ?_)).trans_le
      (key hw hwΩ (.inl hwa) (.inl rfl))
    rw [← h2, sub_smul, one_smul]
    exact congrArg _ (unitMode_narrow hd h _ ρ t y)
  · obtain ⟨w, hw, hwΩ, -, hwa, h2⟩ := hX.exists_comode_eq ha
    refine (congrArg (pathMean e) (funext₂ fun t y => ?_)).trans_le
      (key hw hwΩ (.inr hwa) (.inr rfl))
    rw [← h2, sub_smul, one_smul]
    exact congrArg _ (unitComode_narrow hd h _ ρ t y)

end WideCurve

end SeibergWitten.VortexSurface
