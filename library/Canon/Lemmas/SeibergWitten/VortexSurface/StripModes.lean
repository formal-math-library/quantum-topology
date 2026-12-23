/-
Functions on a strip as variations of thin vortices along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneCutoff
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledModes
import Canon.Lemmas.SeibergWitten.VortexSurface.StripLift
import Canon.Lemmas.SeibergWitten.VortexSurface.UnitModes

/-!
# Functions on a strip and variations of vortices

A function on a strip moves the points of a holomorphic curve over it, and thin vortices along the
curve move with it.  The values of the linearised equation of the curve are variations of a second
type.  Both maps are bounded, and they take the linearised equation of the curve to that of the
vortices.

## Main definitions

* `SeibergWitten.VortexSurface.stripMode`, `SeibergWitten.VortexSurface.stripComode`: the variations
  of both types.

## Main results

* `SeibergWitten.VortexSurface.IsStripLift.exists_pathMean_le`: **both maps are bounded.**
* `SeibergWitten.VortexSurface.IsStripLift.exists_sqrt_le_pathMean`: **the first map is bounded
  below.**
* `SeibergWitten.VortexSurface.IsStripLift.exists_pathMean_sq_le`: products with a part of a
  variation of the first type.
* `SeibergWitten.VortexSurface.IsStripLift.exists_abs_integral_stripComode_le`: products with
  variations of the second type.
* `SeibergWitten.VortexSurface.IsStripLift.exists_abs_integral_sub_le`: **products with values of
  the linearised equations.**
-/

open Manifold MeasureTheory SeibergWitten.DiscSurface Set SeibergWitten.LargeField
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Modes

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}

/-- The variation of thin vortices which move with the points of the curve over the plane, by the
function `a`. -/
def stripMode (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (κ : ℝ) (f : ℂ → ℝ)
    (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (π : ℝ × Y → ℂ)
    (L : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]) (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)) :
    ℝ → Y → SpinorPair :=
  unitMode he u v κ f σ d foot (fun t y => L (t, y) (a (π (t, y)))) ρ

/-- The variation of the second type of thin vortices for the function `a` on the plane, which is a
value of the linearised equation of the curve. -/
def stripComode (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (κ : ℝ) (f : ℂ → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) (π : ℝ × Y → ℂ) (L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
    (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)) : ℝ → Y → SpinorPair :=
  unitComode he u κ f σ d foot (fun t y => L' (t, y) (a (π (t, y)))) ρ

end Modes

/-- Functions near the curve that are constant on normal discs depend on the values at the curve. -/
theorem IsRetraction.spread_congr {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {σ : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hd : IsRetraction e σ d foot R) {η η' : ℝ → Y → ℍ[ℝ]}
    (h : ∀ t y, σ t y = 0 → η t y = η' t y) : spread σ d foot η = spread σ d foot η' := by
  funext t y
  rcases lt_or_ge ‖σ t y‖ d with h1 | h1
  · rw [spread, spread, h _ _ (hd.eq_zero (t, y) h1)]
  · have h2 : 2 - 3 * ‖σ t y‖ / d ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hd.pos]
      linarith [hd.pos]
    rw [spread, spread, tubeCutoff, Real.smoothTransition.zero_of_nonpos h2, zero_smul, zero_smul]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d κ m₀ K : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {f : ℂ → ℝ} {μ w : ℝ → Y → ℝ} {g : ℕ} {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ}
  {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}

/-- The square of the length of a normal field along the curve. -/
private theorem IsCurveSetting.curveIntegral_nonneg (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {η : ℝ → Y → ℍ[ℝ]} (hη : IsTestField univ η) (hηΩ : IsTestField Ω (spread σ d foot η)) :
    0 ≤ curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 :=
  curveIntegral_norm_sq_nonneg (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hη hηΩ

namespace IsStripLift

variable (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
  (hS : IsCurveSetting he u v Ω σ P B d foot R)
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hσ : IsTransverseSection he u v σ) (hf : IsProfile κ f) (hκ : 0 < κ)

include h hS hΩ

omit [T2Space Y] [CompactSpace Y] in
/-- The normal discs of the curve over the support of a function on the strip. -/
private theorem mem_of_mem_tsupport {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d)
    (hpa : π (foot p) ∈ tsupport a) : p ∈ Ω ∧ ∃ i, π (foot p) ∈ W i := by
  have h1 : Function.support a ⊆ ⋃ i, tsupport fun z => a z i := fun z hz => by
    obtain ⟨i, hi⟩ : ∃ i, a z i ≠ 0 := not_forall.1 fun h0 => hz (PiLp.ext h0)
    exact mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (closure_minimal h1
    (isClosed_iUnion_of_finite fun i => isClosed_tsupport _) hpa)
  have h0 := hS.isRetraction.eq_zero p hp
  refine ⟨hΩ (foot p) p ?_ hp (hS.isRetraction.eq_self _ h0)
    (interior_subset (h.mem_interior i _ _ h0 ((ha i).tsupport_subset hi))),
    i, (ha i).tsupport_subset hi⟩
  rw [h0, norm_zero]
  exact hS.isRetraction.pos

omit [T2Space Y] [CompactSpace Y] in
/-- Functions on the strip as normal fields. -/
private theorem exists_normal (κ : ℝ) (f : ℂ → ℝ) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) : ∃ η w : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧
      IsTestField Ω (spread σ d foot η) ∧
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧ IsTestField univ w ∧
      (∀ t y, σ t y = 0 → η t y = L (t, y) (a (π (t, y))) ∧
        w t y = L' (t, y) (planeOperator A A' C a (π (t, y))) ∧
        w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) ∧
      ∀ ρ, stripMode he u v κ f σ d foot π L ρ a = unitMode he u v κ f σ d foot η ρ ∧
        stripComode he u κ f σ d foot π L' ρ (planeOperator A A' C a) =
          unitComode he u κ f σ d foot w ρ := by
  obtain ⟨η, w, h1, h2, h3, h4, h5⟩ := h.exists_field a ha
  have h6 : normalField he u v σ d foot (fun t y => L (t, y) (a (π (t, y)))) =
      normalField he u v σ d foot η := by
    have := hS.isRetraction.spread_congr (η := fun t y => L (t, y) (a (π (t, y)))) (η' := η)
      fun t y h0 => (h4 t y h0).1.symm
    funext t y
    rw [normalField, normalField, this]
  have h7 := hS.isRetraction.spread_congr
    (η := fun t y => L' (t, y) (planeOperator A A' C a (π (t, y)))) (η' := w)
    fun t y h0 => (h4 t y h0).2.1.symm
  refine ⟨η, w, h1, h5 Ω fun p hp hpa => (h.mem_of_mem_tsupport hS hΩ ha hp hpa).1, h3, h2, h4,
    fun ρ => ⟨?_, ?_⟩⟩
  · funext t y
    rw [stripMode, unitMode, h6, unitMode]
  · funext t y
    rw [stripComode, unitComode, h7, unitComode]

omit [T2Space Y] [CompactSpace Y] in
/-- Functions on the strip as conormal spinors. -/
private theorem exists_conormal' (κ : ℝ) (f : ℂ → ℝ) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) : ∃ w : ℝ → Y → ℍ[ℝ], IsTestField univ w ∧
      IsTestField Ω (spread σ d foot w) ∧ IsConormal he u v σ w ∧
      (∀ t y, σ t y = 0 → w t y = L' (t, y) (a (π (t, y)))) ∧
      ∀ ρ, stripComode he u κ f σ d foot π L' ρ a = unitComode he u κ f σ d foot w ρ := by
  obtain ⟨w, h1, h2, h3, h4⟩ := h.exists_conormal a ha
  have h5 := hS.isRetraction.spread_congr (η := fun t y => L' (t, y) (a (π (t, y)))) (η' := w)
    fun t y h0 => (h3 t y h0).symm
  refine ⟨w, h1, h4 Ω fun p hp hpa => (h.mem_of_mem_tsupport hS hΩ ha hp hpa).1, h2, h3,
    fun ρ => ?_⟩
  funext t y
  rw [stripComode, unitComode, h5, unitComode]

include hf hκ

include hσ in
/-- **Functions on the strip are bounded variations of the vortices.** -/
theorem exists_pathMean_le : ∃ C₁, 0 ≤ C₁ ∧ ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)), 1 ≤ ρ →
    (∀ i, IsPlaneTest (W i) fun z => a z i) →
    ∀ m ∈ ({stripMode he u v κ f σ d foot π L ρ a, stripComode he u κ f σ d foot π L' ρ a} :
      Set (ℝ → Y → SpinorPair)), IsTestField univ m ∧ pathMean e m ≤ C₁ * √(∫ z, ‖a z‖ ^ 2) := by
  obtain ⟨C₁, D, hC₁, h1⟩ := hS.exists_isConcentratedField (Z := univ) hσ hf hκ
  refine ⟨C₁ * √K, by positivity, fun ρ a hρ ha m hm => ?_⟩
  have key (w : ℝ → Y → ℍ[ℝ]) (hw : IsTestField univ w) (hw' : IsTestField Ω (spread σ d foot w))
      (hwa : (∀ t y, σ t y = 0 → w t y = L (t, y) (a (π (t, y)))) ∨
        ∀ t y, σ t y = 0 → w t y = L' (t, y) (a (π (t, y))))
      (hm : m ∈ ({unitMode he u v κ f σ d foot w ρ, unitComode he u κ f σ d foot w ρ} :
        Set (ℝ → Y → SpinorPair))) :
      IsTestField univ m ∧ pathMean e m ≤ C₁ * √K * √(∫ z, ‖a z‖ ^ 2) := by
    have h2 := h1 ρ w hρ hw hw' (fun _ _ _ _ => mem_univ _) m hm
    refine ⟨h2.isTestField, h2.pathMean_le.trans ?_⟩
    rw [mul_assoc, ← Real.sqrt_mul' _ (integral_nonneg fun z => sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (h.curveIntegral_le w hw.1.continuous a ha hwa)) hC₁
  rcases hm with hm | hm
  · obtain ⟨η, w, h2, h3, -, -, h4, h5⟩ := h.exists_normal hS hΩ κ f ha
    exact key η h2 h3 (.inl fun t y h0 => (h4 t y h0).1) (.inl (hm.trans (h5 ρ).1))
  · obtain ⟨w, h2, h3, -, h4, h5⟩ := h.exists_conormal' hS hΩ κ f ha
    exact key w h2 h3 (.inr h4) (.inr (hm.trans (h5 ρ)))

/-- **Functions on the strip are bounded by the variations of the vortices**, if they are bounded by
the normal fields. -/
theorem exists_sqrt_le_pathMean : ∃ ρ₀ : ℝ, ∀ (ρ N : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)), ρ₀ ≤ ρ →
    (∀ i, IsPlaneTest (W i) fun z => a z i) → (∀ η : ℝ → Y → ℍ[ℝ], IsTestField univ η →
      (∀ t y, σ t y = 0 → η t y = L (t, y) (a (π (t, y)))) →
        ∫ z, ‖a z‖ ^ 2 ≤ N ^ 2 * curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) →
      √(∫ z, ‖a z‖ ^ 2) ≤ 2 * |N| * pathMean e (stripMode he u v κ f σ d foot π L ρ a) := by
  obtain ⟨C₁, hC₁, h1⟩ := hS.exists_abs_pathMean_unitMode_sub_le hf hκ
  refine ⟨max 1 (2 * C₁), fun ρ N a hρ ha hN => ?_⟩
  obtain ⟨hρ1, hρC⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨η, w, h2, h3, h4, -, h5, h6⟩ := h.exists_normal hS hΩ κ f ha
  have h7 := (abs_le.1 ((h1 ρ η hρ1 h2 h3).1 h4)).1
  have h8 : C₁ / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ0]
    linarith
  have h9 := hS.curveIntegral_nonneg h2 h3
  have h10 := mul_le_mul_of_nonneg_right h8 h9
  rw [← (h6 ρ).1] at h7
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (pathMean_nonneg _),
    (hN η h2 fun t y h0 => (h5 t y h0).1).trans ?_⟩
  rw [mul_pow, mul_pow, sq_abs]
  have h11 : curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤
      2 ^ 2 * pathMean e (stripMode he u v κ f σ d foot π L ρ a) ^ 2 := by
    linarith [sq_nonneg (pathMean e (stripMode he u v κ f σ d foot π L ρ a))]
  calc N ^ 2 * _ ≤ N ^ 2 * _ := mul_le_mul_of_nonneg_left h11 (sq_nonneg N)
    _ = _ := by ring

/-- **Variations of the second type are bounded by the functions on the strip**, if the conormal
spinors are. -/
theorem exists_pathMean_stripComode_le {N : ℝ} (hN : ∀ (w : ℝ → Y → ℍ[ℝ])
      (a : ℂ → EuclideanSpace ℂ (Fin g)), IsTestField univ w →
      (∀ i, IsPlaneTest (W i) fun z => a z i) →
      (∀ t y, σ t y = 0 → w t y = L' (t, y) (a (π (t, y)))) →
        curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ N ^ 2 * ∫ z, ‖a z‖ ^ 2) :
    ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)), ρ₀ ≤ ρ →
      (∀ i, IsPlaneTest (W i) fun z => a z i) →
        pathMean e (stripComode he u κ f σ d foot π L' ρ a) ≤ 2 * |N| * √(∫ z, ‖a z‖ ^ 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := hS.exists_abs_pathMean_unitMode_sub_le hf hκ
  refine ⟨max 1 C₁, fun ρ a hρ ha => ?_⟩
  obtain ⟨hρ1, hρC⟩ := max_le_iff.1 hρ
  obtain ⟨w, h2, h3, h4, h5, h6⟩ := h.exists_conormal' hS hΩ κ f ha
  have h7 := (abs_le.1 ((h1 ρ w hρ1 h2 h3).2 h4)).2
  have h8 := hS.curveIntegral_nonneg h2 h3
  have h9 := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hρC (by linarith)) h8
  have h10 := hN w a h2 ha h5
  rw [← h6 ρ] at h7
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _)]
  nlinarith [mul_nonneg (sq_nonneg N) (integral_nonneg (μ := volume) fun z => sq_nonneg ‖a z‖)]

include hσ in
/-- **Products with variations of the second type** for functions `a` on the strip with support in
`U` depend only on the field where the function `q` is not zero, if `q` is one along the curve over
`U`. -/
theorem exists_abs_integral_stripComode_le {N : ℝ} (hN : ∀ (w : ℝ → Y → ℍ[ℝ])
      (a : ℂ → EuclideanSpace ℂ (Fin g)), IsTestField univ w →
      (∀ i, IsPlaneTest (W i) fun z => a z i) →
      (∀ t y, σ t y = 0 → w t y = L' (t, y) (a (π (t, y)))) →
        curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ N ^ 2 * ∫ z, ‖a z‖ ^ 2)
    {q : ℝ → Y → ℝ} (hq : HasBoundedDerivs e q) {U : Set ℂ}
    (hqU : ∀ t y, σ t y = 0 → π (t, y) ∈ U → q t y = 1) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)) (V : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      (∀ i, IsPlaneTest (W i) fun z => a z i) → (∀ z ∉ U, a z = 0) → IsTestField univ V →
        |∫ p : ℝ × Y, ⟪V p.1 p.2, stripComode he u κ f σ d foot π L' ρ a p.1 p.2⟫
            ∂(volume.prod (frameVolume e))| ≤
          (2 * |N| * pathMean e (fun t y => q t y • V t y) + γ * pathMean e V) *
            √(∫ z, ‖a z‖ ^ 2) := by
  obtain ⟨ρ₀, h1⟩ := h.exists_pathMean_stripComode_le hS hΩ hf hκ hN
  obtain ⟨C₁, D, hC₁, h2⟩ := hS.exists_isConcentratedField
    (Z := {p : ℝ × Y | π p ∈ U}) hσ hf hκ
  have hq' : HasBoundedDerivs e fun t y => 1 - q t y := hq.comp he (contDiff_const.sub contDiff_id)
  refine ⟨max (max 1 ρ₀) (|D fun t y => 1 - q t y| * (C₁ * |N|) / γ), fun ρ a V hρ ha haU hV => ?_⟩
  obtain ⟨⟨hρ1, hρ₀⟩, hργ⟩ := (max_le_iff.1 hρ).imp_left max_le_iff.1
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨w, h3, h4, -, h5, h6⟩ := h.exists_conormal' hS hΩ κ f ha
  have h7 := h2 ρ w hρ1 h3 h4 (fun t y h0 hw => by
    by_contra h8
    exact hw (by rw [h5 t y h0, haU _ h8, map_zero])) _ (.inr rfl)
  rw [← h6 ρ] at h7
  have h8 := h7.mul_pathMean_smul_le _ hq' fun t y h8 h0 => by rw [hqU t y h0 h8, sub_self]
  have h9 : √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) ≤ |N| * √(∫ z, ‖a z‖ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg N)]
    exact Real.sqrt_le_sqrt (hN w a h3 ha h5)
  have hm := h7.isTestField
  have hqV := (hV.smul_of_tsupport hq.contMDiff (subset_univ _)).isCompactPath
  have hqm : IsCompactPath fun t y => (1 - q t y) • stripComode he u κ f σ d foot π L' ρ a t y :=
    (hm.smul_of_tsupport hq'.contMDiff (subset_univ _)).isCompactPath
  have h10 := hqV.abs_integral_inner_le he hm.isCompactPath
  have h11 := hV.isCompactPath.abs_integral_inner_le he hqm
  have h12 : ∫ p : ℝ × Y, ⟪V p.1 p.2, stripComode he u κ f σ d foot π L' ρ a p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) =
        (∫ p : ℝ × Y, ⟪q p.1 p.2 • V p.1 p.2, stripComode he u κ f σ d foot π L' ρ a p.1 p.2⟫
          ∂(volume.prod (frameVolume e))) +
        ∫ p : ℝ × Y, ⟪V p.1 p.2, (1 - q p.1 p.2) •
          stripComode he u κ f σ d foot π L' ρ a p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
    rw [← integral_add (hqV.integrable_inner he hm.isCompactPath)
      (hV.isCompactPath.integrable_inner he hqm)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [h12]
  refine (abs_add_le _ _).trans ((add_le_add (h10.trans (mul_le_mul_of_nonneg_left
    (h1 ρ a hρ₀ ha) (pathMean_nonneg _))) (h11.trans (mul_le_mul_of_nonneg_left
      (?_ : _ ≤ γ * √(∫ z, ‖a z‖ ^ 2)) (pathMean_nonneg _)))).trans_eq (by ring))
  refine le_of_mul_le_mul_left (h8.trans ?_) hρ0
  have h13 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).1 hργ)
    (Real.sqrt_nonneg (∫ z, ‖a z‖ ^ 2))
  refine (mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left h9 hC₁) (by positivity)
    (abs_nonneg _)).trans ?_
  linarith

/-- The square of the norm of a variation of the first type is nearly at most the product of two
other ones, if this is true for the normal fields at the points of the curve. -/
theorem exists_pathMean_sq_le : ∃ C₁, 0 ≤ C₁ ∧ ∀ (ρ : ℝ) (a b c : ℂ → EuclideanSpace ℂ (Fin g)),
    1 ≤ ρ → (∀ i, IsPlaneTest (W i) fun z => a z i) → (∀ i, IsPlaneTest (W i) fun z => b z i) →
    (∀ i, IsPlaneTest (W i) fun z => c z i) → (∀ t y, σ t y = 0 →
      ‖L (t, y) (a (π (t, y)))‖ ^ 2 ≤ ⟪L (t, y) (b (π (t, y))), L (t, y) (c (π (t, y)))⟫) →
      pathMean e (stripMode he u v κ f σ d foot π L ρ a) ^ 2 ≤
        (∫ p : ℝ × Y, ⟪stripMode he u v κ f σ d foot π L ρ b p.1 p.2,
          stripMode he u v κ f σ d foot π L ρ c p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
        C₁ / ρ * ((∫ z, ‖a z‖ ^ 2) + (∫ z, ‖b z‖ ^ 2) + ∫ z, ‖c z‖ ^ 2) := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  obtain ⟨C₁, hC₁, h1⟩ := hS.exists_abs_pathMean_unitMode_sub_le hf hκ
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_integral_mode_mode_sub_le hn hn1 hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hf hκ
  have hc := integral_norm_modeValue_sq_pos hf hκ (a := 1) (b := 1) (.inl one_ne_zero)
  refine ⟨(C₁ + C₂ / ∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2) * |K|, by positivity,
    fun ρ a b c hρ ha hb hc' hab => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨η, w, g1, g2, g3, -, g4, g5⟩ := h.exists_normal hS hΩ κ f ha
  obtain ⟨η₁, w₁, k1, k2, k3, -, k4, k5⟩ := h.exists_normal hS hΩ κ f hb
  obtain ⟨η₂, w₂, l1, l2, l3, -, l4, l5⟩ := h.exists_normal hS hΩ κ f hc'
  have h3 := (abs_le.1 ((h1 ρ η hρ g1 g2).1 g3)).2
  have h4 := (abs_le.1 (h2 ρ η₁ η₂ hρ k1 k2 k3 l1 l2 l3)).1
  have h5 : curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤
      curveIntegral e σ foot fun t y => ⟪η₁ t y, η₂ t y⟫ :=
    VortexSurface.curveIntegral_le hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le
      hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le
      (isCurveFunction_norm_sq hS.isRetraction g1 g2)
      (k1.isCurveFunction_inner hS.isRetraction k2 l1.1.continuous) fun t y h0 => by
        rw [(g4 t y h0).1, (k4 t y h0).1, (l4 t y h0).1]
        exact hab t y h0
  have hle {η : ℝ → Y → ℍ[ℝ]} {a : ℂ → EuclideanSpace ℂ (Fin g)} (g1 : IsTestField univ η)
      (ha : ∀ i, IsPlaneTest (W i) fun z => a z i)
      (g4 : ∀ t y, σ t y = 0 → η t y = L (t, y) (a (π (t, y)))) :
      curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤ |K| * ∫ z, ‖a z‖ ^ 2 :=
    (h.curveIntegral_le η g1.1.continuous a ha (.inl g4)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (integral_nonneg fun z => sq_nonneg ‖a z‖))
  have h6 := hle g1 ha fun t y h0 => (g4 t y h0).1
  have h7 := hle k1 hb fun t y h0 => (k4 t y h0).1
  have h8 := hle l1 hc' fun t y h0 => (l4 t y h0).1
  have i1 := hS.curveIntegral_nonneg k1 k2
  have i2 := hS.curveIntegral_nonneg l1 l2
  have h10 : ∫ p : ℝ × Y, ⟪unitMode he u v κ f σ d foot η₁ ρ p.1 p.2,
      unitMode he u v κ f σ d foot η₂ ρ p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
        (∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2)⁻¹ *
          ∫ p : ℝ × Y, ⟪mode v e κ f ρ σ (normalField he u v σ d foot η₁) p.1 p.2,
            mode v e κ f ρ σ (normalField he u v σ d foot η₂) p.1 p.2⟫
              ∂(volume.prod (frameVolume e)) := by
    simp only [unitMode, real_inner_smul_left, real_inner_smul_right, integral_const_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le]
  rw [(g5 ρ).1, (k5 ρ).1, (l5 ρ).1, h10]
  have j1 : 0 ≤ ∫ z, ‖a z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have j2 : 0 ≤ ∫ z, ‖b z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have j3 : 0 ≤ ∫ z, ‖c z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  generalize (∫ z : ℂ, ‖modeValue κ f 1 ‖z‖ 1 1‖ ^ 2) = q at *
  generalize ∫ p : ℝ × Y, ⟪mode v e κ f ρ σ (normalField he u v σ d foot η₁) p.1 p.2,
    mode v e κ f ρ σ (normalField he u v σ d foot η₂) p.1 p.2⟫
      ∂(volume.prod (frameVolume e)) = I at *
  generalize curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) = S at *
  generalize curveIntegral e σ foot (fun t y => ‖η₁ t y‖ ^ 2) = S₁ at *
  generalize curveIntegral e σ foot (fun t y => ‖η₂ t y‖ ^ 2) = S₂ at *
  generalize curveIntegral e σ foot (fun t y => ⟪η₁ t y, η₂ t y⟫) = J at *
  generalize pathMean e (unitMode he u v κ f σ d foot η ρ) ^ 2 = n at *
  generalize ∫ z, ‖a z‖ ^ 2 = α at *
  generalize ∫ z, ‖b z‖ ^ 2 = β at *
  generalize ∫ z, ‖c z‖ ^ 2 = γ at *
  have h11 : √S₁ * √S₂ ≤ |K| * (β + γ) := by
    have h12 := two_mul_le_add_sq √S₁ √S₂
    rw [Real.sq_sqrt i1, Real.sq_sqrt i2] at h12
    have h13 : 0 ≤ |K| * (β + γ) := by positivity
    linarith
  have h12 := mul_le_mul_of_nonneg_left h11 (by positivity : 0 ≤ C₂ / q / ρ)
  have h13 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ C₁ / ρ)
  have h14 : J - C₂ / q / ρ * (√S₁ * √S₂) ≤ q⁻¹ * I := by
    have h15 := mul_le_mul_of_nonneg_left (by linarith : q * J - C₂ / ρ * (√S₁ * √S₂) ≤ I)
      (inv_pos.2 hc).le
    rw [mul_sub, inv_mul_cancel_left₀ hc.ne'] at h15
    refine le_of_eq_of_le ?_ h15
    ring
  have h17 : (C₁ + C₂ / q) * |K| / ρ * (α + β + γ) = C₁ / ρ * (|K| * α) +
      C₂ / q / ρ * (|K| * (β + γ)) + (C₁ / ρ * (|K| * (β + γ)) + C₂ / q / ρ * (|K| * α)) := by ring
  have h18 : 0 ≤ C₁ / ρ * (|K| * (β + γ)) + C₂ / q / ρ * (|K| * α) := by positivity
  linarith

include hσ in
/-- **The linearised equations** of the vortices and of the curve: the product of the formal adjoint
of the first ones with the variation for a function `a` on the strip is the product with the one of
the second type for the value of the linearised equation of the curve. -/
theorem exists_abs_integral_sub_le (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀)
    (hμm : ∀ t y, m₀ ≤ μ t y) (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2)
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω)
    (hW : ∀ i t y, σ t y = 0 → π (t, y) ∈ W i → 5 ≤ w t y)
    (hD : ∀ a : ℂ → EuclideanSpace ℂ (Fin g), (∀ i, IsPlaneTest (W i) fun z => a z i) →
      ∀ i, IsPlaneTest (W i) fun z => planeOperator A A' C a z i) :
    ∃ M : ℝ, 0 < M ∧ ∀ α > 0, M * α ≤ 1 → ∃ C₁ ρ₀ : ℝ, ∀ (ρ : ℝ) (A₀ φ : ℝ → Y → ℍ[ℝ])
      (V : ℝ → Y → SpinorPair) (a : ℂ → EuclideanSpace ℂ (Fin g)), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A₀ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω,
        ‖A₀ p.1 p.2 - (vortexForm he u v f ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ α ∧
          ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ α) → IsTestField univ V →
      (∀ i, IsPlaneTest (W i) fun z => a z i) →
        |(∫ p : ℝ × Y, ⟪pathHessian he u (-1) A₀ φ V p.1 p.2,
              stripMode he u v κ f σ d foot π L ρ a p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
            ∫ p : ℝ × Y, ⟪V p.1 p.2,
              stripComode he u κ f σ d foot π L' ρ (planeOperator A A' C a) p.1 p.2⟫
                ∂(volume.prod (frameVolume e))| ≤
          (M * α + C₁ / ρ) * (pathMean e V + pathMean e (pathHessian he u (-1) A₀ φ V)) *
            √(∫ z, (‖a z‖ ^ 2 + ‖planeOperator A A' C a z‖ ^ 2)) := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  obtain ⟨M, hM, h1⟩ := hS.exists_abs_integral_unitMode_sub_le hσ hf hκ hμ hm hμm hμσ hw hwΩ
  obtain ⟨k, hk, hk1, hKk⟩ : ∃ k : ℝ, 0 < k ∧ 1 ≤ k ∧ K ≤ k ^ 2 :=
    ⟨1 + |K|, by positivity, by linarith [abs_nonneg K], by nlinarith [abs_nonneg K, le_abs_self K]⟩
  refine ⟨M * k, by positivity, fun α hα hαM => ?_⟩
  have hMα : M * α ≤ 1 := by
    refine le_trans ?_ hαM
    rw [mul_right_comm]
    exact le_mul_of_one_le_right (by positivity) hk1
  obtain ⟨C₁, ρ₀, h2⟩ := h1 α hα hMα
  refine ⟨|C₁| * k, max 1 ρ₀, fun ρ A₀ φ V a hρ hA hφ hAφ hV ha => ?_⟩
  obtain ⟨hρ1, hρ₀⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨η, x, g1, g2, g3, g4, g5, g6⟩ := h.exists_normal hS hΩ κ f ha
  obtain ⟨x', k1, k2, k3, k4, k5⟩ := h.exists_conormal' hS hΩ κ f (hD a ha)
  have h3 := h2 ρ A₀ φ η x V hρ₀ hA hφ hAφ hV g1 g3 (fun t y h0 hη => ?_) g4 fun t y h0 =>
    (g5 t y h0).2.2
  · have hx : spread σ d foot x = spread σ d foot x' :=
      hS.isRetraction.spread_congr fun t y h0 => by rw [(g5 t y h0).2.1, k4 t y h0]
    have hint {b : ℂ → EuclideanSpace ℂ (Fin g)} (hb : ∀ i, IsPlaneTest (W i) fun z => b z i) :
        Integrable fun z => ‖b z‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      exact integrable_finsetSum _ fun i _ => integrable_norm_sq (hb i).1.continuous (hb i).2
    have hle {b : ℂ → EuclideanSpace ℂ (Fin g)} {φ : ℝ → Y → ℍ[ℝ]}
        (h4 : curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) ≤ K * ∫ z, ‖b z‖ ^ 2) :
        curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) ≤ k ^ 2 * ∫ z, ‖b z‖ ^ 2 :=
      h4.trans (mul_le_mul_of_nonneg_right hKk (integral_nonneg fun z => sq_nonneg _))
    have h4 : curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2 + ‖x t y‖ ^ 2) ≤
        k ^ 2 * ∫ z, (‖a z‖ ^ 2 + ‖planeOperator A A' C a z‖ ^ 2) := by
      rw [integral_add (hint ha) (hint (hD a ha)), mul_add, curveIntegral_add hn hn1 hS.contMDiff
        hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
        hS.exists_norm_le (isCurveFunction_norm_sq hS.isRetraction g1 g2)
        (isCurveFunction_norm_sq hS.isRetraction g4 (hx ▸ k2)) 1 1 fun t y _ => by ring,
        one_mul, one_mul]
      exact add_le_add (hle (h.curveIntegral_le η g1.1.continuous a ha (.inl fun t y h0 =>
        (g5 t y h0).1))) (hle (h.curveIntegral_le x g4.1.continuous _ (hD a ha) (.inr fun t y h0 =>
          (g5 t y h0).2.1)))
    have h5 := Real.sqrt_le_sqrt h4
    rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le] at h5
    have h6 : 0 ≤ pathMean e V + pathMean e (pathHessian he u (-1) A₀ φ V) :=
      add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
    rw [(g6 ρ).1, (g6 ρ).2]
    refine h3.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_right
      (div_le_div_of_nonneg_right (le_abs_self C₁) hρ0.le) _) h6) h5 (Real.sqrt_nonneg _)
        (by positivity)).trans_eq (by ring))
  · have h4 : a (π (t, y)) ≠ 0 := fun h0' => hη (by rw [(g5 t y h0).1, h0', map_zero])
    obtain ⟨i, hi⟩ : ∃ i, a (π (t, y)) i ≠ 0 := not_forall.1 fun h0 => h4 (PiLp.ext h0)
    exact hW i t y h0 ((ha i).tsupport_subset (subset_tsupport _ hi))

end IsStripLift

end SeibergWitten.VortexSurface
