/-
Larger bounds for a wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableParts
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSizes

/-!
# Larger bounds for a wide strip

What we know of a holomorphic curve with a wide strip, and of exact solutions near it, stays true
if the bounds of the strip become larger.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.mono`: the curve.
* `SeibergWitten.VortexSurface.WideCurve.HasLine.mono`: the solutions near it.
-/

open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

/-- Slow walls, with larger constants. -/
private theorem isSlowWall_mono {K K' κ κ' r α β : ℝ} {B : Set ℝ} {m m' c c' : ℝ × ℝ →ᵇ ℝ}
    (h : IsSlowWall K κ r α β B m m' c c') (hr : 0 < r) (hK0 : 0 ≤ K) (hK : K ≤ K') (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ κ') : IsSlowWall K' κ' r α β B m m' c c' := by
  have h1 (s : ℝ) : B.indicator (fun _ => K / r) s ≤ B.indicator (fun _ => K' / r) s :=
    indicator_le_indicator (by gcongr)
  have h2 (s : ℝ) : 0 ≤ B.indicator (fun _ => K / r) s :=
    indicator_nonneg (fun _ _ => by positivity) s
  refine { h with isThinWall := fun t => ?_, rate := fun hs t => (h.rate hs t).trans ?_ }
  · have h3 := h.isThinWall t
    exact
      { h3 with
        volume_le := h3.volume_le.trans (ENNReal.ofReal_le_ofReal (by gcongr))
        left := fun hs => (neg_le_neg (h1 _)).trans (h3.left hs)
        right := fun hs => (h3.right hs).trans (h1 _)
        shear := fun hs => (h3.shear hs).trans (h1 _) }
  · gcongr
    · exact add_nonneg (abs_nonneg _) (h2 _)
    · exact hκ0.trans hκ

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g n : ℕ}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {K K' κ κ' A A' r ℓ α β h : ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g}

/-- **A wide strip with larger constants.** -/
theorem IsWide.mono (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r) (hK0 : 0 < K)
    (hK : K ≤ K') (hκ0 : 0 ≤ κ) (hκ : κ ≤ κ') (hA : A ≤ A') :
    X.IsWide he u K' κ' A' r ℓ α β h p q q' := by
  have h1 := hX.isWideLift
  refine
    { hX with
      isWideLift :=
        { h1 with
          integral_le := fun ha hac h => ?_
          curveIntegral_value_le := fun ha hac h => (h1.curveIntegral_value_le ha hac h).trans ?_
          curveIntegral_edge_le := fun ha hac h h0 =>
            (h1.curveIntegral_edge_le ha hac h h0).trans ?_
          norm_layer_le := fun h j b => ?_ }
      exists_isSlowWall := ?_
      norm_le := hX.norm_le.trans hA }
  · have h2 := h1.integral_le ha hac h
    have h3 := (mul_nonneg_iff_of_pos_left hK0).1 ((integral_nonneg fun _ => sq_nonneg _).trans h2)
    exact h2.trans (by gcongr)
  · gcongr
  · gcongr
  · obtain ⟨h2, h3, h4⟩ := h1.norm_layer_le h j b
    exact ⟨h2, h3.trans (by gcongr), h4⟩
  · obtain ⟨D, m', c', h2⟩ := hX.exists_isSlowWall
    exact ⟨D, m', c', fun j => ⟨isSlowWall_mono (h2 j).1 hr hK0.le hK hκ0 hκ, (h2 j).2⟩⟩

/-- The bound of variations near the ends of a wide strip may be larger. -/
theorem HasEndBound.mono {κ₀ : ℝ} {f : ℂ → ℝ} {C C' : ℝ} {b : ℝ → Y → ℝ}
    {G : Fin n → ℝ → ℝ → Y → SpinorPair}
    {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}
    (hX : X.HasEndBound he u κ₀ f C r p q' b G Start) (hr : 0 < r) (hC0 : 0 ≤ C) (hC : C ≤ C') :
    X.HasEndBound he u κ₀ f C' r p q' b G Start := by
  refine { hX with exists_pathMean_le := fun hε => ?_ }
  obtain ⟨δ, ρ₀, hδ, h1⟩ := hX.exists_pathMean_le hε
  refine ⟨δ, ρ₀, hδ, fun ρ A φ hρ h V v hV => ?_⟩
  obtain ⟨c, hc, hcs, hc0, hc1, h2⟩ := h1 ρ A φ hρ h V v hV
  have h3 := pathMean_nonneg (e := e) (borderedHessian he u A φ (fun i => G i ρ) V v)
  rcases le_total 0 (r * pathMean e (borderedHessian he u A φ (fun i => G i ρ) V v) +
    ∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ₀ f ρ c p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    with h4 | h4
  · exact ⟨c, hc, hcs, hc0, hc1, h2.trans (by gcongr)⟩
  · refine ⟨0, contDiff_const, .zero, by simp, by simp, h2.trans ?_⟩
    have h5 (t : ℝ) (y : Y) : X.comode he u κ₀ f ρ 0 t y = 0 := by
      simp [comode, unitComode, VortexSurface.comode, spread, modeValue]
    simp only [h5, inner_zero_right, integral_zero, add_zero]
    have h6 := mul_nonpos_of_nonneg_of_nonpos hC0 h4
    have h7 : 0 ≤ C' * (r * pathMean e (borderedHessian he u A φ (fun i => G i ρ) V v)) := by
      have := hC0.trans hC
      positivity
    linarith

variable [T2Space Y] [CompactSpace Y]

/-- The bound of functions on an inner part of the curve may be larger. -/
theorem IsInner.mono {E : Fin g → Set ℂ} {θ : ℝ → Y → ℝ} {C C' : ℝ} (hθ : X.IsInner he u C E θ)
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hC : C ≤ C') : X.IsInner he u C' E θ := by
  refine { hθ with exists_function := fun {x} hx hc h0 => ?_ }
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := hθ.exists_function hx hc h0
  refine ⟨c, h1, h2, h3, h4, h5.trans (mul_le_mul_of_nonneg_right hC ?_)⟩
  have hS := hX.isCurveSetting
  refine hx.isCompactPath.curveIntegral_norm_sq_nonneg (Z := {p | 3 ≤ X.w p.1 p.2})
    (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le (isClosed_le continuous_const hX.weight.1.continuous)
    (fun p hp => hX.mem_of_weight_pos _ _ (zero_lt_three.trans_le hp)) fun t y _ h6 => ?_
  exact hθ.le_weight fun h7 => h6 (h0 t y h7)

/-- **Exact solutions near a curve**, with larger bounds of its wide strip. -/
theorem HasLine.mono {m : ℕ} {Z : StripSize g} {B : StripBounds} {f : ℂ → ℝ} {θ : ℝ → Y → ℝ}
    {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
    {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y}
    (h : X.HasLine he u Z f θ G W A φ z) (hK : Z.K ≤ B.K) (hκ : Z.κ ≤ B.κ) (hA : Z.A ≤ B.A)
    (hℓ : B.ℓ = Z.ℓ) (hinner : Z.inner ≤ B.inner) (hends : Z.ends ≤ B.ends) :
    X.HasLine he u { Z with toStripBounds := B } f θ G W A φ z where
  isWide := hℓ ▸ h.isWide.mono Z.r_pos Z.K_pos hK Z.κ_pos.le hκ hA
  isInner := hℓ ▸ h.isInner.mono h.isWide hinner
  exists_clock := by
    obtain ⟨k, hk, w, hw, hT, h1⟩ := h.exists_clock
    exact ⟨k, hk, w, hw.trans hA, hT, fun x => (h1 x).trans (by gcongr)⟩
  exists_start := by
    obtain ⟨Z₀, b, Start, C, h1, h2, h3, h4⟩ := h.exists_start
    exact ⟨Z₀, b, Start, C, h1, h2.mono Z.r_pos Z.ends_nonneg hends, h3, h4⟩
  exists_near := h.exists_near

end SeibergWitten.VortexSurface.WideCurve
