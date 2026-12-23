/-
Modes of functions on a wide strip as bounded operators.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.StripOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCuts
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModes

/-!
# Modes of functions on a wide strip as operators

The modes of both types of the functions on a wide strip are bounded operators on the square
integrable functions, if the functions are cut off behind the edges and near the points of the strip
that are left out.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_modeMaps`: both types, with a cut-off.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_comodeMap`: the second type, for functions
  with supports in the parts of the strip.
-/

open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.VortexLine Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {K κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g}

/-- **The modes as bounded operators on paths**, for functions that are cut off. The operator of the
second type is known at all functions that are continuous after the cut. -/
theorem IsWide.exists_modeMaps (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r)
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}
    (hη : ∀ j, ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η j s = 0) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧
    ∀ {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → H}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∃ F F' : SquarePaths (IntervalFunctions g α β) →L[ℝ] H,
        (∀ x, ‖F x‖ ≤ C * ‖x‖ ∧ ‖F' x‖ ≤ C * ‖x‖) ∧
        (∀ a x, IsStripTest α β a → IsPlanePath a x →
          F x = ι (X.mode he u κ₀ f ρ (cutStrip η τ a))) ∧
        ∀ b x V, IsPlanePath b x → Continuous (cutStrip η τ b) →
          HasCompactSupport (cutStrip η τ b) → IsTestField univ V →
            ⟪ι V, F' x⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ₀ f ρ (cutStrip η τ b) p.1 p.2⟫
              ∂(volume.prod (frameVolume e)) := by
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  have hηs (j : Fin g) (s : ℝ) (hs : s ∉ Icc α β) : η j s = 0 := (hη j).2.2 s fun h1 =>
    hs ⟨by linarith [(hX.hasBarriers.left j).1, h1.1],
      by linarith [(hX.hasBarriers.right j).2.2.2, h1.2]⟩
  obtain ⟨ρ₀, h⟩ := hX.isCurveSetting.exists_stripOperators hX.isTransverseSection hL hf hκ₀
    hX.weight hX.mem_of_weight_pos (fun j t y h0 hj => hX.le_weight t y h0 j hj)
    (fun j => (hη j).1) (fun j => (hη j).2.1) hηs hτ hτ1
    (tsupport_cutoff_subset hr (fun j => (hη j).2.2) hτZ)
  refine ⟨√(2 * |K'|), ρ₀, Real.sqrt_nonneg _, fun hρ hι => ?_⟩
  obtain ⟨N, N', hN, hNa, hNb⟩ := h _ hρ hι
  have h1 {x y : ℝ} (hy : 0 ≤ y) (hxy : x ^ 2 ≤ 2 * |K'| * y ^ 2) : x ≤ √(2 * |K'|) * y := by
    refine le_of_sq_le_sq (hxy.trans_eq ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact ⟨N, N', fun x => ⟨h1 (norm_nonneg x) (hN x).1, h1 (norm_nonneg x) (hN x).2⟩,
    fun a x ha hx => (hNa a x ha hx).1, fun b x V hx hb hbc hV => (hNb b x V hx hb hbc hV).2⟩

/-- **The modes of the second type as a bounded operator on paths.** The products of the values with
fields are known for all continuous functions whose components have supports in the parts of the
strip. -/
theorem IsWide.exists_comodeMap (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) : ∃ ρ₀ : ℝ,
    ∀ {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → H}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∃ T : SquarePaths (IntervalFunctions g α β) →L[ℝ] H, (∀ x, ‖T x‖ ≤ √(2 * K) * ‖x‖) ∧
        (∀ (a : ℂ → EuclideanSpace ℂ (Fin g)) x,
          (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) → IsPlanePath a x →
            T x = ι (X.comode he u κ₀ f ρ a)) ∧
        ∀ (c : ℂ → EuclideanSpace ℂ (Fin g)) x V, Continuous c → HasCompactSupport c →
          (∀ j, tsupport (fun z => c z j) ⊆ stripPart r X.Z q' j) → IsPlanePath c x →
            IsTestField univ V → ⟪ι V, T x⟫ =
              ∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ₀ f ρ c p.1 p.2⟫
                ∂(volume.prod (frameVolume e)) := by
  obtain ⟨ρ₀, h1⟩ := hX.exists_pathMean_comode_le hf hκ₀
  refine ⟨ρ₀, fun {ρ} {H} _ _ _ {ι} hρ hι => ?_⟩
  have := isFiniteMeasure_frameVolume he
  choose T T' hT using fun x : ℝ × Y =>
    exists_linearMap_modes he u X.v κ₀ f X.σ X.d X.foot ρ x.1 x.2
  have hM (a : ℂ → EuclideanSpace ℂ (Fin g)) (x : ℝ × Y) : X.comode he u κ₀ f ρ a x.1 x.2 =
      (T' x ∘ₗ (tubeCutoff X.σ X.d x.1 x.2 • (X.L' (X.foot x)).toLinearMap))
        (a (X.π (X.foot x))) := (hT x _).2
  have hK : 2 * K ≤ √(2 * K) ^ 2 := (le_total 0 (2 * K)).elim (fun h => (Real.sq_sqrt h).ge)
    fun h => h.trans (sq_nonneg _)
  have hW (j : Fin g) : stripPart r X.Z q' j ⊆ {z | z.re ∈ Icc α β} := fun z hz =>
    ⟨(hX.hasBarriers.left j).1.trans hz.2.1.le, hz.2.2.le.trans (hX.hasBarriers.right j).2.2.2⟩
  obtain ⟨N, hN, hNc⟩ := exists_fieldMap (μ := volume.prod (frameVolume e))
    (T := fun x => T' x ∘ₗ (tubeCutoff X.σ X.d x.1 x.2 • (X.L' (X.foot x)).toLinearMap))
    (p := fun x => X.π (X.foot x)) hW (Real.sqrt_nonneg (2 * K)) fun a ha => by
      obtain ⟨h2, h3⟩ := h1 ρ a hρ ha
      rw [pathMean_sq] at h3
      simp only [← hM]
      exact ⟨h2.1.continuous.memLp_of_hasCompactSupport h2.2.1,
        h3.trans (mul_le_mul_of_nonneg_right hK (integral_nonneg fun _ => sq_nonneg _))⟩
  obtain ⟨J, hJ, hJV⟩ := exists_fieldOperator he hι
  refine ⟨J ∘L N, fun x => (hJ _).trans (hN x), fun a x ha hx => ?_,
    fun c x V hc hcc hcW hx hV => ?_⟩
  · have h4 := hNc a x (contDiff_of_isPlaneTest ha).continuous (hasCompactSupport_of_isPlaneTest ha)
      (fun j => (ha j).tsupport_subset) hx
    simp only [← hM] at h4
    exact (hJV _ _ (h1 ρ a hρ ha).1).1 h4
  refine (hJV V (N x) hV).2.trans (integral_congr_ae ?_)
  filter_upwards [hNc c x hc hcc hcW hx] with x h5
  rw [h5, ← hM]

end SeibergWitten.VortexSurface.WideCurve
