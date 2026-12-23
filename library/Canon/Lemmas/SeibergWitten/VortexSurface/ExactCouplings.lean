/-
Operators that are the modes of functions on a wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.StripOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCuts

/-!
# Exact couplings

The functions on the wide strip of a holomorphic curve are coupled to fields along the curve by
their modes of both types. For narrow vortices these couplings are bounded operators between paths.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_couplings`
-/

open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {K κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p p₁ q q' : Fin g → Bool → ℝ} {X : WideCurve Y g}

/-- The barriers of a wide strip may be lower. -/
theorem IsWide.of_le {h' : ℝ} (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hh : h' ≤ h) :
    X.IsWide he u K κ A r ℓ α β h' p q q' :=
  { hX with
    hasBarriers := { hX.hasBarriers with
      exists_left := fun j => (hX.hasBarriers.exists_left j).imp fun _ h =>
        ⟨h.1, h.2.1, hh.trans h.2.2.1, h.2.2.2⟩
      exists_right := fun j => (hX.hasBarriers.exists_right j).imp fun _ h =>
        ⟨h.1, h.2.1, hh.trans h.2.2.1, h.2.2.2⟩ } }

/-- **There are exact couplings**: operators that are the modes of both types of functions on the
strip that are cut off. The operator of the second type is known at all functions that are
continuous after the cut. The bound does not depend on the scale. -/
theorem IsWide.exists_couplings [T2Space Y] [CompactSpace Y]
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r) (hf : IsProfile κ₀ f)
    (hκ₀ : 0 < κ₀) {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} (hη : IsEdgeCutoff p₁ q η)
    (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ {ρ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → H}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∃ N N' : SquarePaths (IntervalFunctions g α β) →L[ℝ] H, ‖N‖ ≤ C ∧ ‖N'‖ ≤ C ∧
        (∀ a x, IsStripTest α β a → IsPlanePath a x →
          N x = ι (X.mode he u κ₀ f ρ (cutStrip η τ a)) ∧
            N' x = ι (X.comode he u κ₀ f ρ (cutStrip η τ a))) ∧
        ∀ b x V, IsPlanePath b x → Continuous (cutStrip η τ b) →
          HasCompactSupport (cutStrip η τ b) → IsTestField univ V →
            ⟪ι V, N' x⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ₀ f ρ (cutStrip η τ b) p.1 p.2⟫
              ∂(volume.prod (frameVolume e)) := by
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  have hη0 (j : Fin g) (s : ℝ) (hs : s ∉ Icc (q' j false - r / 2) (q' j true + r / 2)) :
      η j s = 0 := hη.eq_zero fun h1 => hs
    ⟨by linarith [(hX.hasBarriers.left j).2.1, h1.1],
      by linarith [(hX.hasBarriers.right j).2.2.1, h1.2]⟩
  have hηs (j : Fin g) (s : ℝ) (hs : s ∉ Icc α β) : η j s = 0 := hη0 j s fun h1 =>
    hs ⟨by linarith [(hX.hasBarriers.left j).1, h1.1],
      by linarith [(hX.hasBarriers.right j).2.2.2, h1.2]⟩
  obtain ⟨ρ₀, h⟩ := hX.isCurveSetting.exists_stripOperators hX.isTransverseSection hL hf hκ₀
    hX.weight hX.mem_of_weight_pos (fun j t y h0 hj => hX.le_weight t y h0 j hj)
    hη.contDiff hη.mem_Icc hηs hτ hτ1 (tsupport_cutoff_subset hr hη0 hτZ)
  refine ⟨√(2 * |K'|), ρ₀, Real.sqrt_nonneg _, fun hρ hι => ?_⟩
  obtain ⟨N, N', hN, hNa, hNb⟩ := h _ hρ hι
  have h1 {x y : ℝ} (hy : 0 ≤ y) (hxy : x ^ 2 ≤ 2 * |K'| * y ^ 2) : x ≤ √(2 * |K'|) * y := by
    refine le_of_sq_le_sq (hxy.trans_eq ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact ⟨N, N', N.opNorm_le_bound (Real.sqrt_nonneg _) fun x => h1 (norm_nonneg x) (hN x).1,
    N'.opNorm_le_bound (Real.sqrt_nonneg _) fun x => h1 (norm_nonneg x) (hN x).2, hNa,
    fun b x V hx hb hbc hV => (hNb b x V hx hb hbc hV).2⟩

end SeibergWitten.VortexSurface.WideCurve
