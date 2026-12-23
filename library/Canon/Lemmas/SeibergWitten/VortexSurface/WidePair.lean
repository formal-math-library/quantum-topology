/-
Holomorphic curves with wide strips give coupled equations.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PageCutoffs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LayerEdges
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StripCutoffs
import Canon.Lemmas.SeibergWitten.VortexSurface.WideEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.WideRest

/-!
# Coupled equations of wide curves

The linearised Seiberg-Witten equations near a holomorphic curve are coupled to the equation for
functions on the wide strip of the curve. We choose the constants so that the conditions of
`IsCoupledPair` hold. The errors may be as small as one likes, if the layers off `[0, 1] × ℝ` are
thin and have high barriers.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.exists_isCoupledPair`
-/

open Complex ContinuousLinearMap FloerAnalysis Manifold MeasureTheory
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

/-- **The coupled equations of wide curves.** The maps `F` and `F'` are the modes of functions that
are cut off by `η₂` and `τ₂`, and `χ` cuts off functions by `η` and `τ`. On `[0, 1] × ℝ` the
equation for functions, with the clock `θ`, can be solved with the bound `A`. -/
theorem exists_isCoupledPair (g : ℕ) {K κ A ℓ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hℓ : 0 < ℓ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ B, 0 ≤ B ∧ ∀ ε₁ > 0, ∀ ε₀ > 0, ∀ ε > 0, ∃ L₀ h₀ r₀ : ℝ, 0 < L₀ ∧
      0 < r₀ ∧
    -- the points near which functions are cut off
    ∀ Z : Set ℂ, Z.Finite → (∀ z ∈ Z, z.re ∈ Ioo (0 : ℝ) 1) → ∃ δ > 0, ∀ τ : ℂ → ℝ,
      IsPointCutoff δ Z τ → ∃ t > 0,
    -- the curve, with small holes at these points
    ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {r α β h κ₀ K₂ : ℝ} {f : ℂ → ℝ}
      {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {η : Fin g → ℝ → ℝ}
      {θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] E} {n : ℕ} {Z₀ : Set (ℝ × Y)}
      {G : Fin n → ℝ → ℝ → Y → SpinorPair}
      {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}, 0 < r → r ≤ r₀ →
      α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) → IsProfile κ₀ f → 0 < κ₀ → h₀ ≤ h →
      X.IsWide he u K κ A r ℓ α β h p q q' → X.Z ⊆ Metric.thickening t Z → ‖θ‖ ≤ A →
      (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 X.S) θ).IsInvertible →
      (∀ x, ‖x‖ ≤
        A * ‖clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 X.S) θ x‖) →
      IsEdgeCutoff p q η → X.IsStartClass he u κ₀ f K₂ r q q' Z₀ G Start →
      ∃ (η₂ : Fin g → ℝ → ℝ) (τ₂ : ℂ → ℝ) (C δ' ρ₀ : ℝ), 0 < δ' ∧ X.IsWideCutoff r q' η₂ τ₂ ∧
        (∀ z, τ z ≠ 0 → τ₂ z = 1) ∧
        (∀ x y, (x, y) ∈ wideGraph α β X.S X.m X.c → ∃ b, (x, y, b) ∈ X.restGraph α β p) ∧
    ∀ {ρ : ℝ} {A' φ : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → H}, ρ₀ ≤ ρ → Start δ' ρ A' φ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∃ (F F' : SquarePaths (IntervalFunctions g α β) →L[ℝ] H)
        (χ P Q : SquarePaths (IntervalFunctions g α β) →L[ℝ]
          SquarePaths (IntervalFunctions g α β)),
        IsCoupledPair (√K) B ε₁ ((1 + n) * (|K₂| + 1)) ε₀ ε C
          (borderedGraph he u A' φ (fun i => G i ρ) ι) (X.restGraph α β p) F F' χ P Q ∧
        ∀ a x, IsStripTest α β a → IsPlanePath a x →
          (F x = ι (X.mode he u κ₀ f ρ (cutStrip η₂ τ₂ a)) ∧
            F' x = ι (X.comode he u κ₀ f ρ (cutStrip η₂ τ₂ a))) ∧
          F (χ x) = ι (X.mode he u κ₀ f ρ (cutStrip η τ a)) ∧
            F' (χ x) = ι (X.comode he u κ₀ f ρ (cutStrip η τ a)) := by
  obtain ⟨B, hB, L₁, hL₁, h1⟩ := exists_norm_rest_le g hK hκ hA
  refine ⟨B, hB, fun ε₁ hε₁ ε₀ hε₀ ε hε => ?_⟩
  obtain ⟨ε₂, hε₂, hεs⟩ : ∃ ε₂ > 0, 50 * (1 + √K + B) * ε₂ ≤ min (min ε ε₀) (min ε₁ 1) := by
    have h2 : 0 < 50 * (1 + √K + B) := by positivity
    refine ⟨min (min ε ε₀) (min ε₁ 1) / (50 * (1 + √K + B)), by positivity, ?_⟩
    rw [mul_div_cancel₀ _ h2.ne']
  obtain ⟨L₂, hL₂, h2⟩ := exists_integral_sub_cutStrip_le g hK hκ hA
    (show 0 < (ε₁ / 2) ^ 2 by positivity)
  obtain ⟨L₃, hL₃, h3⟩ := exists_cutoffs_wideOperator g (A := A) hK hκ
  obtain ⟨h₀, r₀, hr₀, h3⟩ := h3 (ε₂ ^ 2) (by positivity)
  obtain ⟨L₄, hL₄, h4⟩ := exists_isStripTest_edge g hK hκ A E hε₂ hℓ
  refine ⟨min (min L₁ L₂) (min L₃ L₄), h₀, r₀, by positivity, hr₀, fun Z hZ hZ1 => ?_⟩
  obtain ⟨δ₁, hδ₁, h2⟩ := h2 Z hZ hZ1
  obtain ⟨δ₂, hδ₂, h5⟩ := hZ.isCompact.exists_thickening_subset_open
    (isOpen_Ioo.preimage continuous_re) hZ1
  refine ⟨min δ₁ δ₂, by positivity, fun τ hτ => ?_⟩
  have hτ0 (z : ℂ) (hz : z.re ∉ Ioo 0 1) : τ z = 1 :=
    hτ.eq_one fun h6 => hz (h5 (Metric.thickening_mono (min_le_right _ _) _ h6))
  have hτ1 : IsPointCutoff δ₁ Z τ := ⟨hτ.contDiff, hτ.mem_Icc, hτ.eventually_eq_zero, fun hz =>
    hτ.eq_one fun h6 => hz (Metric.thickening_mono (min_le_left _ _) _ h6)⟩
  obtain ⟨τ₂, ⟨t1, t2, t3, t4, t5⟩, h3⟩ := h3 hZ hZ1 hτ (ε₂ ^ 2) (by positivity)
  obtain ⟨t, ht, h6⟩ := hZ.isCompact.exists_thickening_subset_open
    (isOpen_setOfPred_eventually_nhds (p := fun z => τ₂ z = 0)) t3
  refine ⟨min t δ₂, by positivity, ?_⟩
  intro Y _ _ _ _ _ _ _ e he u r α β h κ₀ K₂ f p q q' X η θ n Z₀ G Start hr hrr hα hβ hf hκ₀ hh hX
    hXZ hθ hinv hbd hη hS
  have hL {L : ℝ} (hL : min (min L₁ L₂) (min L₃ L₄) ≤ L) : α ∈ Icc (-L) 0 ∧ β ∈ Icc 1 (1 + L) :=
    ⟨⟨(neg_le_neg hL).trans hα.1, hα.2⟩, hβ.1, hβ.2.trans (by linarith)⟩
  have l1 := hL ((min_le_left _ _).trans (min_le_left _ _))
  have l2 := hL ((min_le_left _ _).trans (min_le_right _ _))
  have l3 := hL ((min_le_right _ _).trans (min_le_left _ _))
  have l4 := hL ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D, m', c', hw⟩ := hX.exists_isSlowWall
  have hb := hX.hasBarriers
  obtain ⟨η₂, C, e1, hcut⟩ := h3 hr hrr l3.1 l3.2 (fun j => (hw j).1) (fun j => (hw j).2) hX.norm_le
    { hb with
      exists_left := fun j => (hb.exists_left j).imp fun w hw =>
        ⟨hw.1, hw.2.1, hh.trans hw.2.2.1, hw.2.2.2⟩
      exists_right := fun j => (hb.exists_right j).imp fun w hw =>
        ⟨hw.1, hw.2.1, hh.trans hw.2.2.1, hw.2.2.2⟩ }
  have hη₂ : X.IsWideCutoff r q' η₂ τ₂ :=
    { edge := e1
      contDiff := t1
      mem_Icc := t2
      eq_one := fun {z} hz => t5 z hz
      disjoint := disjoint_right.2 fun z hz => notMem_tsupport_iff_eventuallyEq.2
        (h6 (Metric.thickening_mono (min_le_left _ _) _ (hXZ hz))) }
  have hrest (a : ℂ → EuclideanSpace ℂ (Fin g)) (x y : SquarePaths (IntervalFunctions g α β))
      (ha : IsStripTest α β a) (hx : IsPlanePath a x)
      (hy : IsPlanePath (wideOperator X.S X.m X.c a) y) :=
    h1 hr l1.1 l1.2 hX
      (fun z hz => h5 (Metric.thickening_mono (min_le_right _ _) _ (hXZ hz))) ha hx hy
  obtain ⟨C', δ', ρ₀, hδ', h7⟩ := hX.exists_isCoupledPair hK hr hf hκ₀ hS hη hτ.contDiff hτ.mem_Icc
    hτ0 hη₂ t4 hB hε hε₀.le hε₁ hε₂ hεs hcut
    (fun a ha => h2 hr l2.1 l2.2 (fun j => (hw j).1) hX.norm_le
      (fun j => ⟨(hb.left j).2.2.2, (hb.right j).1⟩) hη hτ1 ha)
    hrest (h4 hr l4.1 l4.2 (fun j => (hw j).1) hθ hX.norm_le hinv hbd)
  refine ⟨η₂, τ₂, C', δ', ρ₀, hδ', hη₂, t4, fun x y ⟨a, ha, hx, hy⟩ => ?_,
    fun hρ hSt hι => h7 hρ hSt hι⟩
  obtain ⟨b, hb, -⟩ := hrest a x y ha hx hy
  exact ⟨b, a, ha, hx, hy, hb⟩

end SeibergWitten.VortexSurface.WideCurve
