/-
A holomorphic curve coupled with its wide strip, for bounded factors.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.DenseTests
import Canon.Lemmas.SeibergWitten.VortexSurface.WidePair

/-!
# A wide curve coupled with its strip

The linearised Seiberg-Witten equations near a holomorphic curve and the equation for functions on
its wide strip are coupled by a factor `k`. They are bounded below, uniformly for all `k` with
`0 < k ≤ M`.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.exists_norm_le_coupled`
-/

open Complex ContinuousLinearMap FloerAnalysis Manifold MeasureTheory
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

universe v w

/-- **A wide curve coupled with its strip is bounded below**, also if small terms `e₀`, `e₁` and
`e₂` are added. The bounds do not depend on the factor `k` of the coupling, if it is at most `M`. -/
theorem exists_norm_le_coupled (g n : ℕ) {K κ A ℓ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hℓ : 0 < ℓ) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (K₂ : ℝ) {M : ℝ} (hM : 0 < M) : ∃ L₀ h₀ r₀ : ℝ, 0 < L₀ ∧ 0 < r₀ ∧
    -- the points near which functions are cut off
    ∀ Z : Set ℂ, Z.Finite → (∀ z ∈ Z, z.re ∈ Ioo (0 : ℝ) 1) → ∃ δ > 0, ∀ τ : ℂ → ℝ,
      IsPointCutoff δ Z τ → ∃ t > 0,
    -- the curve, with small holes at these points
    ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {r α β h κ₀ : ℝ} {f : ℂ → ℝ}
      {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {η : Fin g → ℝ → ℝ}
      {θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] F} {Z₀ : Set (ℝ × Y)}
      {G : Fin n → ℝ → ℝ → Y → SpinorPair}
      {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}, 0 < r → r ≤ r₀ →
      α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) → IsProfile κ₀ f → 0 < κ₀ → h₀ ≤ h →
      X.IsWide he u K κ A r ℓ α β h p q q' → X.Z ⊆ Metric.thickening t Z → ‖θ‖ ≤ A →
      (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 X.S) θ).IsInvertible →
      (∀ x, ‖x‖ ≤
        A * ‖clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 X.S) θ x‖) →
      IsEdgeCutoff p q η → X.IsStartClass he u κ₀ f K₂ r q q' Z₀ G Start → ∃ ε C ρ₀ : ℝ, 0 < ε ∧
    -- the solutions and the scale
    ∀ {ρ k : ℝ} {B φ : ℝ → Y → ℍ[ℝ]} {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {E : (ℝ → Y → SpinorPair) → H}
      {N N' : SquarePaths (IntervalFunctions g α β) →L[ℝ] H}, ρ₀ ≤ ρ → 0 < k → k ≤ M →
      Start ε ρ B φ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪E V, E W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ a x, IsStripTest α β a → IsPlanePath a x →
        N x = E (X.mode he u κ₀ f ρ (cutStrip η τ a)) ∧
        N' x = E (X.comode he u κ₀ f ρ (cutStrip η τ a))) →
    ∀ {V : ℝ → Y → SpinorPair} {v : Fin n → ℝ} {x y e₁ : SquarePaths (IntervalFunctions g α β)}
      {e₀ e₂ : H}, IsTestField univ V → (x, y) ∈ wideGraph α β X.S X.m X.c →
      let L := E (borderedHessian he u B φ (fun i => G i ρ) V v)
      let W := ‖E V‖ + ‖v‖ + ‖L‖
      ‖e₀‖ ≤ ε * W → ‖e₁‖ ≤ ε * W → ‖e₂‖ ≤ ε * (‖x‖ + ‖y‖) →
        W + k * (‖x‖ + ‖y‖) ≤
          C * (‖L + e₀ + k • (N x + e₂)‖ + ‖y - k • (adjoint N' (E V) + e₁)‖) := by
  obtain ⟨B₀, hB₀, h1⟩ := exists_isCoupledPair g hK hκ hA hℓ F
  obtain ⟨ε₁, hε₁, h2⟩ := exists_coupled_bound (Real.sqrt_nonneg K) hB₀
  obtain ⟨ε₀, hε₀, h2⟩ := h2 ((1 + n) * (|K₂| + 1)) (by positivity)
  obtain ⟨ε, hε, h2⟩ := h2 M hM
  obtain ⟨L₀, h₀, r₀, hL₀, hr₀, h1⟩ := h1 ε₁ hε₁ ε₀ hε₀ ε hε
  refine ⟨L₀, h₀, r₀, hL₀, hr₀, fun Z hZ hZ1 => ?_⟩
  obtain ⟨δ, hδ, h1⟩ := h1 Z hZ hZ1
  refine ⟨δ, hδ, fun τ hτ => ?_⟩
  obtain ⟨t, ht, h1⟩ := h1 τ hτ
  refine ⟨t, ht, ?_⟩
  intro Y _ _ _ _ _ _ _ e he u r α β h κ₀ f p q q' X η θ Z₀ G Start hr hrr hα hβ hf hκ₀ hh hX hXZ hθ
    hinv hbd hη hS
  obtain ⟨η₂, τ₂, C, δ', ρ₀, hδ', -, -, hb, h1⟩ :=
    h1 hr hrr hα hβ hf hκ₀ hh hX hXZ hθ hinv hbd hη hS
  obtain ⟨ε₂, hε₂, C', hC', h2⟩ := h2 C
  refine ⟨min δ' ε₂, C', ρ₀, lt_min hδ' hε₂, ?_⟩
  intro ρ k B φ H _ _ _ E N N' hρ hk hkM hSt hE hN V v x y e₁ e₀ e₂ hV hxy L W he₀ he₁ he₂
  obtain ⟨F, F', χ, P, Q, hP, hF⟩ := h1 hρ (hS.mono hSt (min_le_left _ _)) hE
  obtain ⟨b, hb⟩ := hb x y hxy
  obtain ⟨a, ha, hx, -⟩ := hxy
  have hNx : F (χ x) = N x := (hF a x ha hx).2.1.trans (hN a x ha hx).1.symm
  have hN' : χ (adjoint F' (E V)) = adjoint N' (E V) := by
    refine ext_inner_right ℝ fun w => ?_
    rw [hP.inner_cut, adjoint_inner_left, adjoint_inner_left]
    congr 1
    refine dense_stripPath.induction (P := fun w => F' (χ w) = N' w) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) w
    rintro w ⟨b, hb, hw⟩
    exact (hF b w hb hw).2.2.trans (hN b w hb hw).2.symm
  have hv : ‖v‖ ≤ ‖WithLp.toLp 2 v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le (WithLp.toLp 2 v))
  have hW : W ≤ ‖E V‖ + ‖WithLp.toLp 2 v‖ + ‖L‖ := by
    change ‖E V‖ + ‖v‖ + ‖L‖ ≤ _
    gcongr
  have hW0 : 0 ≤ W := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg v)) (norm_nonneg L)
  have hle {z z' : ℝ} (hz : 0 ≤ z) (hz' : z ≤ z') : min δ' ε₂ * z ≤ ε₂ * z' :=
    mul_le_mul (min_le_right _ _) hz' hz hε₂.le
  have h3 := h2 hP k hk hkM (E V) (WithLp.toLp 2 v) L x y b e₀ e₁ e₂ ⟨V, _, hV, rfl⟩ hb
    (he₀.trans (hle hW0 hW)) (he₁.trans (hle hW0 hW))
    (he₂.trans (hle (add_nonneg (norm_nonneg x) (norm_nonneg y)) le_rfl))
  rw [hNx, hN'] at h3
  exact (add_le_add_left hW _).trans h3

end SeibergWitten.VortexSurface.WideCurve
