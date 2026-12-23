/-
The sign of a holomorphic curve on its wide strip.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WidePassages
import Canon.Lemmas.SeibergWitten.VortexSurface.StripClocks

/-!
# Signs of wide curves

On the wide strip of a holomorphic curve the linearised equation is near an operator on the strip
`[0, 1] × ℝ`, with walls and in another unit of time. If coherent signs of these two kinds of
operators agree, then the curve has the sign of the operator on `[0, 1] × ℝ`, also with clocks.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.sign_eq`: **the sign of a curve on its wide strip.**
-/

open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot Set Topology
open scoped BoundedContinuousFunction ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g n : ℕ} {Z : StripSize g} {X : WideCurve Y g}

/-- **The sign of a curve on its wide strip**, with clocks, is the sign of an operator on
`[0, 1] × ℝ` near it. -/
theorem WideCurve.IsWide.sign_eq {A' : ℝ} {p q q' : Fin g → Bool → ℝ}
    (hX : X.IsWide he u Z.K Z.κ A' Z.r Z.ℓ Z.α Z.β Z.h p q q') {K L A : ℝ} (hK : Z.K ≤ K)
    {𝓛 : Type*} {b₀ : 𝓛 → IntervalFunctions g 0 1 →L[ℝ] IntervalFunctions g 0 1}
    {b : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
    {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions g 0 1))
      (SquarePaths (IntervalFunctions g 0 1))}
    {τ' : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions g Z.α Z.β))
      (SquarePaths (IntervalFunctions g Z.α Z.β))}
    (hτ : KeepsWideSigns 1 K Z.κ Z.r L A Z.c_pos b₀ b τ τ') {s t : 𝓛}
    {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} (hQ : ‖Q‖ ≤ A)
    (hQs : Tendsto (pageStripTerm 0 1 Q) atBot (𝓝 (b₀ s)))
    (hQt : Tendsto (pageStripTerm 0 1 Q) atTop (𝓝 (b₀ t))) (hS : ‖X.S - Q‖ ≤ L)
    (hs : Tendsto (X.stripTerm Z) atBot (𝓝 (b s))) (ht : Tendsto (X.stripTerm Z) atTop (𝓝 (b t)))
    {w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin n → ℝ} (hw : ‖w‖ ≤ A) :
    let T := (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 Q) w).coprod
      (0 : (Fin 0 → ℝ) →L[ℝ] _)
    let S := (clockOperator Z.green (X.stripTerm Z) (Z.clock w)).coprod (0 : (Fin 0 → ℝ) →L[ℝ] _)
    T.IsInvertible → (∀ x, ‖x‖ ≤ A * ‖T x‖) → S.IsInvertible ∧ τ' s t S = τ s t T := by
  obtain ⟨D, m', c', hD⟩ := hX.exists_isSlowWall
  let B := sliceTerm Z.α Z.β (wallField X.m X.c) + pageStripTerm Z.α Z.β X.S
  have hB : IsWideTerm K Z.κ Z.r L Z.α Z.β Q B :=
    IsWideTerm.mono Z.r_pos Z.κ_pos.le hK ⟨D, X.m, m', X.c, c', X.S, fun j => (hD j).1, hS, rfl⟩
  have hc {l : Filter ℝ} (hl : Tendsto (fun t => Z.c * t) l l)
      {b' : IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
      (h : Tendsto (X.stripTerm Z) l (𝓝 b')) : Tendsto (fun t => B (1 * t)) l (𝓝 b') :=
    (h.comp hl).congr fun t => congrArg B
      ((mul_div_cancel_left₀ t Z.c_pos.ne').trans (one_mul t).symm)
  have hN : ‖(0 : (Fin 0 → ℝ) →L[ℝ] SquarePaths (IntervalFunctions g 0 1) × (Fin n → ℝ))‖ ≤ A := by
    rw [norm_zero]
    exact (norm_nonneg Q).trans hQ
  intro T S hT hA
  have h1 := hτ hQ hw hN (hQs.congr fun t => by rw [one_mul]) (hQt.congr fun t => by rw [one_mul])
    (hc (tendsto_id.const_mul_atBot Z.c_pos) hs) (hc (tendsto_id.const_mul_atTop Z.c_pos) ht) hB
    (B' := X.stripTerm Z) (fun _ => rfl) hT hA
  have h2 : w ∘L (changeInterval Z.α Z.β 0 1).compLpL 2 volume ∘L
      ((dilatedPath (H := IntervalFunctions g Z.α Z.β) Z.c_pos).symm :
        SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths _) = Z.clock w :=
    (ContinuousLinearMap.comp_assoc _ _ _).symm
  rw [ContinuousLinearMap.comp_zero, h2] at h1
  exact h1

end SeibergWitten.VortexSurface
