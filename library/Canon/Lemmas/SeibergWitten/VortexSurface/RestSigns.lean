/-
The signs of holomorphic curves with static wide strips.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PageTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideConstants
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WidePassages
import Canon.Lemmas.SeibergWitten.VortexSurface.StripClocks

/-!
# Curves with static wide strips

A constant holomorphic disc has a potential over its wide strip which does not depend on the time.
The equation on the strip is invertible, and it has the sign one.

## Main result

* `SeibergWitten.VortexSurface.exists_forall_sign_eq_one`
-/

open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot Set Topology
open scoped BoundedContinuousFunction ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- **A curve near a static one has the sign one** on its wide strip, also if the walls move. On the
strip `[0, 1] × ℝ` it has a potential near `Q`, to which the constant term `b₀ x` belongs. -/
theorem exists_forall_sign_eq_one {g : ℕ} {𝓙 : Type*}
    {b₀ : 𝓙 → IntervalFunctions g 0 1 →L[ℝ] IntervalFunctions g 0 1}
    {τ : 𝓙 → 𝓙 → BorderFunction (SquarePaths (IntervalFunctions g 0 1))
      (SquarePaths (IntervalFunctions g 0 1))}
    (hτ : IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) b₀ τ) {x : 𝓙}
    {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hQ : pageStripTerm 0 1 Q = .const ℝ (b₀ x)) :
    ∃ A₀ : ℝ, ∀ {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
      [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
      {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {X : WideCurve Y g} {A' : ℝ}
      {p q q' : Fin g → Bool → ℝ},
      X.IsWide he u Z.K Z.κ A' Z.r Z.ℓ Z.α Z.β Z.h p q q' → ∀ {K L A : ℝ}, Z.K ≤ K → A₀ ≤ A →
      ∀ {S}, (∀ q ∈ HeegaardFloer.strip, X.S q = S q) → ‖S - Q‖ ≤ L → ∀ {𝓛 : Type*} {l : 𝓛 → 𝓙}
      {b : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
      {τ' : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions g Z.α Z.β))
        (SquarePaths (IntervalFunctions g Z.α Z.β))},
      KeepsWideSigns 1 K Z.κ Z.r L A Z.c_pos (fun s => b₀ (l s)) b (fun s t => τ (l s) (l t)) τ' →
      ∀ {s t : 𝓛}, l s = x → l t = x → Tendsto (X.stripTerm Z) atBot (𝓝 (b s)) →
        Tendsto (X.stripTerm Z) atTop (𝓝 (b t)) →
        let S := greenOperator Z.green (X.stripTerm Z)
        S.IsInvertible ∧ τ' s t (withoutBorder S) = 1 := by
  obtain ⟨A₀, h⟩ := hτ.exists_forall_apply_eq_one hQ
  refine ⟨A₀, ?_⟩
  intro Y _ _ _ _ _ e he u Z X A' p q q' hX K L A hK hA S hXS hS 𝓛 l b τ' hτ' s t hs ht h₀ h₁
  obtain ⟨D, m', c', hD⟩ := hX.exists_isSlowWall
  have hc {f : Filter ℝ} (hf : Tendsto (fun t => Z.c * t) f f)
      {b' : IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
      (h : Tendsto (X.stripTerm Z) f (𝓝 b')) : Tendsto (fun t =>
        (sliceTerm Z.α Z.β (wallField X.m X.c) + pageStripTerm Z.α Z.β X.S) (1 * t)) f (𝓝 b') :=
    (h.comp hf).congr fun t => congrArg _
      ((mul_div_cancel_left₀ t Z.c_pos.ne').trans (one_mul t).symm)
  exact @h _ l A K Z.κ Z.r L Z.α Z.β Z.c Z.c_pos b τ' hA hτ' s t _ _ hs ht
    (IsWideTerm.mono Z.r_pos Z.κ_pos.le hK
      ⟨D, X.m, m', X.c, c', S, fun j => (hD j).1, hS, congrArg _ (BoundedContinuousFunction.ext
        fun t => Orientation.pageStripTerm_congr fun s hs => hXS (s, t) ⟨hs, mem_univ t⟩)⟩)
    (hc (tendsto_id.const_mul_atBot Z.c_pos) h₀) (hc (tendsto_id.const_mul_atTop Z.c_pos) h₁)
    fun _ => rfl

end SeibergWitten.VortexSurface
