/-
Clocks of holomorphic curves and the order of the numbers of a wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.WideClockSign

/-!
# Clocks on wide strips

The sign of the clock of a holomorphic curve is stated for all wide strips whose numbers are chosen
in the right order, and in the time of the manifold.

## Main definition

* `SeibergWitten.VortexSurface.StripSize.clock`: the clocks of functions on a wide strip.

## Main result

* `SeibergWitten.VortexSurface.holdsForStrips_clock_lt_zero`
-/

open ContinuousLinearMap Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- The form `w` on functions on `[0, 1] × ℝ`, for functions on the wide strip in the time of the
manifold. -/
def StripSize.clock {g : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : StripSize g)
    (w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] E) :
    SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] E :=
  (w ∘L (changeInterval Z.α Z.β 0 1).compLpL 2 volume) ∘L
    ((dilatedPath (H := IntervalFunctions g Z.α Z.β) Z.c_pos).symm :
      SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths (IntervalFunctions g Z.α Z.β))

/-- The equation with a clock on the wide strip in both times. -/
theorem WideCurve.clockOperator_green {Y : Type*} {g : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Z : StripSize g) (X : WideCurve Y g)
    (w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] E)
    (x : SquarePaths (IntervalFunctions g Z.α Z.β)) :
    clockOperator Z.green (X.stripTerm Z) (Z.clock w) (dilatedPath Z.c_pos x) =
      (clockOperator (timeGreen (intervalInverse Z.α Z.β))
        (sliceTerm Z.α Z.β (wallField X.m X.c) + pageStripTerm Z.α Z.β X.S)
          (w ∘L (changeInterval Z.α Z.β 0 1).compLpL 2 volume) x).map (dilatedPath Z.c_pos) id := by
  have h1 : dilatedOperator Z.c_pos (greenOperator (timeGreen (intervalInverse Z.α Z.β))
      (sliceTerm Z.α Z.β (wallField X.m X.c) + pageStripTerm Z.α Z.β X.S)) =
      greenOperator Z.green (X.stripTerm Z) := dilatedOperator_greenOperator Z.c_pos fun _ => rfl
  have h2 (T : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ]
      SquarePaths (IntervalFunctions g Z.α Z.β)) :
      dilatedOperator Z.c_pos T (dilatedPath Z.c_pos x) = dilatedPath Z.c_pos (T x) :=
    congrArg (fun y => dilatedPath Z.c_pos (T y)) ((dilatedPath Z.c_pos).symm_apply_apply x)
  refine Prod.ext ?_ ?_
  · exact (congrArg (· (dilatedPath Z.c_pos x)) h1.symm).trans (h2 _)
  · refine (congrArg (Z.clock w) (h2 (timeGreen (intervalInverse Z.α Z.β)))).trans ?_
    exact congrArg (fun y => w ((changeInterval Z.α Z.β 0 1).compLpL 2 volume y))
      ((dilatedPath Z.c_pos).symm_apply_apply _)

universe u v

/-- **The sign of the clock on wide strips.** The solution on the strip for which the clock is one
is carried to a field along the curve. This is a value of the formal adjoint of the linearised
equations, up to a negative multiple of the clock. -/
theorem holdsForStrips_clock_lt_zero (g : ℕ) (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) : HoldsForStrips (g := g) B fun Z ξ τ C =>
    ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {θ : ℝ → Y → ℝ} {G : Fin 0 → ℝ → ℝ → Y → SpinorPair}
      {W : ℝ → Fin 1 → ℝ → Y → SpinorPair} {A φ : ℝ → ℝ → Y → ℍ[ℝ]}
      {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g} {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ}
      {T : Set ℂ} {w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ}, X.Z = C →
      X.HasLine he u Z f θ G W A φ z → X.IsClock he u Z.A b η T w → (∀ z ∈ T, τ z = 1) →
      (∀ᶠ ρ in atTop, W ρ 0 = clockField he b η) → ∃ ε > 0, ∀ᶠ ρ in atTop,
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b₂ : ℝ →ᵇ H →L[ℝ] H}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
      {S : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin 1 → ℝ)},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R b₂ (A ρ) (φ ρ) →
      X.IsNearCoupling he u Z f ξ τ ε ρ (A ρ) (φ ρ) ι N N' →
      (∀ x, S x = (greenOperator R b₂ x.1, fun _ => ⟪ι (W ρ 0), R x.1⟫)) → S.IsInvertible →
      ∀ {x y} {s : ℝ}, clockOperator Z.green (X.stripTerm Z) (Z.clock w) x = (0, 1) →
        greenOperator (adjoint R) (adjointTerm b₂) y + s • ι (W ρ 0) =
          (Z.M / Z.r) • N (Z.green x) → s < 0 := by
  refine ⟨0, fun M K₁ _ => ?_⟩
  obtain ⟨L₀, h₀, r₀, hL₀, hr₀, h1⟩ := WideCurve.exists_clock_lt_zero.{u, v} g B.K_pos B.κ_pos
    B.A_nonneg B.ℓ_pos K₁
  refine ⟨L₀, h₀, r₀, hL₀, hr₀, fun Z hB hM hK₁ hα hβ hh hr Z₁ hZ₁ hZℓ ξ hξ => ?_⟩
  subst hB hK₁
  obtain ⟨δ, hδ, h1⟩ := h1 Z₁ hZ₁ fun z hz =>
    ⟨Z.ℓ_pos.trans (hZℓ z hz).1, (hZℓ z hz).2.trans (sub_lt_self _ Z.ℓ_pos)⟩
  refine ⟨δ, hδ, fun τ hτ => ?_⟩
  obtain ⟨t, ht, h1⟩ := h1 τ hτ
  refine ⟨t, ht, ?_⟩
  rintro _ hC Y _ _ _ _ _ _ _ e he u θ G W A φ z X b η T w rfl hX hc hT hW
  obtain ⟨Z₀, b', Start, C, hS, -, -, hSt⟩ := hX.exists_start
  have hξ' : IsEdgeCutoff Z.p Z.q ξ :=
    { hξ with eq_one := fun {j s} hs =>
        hξ.eq_one ⟨(Z.le j).1.trans hs.1, hs.2.trans (Z.le j).2⟩ }
  obtain ⟨ε, δ', ρ₀, hε, hδ', h1⟩ := h1 Z.r_pos hr hα hβ hh hX.isWide hC hc hT hξ' hf (by norm_num)
    hS
  have h2 : ∀ᶠ ρ in atTop, C / ρ ≤ δ' :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const hδ'
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hSt, hW, eventually_ge_atTop ρ₀, h2] with ρ hSt hW hρ h2
  intro H _ _ _ ι R b₂ N N' S hι hR hN hS₂ hSi x y s hx hy
  rw [hW] at hS₂ hy
  obtain ⟨x, rfl⟩ := (dilatedPath Z.c_pos).surjective x
  rw [WideCurve.clockOperator_green] at hx
  refine h1 (N := N ∘L (dilatedPath (H := IntervalFunctions g Z.α Z.β) Z.c_pos :
    SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths (IntervalFunctions g Z.α Z.β)))
    (x := x) hρ (hS.mono hSt h2) hι hR (fun ha hx hy => hN.norm_sub_le ha hx hy) hS₂ hSi
    (div_pos Z.M_pos Z.r_pos) ?_ (hy.trans ?_)
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hx
    exact Prod.ext ((dilatedPath Z.c_pos).injective (h3.trans (map_zero _).symm)) h4
  · exact congrArg (fun y => (Z.M / Z.r) • N (dilatedPath Z.c_pos
      (timeGreen (intervalInverse Z.α Z.β) y))) ((dilatedPath Z.c_pos).symm_apply_apply x)

end SeibergWitten.VortexSurface
