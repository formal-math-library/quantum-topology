/-
The signs of linearised equations with a clock, and of equations on wide strips.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.StripClocks

/-!
# Signs of equations with a clock

The linearised equations along a holomorphic curve, with a clock, stand beside the equation of the
curve on its wide strip with the same clock. The coupling of both determines the product of their
signs.

## Main result

* `SeibergWitten.VortexSurface.holdsForStrips_sign_clock`
-/

open ContinuousLinearMap Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

universe u

/-- **The signs of two equations with the same clock**, the linearised equations along a curve and
the equation of the curve on its wide strip. The terms `b` of the former move until they belong to
the explicit pair, and then both are coupled. The number `c` is the sign of these operators for the
partner `R'`. -/
theorem holdsForStrips_sign_clock (g : ℕ) (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) : HoldsForStrips (g := g) B fun Z ξ τ C =>
    ∀ {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {θ : ℝ → Y → ℝ} {G : Fin 0 → ℝ → ℝ → Y → SpinorPair}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g} {b₀ : ℝ → ℝ}
      {η : Y → Fin 3 → ℝ} {T : Set ℂ} {w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ},
      X.Z = C → X.HasLine (n := 1) he u Z f θ G (fun _ _ => clockField he b₀ η) A φ z →
      X.IsClock he u Z.A b₀ η T w → (∀ z ∈ T, τ z = 1) →
      let S := clockOperator Z.green (X.stripTerm Z) (Z.clock w)
      S.IsInvertible → ∃ ε > 0, ∀ᶠ ρ in atTop,
    -- the linearised equations, coupled to the strip
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
      {s t : MovedEnd (IntervalFunctions g Z.α Z.β) H} {b : unitInterval → ℝ →ᵇ H →L[ℝ] H}
      {W : unitInterval → Fin 1 → SquarePaths H}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsMovedLine 1 R s t b W → W 1 0 = ι (clockField he b₀ η) →
      IsPairOperator he u ι R (b 1) (A ρ) (φ ρ) →
      X.IsNearCoupling he u Z f ξ τ ε ρ (A ρ) (φ ρ) ι N N' →
    -- the partner
    ∀ {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {R' : PathOperator H'}
      {J C' : WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) × H') →L[ℝ]
        WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) × H')}
      {β' : H' →L[ℝ] H'} {a : Fin 0 → SquarePaths H},
      IsCoupledLine 1 Z.green R R' J C' (Z.M / Z.r) s.toCoupledEnd t.toCoupledEnd β' (X.stripTerm Z)
        (b 1) N N' a →
    -- the signs
    ∀ {𝓛 : Type*} {β₁ : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
      {β₂ : 𝓛 → H →L[ℝ] H}
      {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions g Z.α Z.β))
        (SquarePaths (IntervalFunctions g Z.α Z.β))}
      {σ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
      {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (IntervalFunctions g Z.α Z.β × H)))
        (SquarePaths (WithLp 2 (IntervalFunctions g Z.α Z.β × H)))} {l l' : 𝓛} {c : ℤ},
      AreAdjointSums (one_mul (1 : ℝ)) Z.green R β₁ β₂ σ₁ σ₂ τ₀ →
      β₁ l = s.β₁ → β₁ l' = t.β₁ → β₂ l = s.start → β₂ l' = t.start →
      IsRatioBeside 1 (greenSum Z.green (adjoint R)) R' J C' (s.path (Z.M / Z.r))
        (t.path (Z.M / Z.r)) β' (τ₀ l l') c →
        σ₁ l l' (S.coprod (0 : (Fin 0 → ℝ) →L[ℝ] _)) * σ₂ l l' (clockPath R (W 0) (b 0)) = c := by
  refine (holdsForStrips_clock_lt_zero.{u, 0} g B hf).mono fun Z ξ τ C _ _ h => ?_
  intro Y _ _ _ _ _ _ _ e he u θ G A φ z X b₀ η T w hC hX hc hT S hS
  obtain ⟨ε, hε, h⟩ := h hC hX hc hT (.of_forall fun _ => rfl)
  refine ⟨ε, hε, h.mono fun ρ h => ?_⟩
  intro H _ _ _ ι R s t b W N N' hι hb hW hR hN H' _ _ R' J C' β' a hl 𝓛 β₁ β₂ σ₁ σ₂ τ₀ l l' c hτ
    e1 e2 e3 e4 hc'
  have hS₁ : corner (S.coprod (0 : (Fin 0 → ℝ) →L[ℝ] _)) = greenOperator Z.green (X.stripTerm Z) :=
    ContinuousLinearMap.ext fun x => by simp [S, clockOperator]
  have i₁ : (S.coprod (0 : (Fin 0 → ℝ) →L[ℝ] _)).IsInvertible := by
    have h1 : S.coprod (0 : (Fin 0 → ℝ) →L[ℝ] _) = S ∘L (ContinuousLinearEquiv.prodUnique ℝ
        (SquarePaths (IntervalFunctions g Z.α Z.β)) (Fin 0 → ℝ)).toContinuousLinearMap :=
      ContinuousLinearMap.ext fun x => by simp
    exact h1 ▸ hS.comp ⟨_, rfl⟩
  have h1 := hl.eq_of_moved_equation (div_pos Z.M_pos Z.r_pos) hb hc' hS₁ i₁ fun x y r hx hy => by
    rw [hW] at hy
    exact h hι hR hN (fun x => by rw [clockPath_apply]; simp [Fin.fin_one_eq_zero, hW])
      (hb.isInvertible 1) (by simpa using hx) hy
  have h2 := hb.tendsto_atBot 0
  have h3 := hb.tendsto_atTop 0
  rw [Path.source, ← e3] at h2
  rw [Path.source, ← e4] at h3
  rw [← h1]
  refine (hτ.eq_mul (by decide) h2 h3 (areAdjoint_clockPath R (W 0) (b 0)) ?_ i₁
    (hb.isInvertible 0)).symm
  rw [hS₁, e1, e2]
  exact subset_hull _ ⟨_, hl.tendsto_fst_atBot, hl.tendsto_fst_atTop, rfl⟩

end SeibergWitten.VortexSurface
