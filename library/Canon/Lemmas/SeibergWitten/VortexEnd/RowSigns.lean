/-
The signs of linearised equations with two clocks, beside equations without clocks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.SeibergWitten.VortexEnd.LineRows

/-!
# Signs of equations with two clocks

The linearised equations along a surface, with two clocks, stand beside equations without clocks.
In the place of the clocks there may be two modes which belong together for the complex structure.
So the coupling of both equations determines the product of their signs.

## Main result

* `SeibergWitten.VortexEnd.HaveSameSigns.mul_eq`
-/

open ContinuousLinearMap Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {ε : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
  {V G : Fin 2 → ℝ → Y → SpinorPair} {H₁ H : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R₁ : PathOperator H₁} {R : PathOperator H}
  {s t : MovedEnd H₁ H} {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {b : unitInterval → ℝ →ᵇ H →L[ℝ] H}
  {W : unitInterval → Fin 2 → SquarePaths H} {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H}
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {R' : PathOperator H'}
  {J C : WithLp 2 (WithLp 2 (H₁ × H) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H) × H')} {κ : ℝ}
  {β' : H' →L[ℝ] H'} {a : Fin 2 → SquarePaths H}
  {𝓛 : Type*} {β₁ : 𝓛 → H₁ →L[ℝ] H₁} {β₂ : 𝓛 → H →L[ℝ] H}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H₁) (SquarePaths H₁)}
  {σ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H)))
    (SquarePaths (WithLp 2 (H₁ × H)))} {l l' : 𝓛} {c : ℤ}

/-- **The signs of two equations**, the linearised equations with two clocks and an equation without
clocks. The terms `b` of the former move until they belong to the explicit pair, and then both are
coupled, with modes in the place of the clocks. The number `c` is the sign of these operators for
the partner `R'`. -/
theorem HaveSameSigns.mul_eq (hV : HaveSameSigns he u ε A φ V G)
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (hb : IsMovedLine 1 R s t b W) (hW : ∀ i, W 1 i = ι (V i))
    (hR : IsPairOperator he u ι R (b 1) A φ) (ha : ∀ i, ‖a i - ι (G i)‖ ≤ ε)
    (hl : IsCoupledLine 1 R₁ R R' J C κ s.toCoupledEnd t.toCoupledEnd β' b₁ (b 1) N N' a)
    (hκ : 0 < κ) (i₁ : (greenOperator R₁ b₁).IsInvertible)
    (hτ : AreAdjointSums (one_mul (1 : ℝ)) R₁ R β₁ β₂ σ₁ σ₂ τ₀) (e₁ : β₁ l = s.β₁)
    (e₂ : β₁ l' = t.β₁) (e₃ : β₂ l = s.start) (e₄ : β₂ l' = t.start)
    (hs : (greenOperator R (.const ℝ s.β₂)).IsInvertible)
    (ht : (greenOperator R (.const ℝ t.β₂)).IsInvertible)
    (hc : IsRatioBeside 1 (greenSum R₁ (adjoint R)) R' J C (s.path κ) (t.path κ) β' (τ₀ l l') c) :
    σ₁ l l' (withoutBorder (greenOperator R₁ b₁)) * σ₂ l l' (clockPath R (W 0) (b 0)) = c := by
  have h0 {𝒟 : Set (PathOperator H)} {τ : BorderFunction (SquarePaths H) (SquarePaths H)}
      (h1 : Orients 𝒟 τ) (h2 : greenOperator R (b 1) ∈ 𝒟) := hV hι hR ha
    (fun x => by rw [clockPath_apply]; simp [hW]) (clockPath_apply R a (b 1)) (hb.isInvertible 1)
    h1 h2
  have hi (x : Bool) : (greenOperator R (.const ℝ (cond x t.β₂ s.β₂))).IsInvertible := by
    cases x <;> assumption
  obtain ⟨τ, hτ'⟩ := hτ.isGreenLine_right.isGreen.exists_isGreenLine_of_isInvertible
    (one_mul (1 : ℝ)) hi
  have i₂ := (h0 (hτ'.isSignedLine.orients false true) (subset_hull _ ⟨b 1, hl.tendsto_snd_atBot,
    hl.tendsto_snd_atTop, rfl⟩)).1
  have h1 := hl.eq_of_moved_columns hκ hb hc i₁ (one_mul 1) hτ.isGreenLine_right.isGreen hs ht i₂
    fun h1 h2 => (h0 h1 h2).2
  have h2 := hb.tendsto_atBot 0
  have h3 := hb.tendsto_atTop 0
  rw [Path.source, ← e₃] at h2
  rw [Path.source, ← e₄] at h3
  rw [← h1]
  refine (hτ.eq_mul (by decide) h2 h3 (areAdjoint_clockPath R (W 0) (b 0)) ?_
    (isInvertible_withoutBorder i₁) (hb.isInvertible 0)).symm
  rw [e₁, e₂]
  exact subset_hull _ ⟨_, hl.tendsto_fst_atBot, hl.tendsto_fst_atTop, rfl⟩

end SeibergWitten.VortexEnd
