/-
Couplings of the equations near a holomorphic curve with functions on its strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveOperators

/-!
# Couplings with the strip of a curve

Near the vortices along a holomorphic curve the linearised equations are coupled with functions on
the strip of the curve. We name the couplings at one scale, with their limits at the two ends.

## Main definitions

* `SeibergWitten.VortexSurface.WideCurve.HasCouplings`: couplings with the strip exist at one scale.
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Filter Manifold MeasureTheory Set Topology
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Couplings with the strip** exist at the scale `r`, for each isometric reading `ι` of the
fields on which the linearised equations at `A` and `φ` have the bounded part `b`. At the two ends
they have static limits, which belong to the curves `Xs` and `Xt`. -/
def WideCurve.HasCouplings (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (ξ : Fin g → ℝ → ℝ)
    (χ : ℂ → ℝ) (ε r : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (X Xs Xt : WideCurve Y g) : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {ι₀ : (Y → SpinorPair) → H} {R : PathOperator H}
    {b : ℝ →ᵇ H →L[ℝ] H},
    (∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
    (∀ V, IsTestField univ V → ι V =ᵐ[volume] fun t => ι₀ (V t)) →
    (∀ (x : ℝ) (V : Y → SpinorPair), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
      ι₀ (x • V) = x • ι₀ V) →
    IsPairOperator he u ι R b A φ → IsGreen R → ∀ {β β' : H →L[ℝ] H}, Tendsto b atBot (𝓝 β) →
    Tendsto b atTop (𝓝 β') →
    ∃ (s t : CoupledEnd (IntervalFunctions g Z.α Z.β) H)
      (N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H),
      s.β₂ = β ∧ t.β₂ = β' ∧
      (∀ᶠ T in atTop, Xs.IsStaticEnd he u Z f ξ r (A (-T)) (φ (-T)) ι R s ∧
        Xt.IsStaticEnd he u Z f ξ r (A T) (φ T) ι R t) ∧
      X.IsNearCoupling he u Z f ξ χ ε r A φ ι N N' ∧
      Tendsto (X.stripTerm Z) atBot (𝓝 s.β₁) ∧ Tendsto (X.stripTerm Z) atTop (𝓝 t.β₁) ∧
      ∀ κ, coupledOperator Z.green R N N' (X.stripTerm Z) b κ ∈
        greenHull 1 (greenSum Z.green (adjoint R)) (s.path κ 1) (t.path κ 1)

end SeibergWitten.VortexSurface
