/-
Couplings between functions on a wide strip and fields along its curve.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.DilatedPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSizes

/-!
# Couplings along a wide strip

The functions on the wide strip of a holomorphic curve are coupled to fields along the curve by
their modes. We fix the operator on the strip in the time of the manifold, and say which operators
between paths are such couplings.

## Main definitions

* `SeibergWitten.VortexSurface.StripSize.green`, `SeibergWitten.VortexSurface.WideCurve.stripTerm`:
  the operator on the strip.
* `SeibergWitten.VortexSurface.WideCurve.IsNearCoupling`: the couplings.
-/

open FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}

/-- The Green operator on the strip in the time of the manifold. -/
def StripSize.green (Z : StripSize g) : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ]
    SquarePaths (IntervalFunctions g Z.α Z.β) :=
  dilatedOperator Z.c_pos (timeGreen (intervalInverse Z.α Z.β))

/-- The values of the operator on the strip in the time of the manifold. -/
def WideCurve.stripTerm (Z : StripSize g) (X : WideCurve Y g) :
    ℝ →ᵇ IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β :=
  (sliceTerm Z.α Z.β (wallField X.m X.c) + pageStripTerm Z.α Z.β X.S).compContinuous
    ⟨fun t => t / Z.c, by fun_prop⟩

/-- The operators `N` and `N'` are the modes of both types of functions on the strip that are cut
off by `η` and `τ`, up to `ε`. The errors of the modes of the second type see the linearised
equations only near the curve, and `N'` is bounded for all scales `ρ`. -/
structure WideCurve.IsNearCoupling (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (η : Fin g → ℝ → ℝ)
    (τ : ℂ → ℝ) (ε ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ι : (ℝ → Y → SpinorPair) → SquarePaths H)
    (N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H) (X : WideCurve Y g) :
    Prop where
  norm_sub_le {a : ℂ → EuclideanSpace ℂ (Fin g)}
    {x y : SquarePaths (IntervalFunctions g Z.α Z.β)} (ha : IsStripTest Z.α Z.β a)
    (hx : IsPlanePath a x) (hy : IsPlanePath (wideOperator X.S X.m X.c a) y) :
    ‖N (dilatedPath Z.c_pos x) - ι (X.mode he u (1 / 2) f ρ (cutStrip η τ a))‖ ≤ ε * (‖x‖ + ‖y‖)
  abs_inner_sub_le {b : ℂ → EuclideanSpace ℂ (Fin g)}
    {x : SquarePaths (IntervalFunctions g Z.α Z.β)} {V : ℝ → Y → SpinorPair} {χ : ℝ → Y → ℝ}
    (hx : IsPlanePath b x) (hb : Continuous (cutStrip η τ b))
    (hbc : HasCompactSupport (cutStrip η τ b)) (hV : IsTestField univ V)
    (hχ : HasBoundedDerivs e χ) (hχI : ∀ t y, χ t y ∈ Icc 0 1)
    (hχ1 : ∀ t y, 1 ≤ X.w t y → χ t y = 1) :
    |⟪ι V, N' (dilatedPath Z.c_pos x)⟫ - ∫ p : ℝ × Y, ⟪V p.1 p.2,
      X.comode he u (1 / 2) f ρ (cutStrip η τ b) p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
        ε * ‖x‖ * (‖ι V‖ + ‖ι fun t y => χ t y • pathHessian he u (-1) A φ V t y‖)
  norm_le (x : SquarePaths (IntervalFunctions g Z.α Z.β)) : ‖N' x‖ ≤ 8 * (Z.K + 1) * ‖x‖

/-- Couplings with larger errors. -/
theorem WideCurve.IsNearCoupling.mono
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
    {τ : ℂ → ℝ} {ε ε' ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H} {X : WideCurve Y g}
    (h : X.IsNearCoupling he u Z f η τ ε ρ A φ ι N N') (hε : ε ≤ ε') :
    X.IsNearCoupling he u Z f η τ ε' ρ A φ ι N N' where
  norm_sub_le ha hx hy := (h.norm_sub_le ha hx hy).trans (by gcongr)
  abs_inner_sub_le hx hb hbc hV hχ hχI hχ1 :=
    (h.abs_inner_sub_le hx hb hbc hV hχ hχI hχ1).trans (by gcongr)
  norm_le := h.norm_le

end SeibergWitten.VortexSurface
