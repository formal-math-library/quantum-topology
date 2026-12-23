/-
The operators of one line along a holomorphic curve, coupled to its wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitLines
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEquations

/-!
# The operators of one line along a curve

Near a holomorphic curve with a wide strip there are explicit pairs of a one-form and a spinor, and
exact solutions of the monopole equations. The linearised equations at an exact solution lead to
those at the explicit pair. Then the one-forms are turned, from a moving direction to a static one,
and the operators are coupled to the functions on the strip. We collect what is needed of these
operators to find their signs.

## Main definitions

* `SeibergWitten.VortexSurface.IsLineEnd`: the static limits at one end.
* `SeibergWitten.VortexSurface.WideCurve.HasOperators`: the operators of one line.
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Filter Manifold MeasureTheory Set Topology UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y} {g : ℕ}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : D.Slice) → TangentSpace (𝓡 3) y) (Z : StripSize g) (f : ℂ → ℝ) (ξ : Fin g → ℝ → ℝ)
  (τ r : ℝ)

/-- **The limits of the operators at one end of a line.** They lead from an exact static solution to
the static pair `(A, φ)` near it, in the gauge `k`. Then the one-forms are turned from the direction
`x` to `w`. At last the operators are coupled to the strip of the static curve `X`. -/
structure IsLineEnd (A φ : D.Slice → ℍ[ℝ]) (β : D.ZeroTerm) (k : D.Slice → ℂ)
    (x w : D.Slice → Fin 3 → ℝ)
    (s : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs)))
    (X : WideCurve D.Slice g) : Prop where
  exists_terms : ∃ (v m : D.Slice → Fin 3 → ℝ) (β' : D.ZeroTerm) (p : Path s.start β')
      (p' : Path β' s.β₂), s.terms = p.trans p' ∧
    (Continuous v ∧ (∀ y, v y ⬝ᵥ v y = 1) ∧ IsUniformlyOnto he u (fun _ => v) (fun _ => m) τ r
      (fun _ _ => 1) (fun _ => A) fun _ => φ) ∧
    SliceDatum.IsExplicitEnd he u v m τ r (fun _ => 1) (oppositeOperator (D.green β)) k A φ p ∧
    ∀ z : unitInterval, IsPairOperator he u
      (fun V => D.oppositePath k (turnBack (fun _ => x) w z V)) (oppositeOperator (D.green β))
        (.const ℝ (p' z)) (fun _ => A) fun _ => φ
  isInvertible (z : unitInterval) :
    (greenOperator (oppositeOperator (D.green β)) (.const ℝ (s.terms z))).IsInvertible
  isStaticEnd : X.IsStaticEnd he u Z f ξ r A φ
    (fun V => D.oppositePath k (turnBack (fun _ => x) w 1 V)) (oppositeOperator (D.green β))
      s.toCoupledEnd

/-- **The operators of one line along the curve `X`** near the pair `(A, φ)`. The terms `b` move
until they belong to this pair, and the clocks `W` until they are the fields `W₁`. The one-forms are
turned from `v`, with the limits `x` and `x'`, to `w`. Then the operators are coupled to the strip
by `N` and `N'`. The static curves `Xs` and `Xt` are the limits of `X`. -/
structure WideCurve.HasOperators (χ : ℂ → ℝ) (ε : ℝ) {n : ℕ} (W₁ : Fin n → ℝ → D.Slice → SpinorPair)
    (A φ : ℝ → D.Slice → ℍ[ℝ]) (β : D.ZeroTerm) (k : D.Slice → ℂ) (v : ℝ → D.Slice → Fin 3 → ℝ)
    (x x' w : D.Slice → Fin 3 → ℝ)
    (s t : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs)))
    (b : unitInterval → ℝ →ᵇ D.ZeroTerm)
    (W : unitInterval → Fin n → SquarePaths (Completion (SmoothSection D.pairs)))
    (N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs))) (X Xs Xt : WideCurve D.Slice g) : Prop where
  isMovedLine : IsMovedLine 1 (oppositeOperator (D.green β)) s t b W
  eventually_isLineEnd : ∀ᶠ T in atTop,
    IsLineEnd he u Z f ξ τ r (A (-T)) (φ (-T)) β k x w s Xs ∧
      IsLineEnd he u Z f ξ τ r (A T) (φ T) β k x' w t Xt
  clock_eq (i : Fin n) : W 1 i = D.oppositePath k (turnBack v w 1 (W₁ i))
  inner_eq {V V' : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) (hV' : IsTestField univ V') :
    ⟪D.oppositePath k (turnBack v w 1 V), D.oppositePath k (turnBack v w 1 V')⟫ =
      ∫ p : ℝ × D.Slice, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))
  isPairOperator : IsPairOperator he u (fun V => D.oppositePath k (turnBack v w 1 V))
    (oppositeOperator (D.green β)) (b 1) A φ
  isNearCoupling : X.IsNearCoupling he u Z f ξ χ ε r A φ
    (fun V => D.oppositePath k (turnBack v w 1 V)) N N'
  tendsto_stripTerm : Tendsto (X.stripTerm Z) atBot (𝓝 s.β₁) ∧
    Tendsto (X.stripTerm Z) atTop (𝓝 t.β₁)
  mem_greenHull (κ : ℝ) : coupledOperator Z.green (oppositeOperator (D.green β)) N N'
      (X.stripTerm Z) (b 1) κ ∈
    greenHull 1 (greenSum Z.green (adjoint (oppositeOperator (D.green β))))
      (s.toCoupledEnd.path κ 1) (t.toCoupledEnd.path κ 1)

end SeibergWitten.VortexSurface
