/-
Operators on the strip of a curve which have the sign of a solution near the curve.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledRatios
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLimits

/-!
# Signs that a line shares with its strip

The linearised equations at a solution near a holomorphic curve are coupled with functions on the
strip of the curve. Beside a static partner both have the same sign, up to a number which belongs to
the ends. We say this for any operator on the strip, since clocks and further columns may take part
in it in several ways.

## Main definitions

* `SeibergWitten.VortexSurface.WideCurve.HasStripSign`: **the line has the sign of an operator on
  the strip.**

## Main results

* `SeibergWitten.VortexSurface.exists_eq_smul_of_isRigidLine`: the limits of a line which is read
  backwards.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set UniformSpace
open scoped BoundedContinuousFunction ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- The pairs in a smooth family are smooth. -/
private theorem isSmoothField_of_isSmoothFamily {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (t : ℝ) : IsSmoothField (z t) :=
  ⟨hz.1.comp (contMDiff_const.prodMk contMDiff_id),
    hz.2.comp (contMDiff_const.prodMk contMDiff_id)⟩

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}

/-- **The limits of a rigid line which is read backwards.** At its ends the solution `z` tends to
the pairs `x` and `x'`, up to gauge. -/
theorem exists_eq_smul_of_isRigidLine {k : ℕ}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u u₁ : (y : D.Slice) → TangentSpace (𝓡 3) y} (hu : direction he u₁ = direction he u)
    (hD : AreOpposite e D.frame u₁ D.field 0 0) {z : ℝ → MonopoleFloer.Field D.Slice}
    {x x' : MonopoleFloer.Field D.Slice} (hz : ∃ γ ∈ gaugeGroup D.Slice, ∃ γ' ∈ gaugeGroup D.Slice,
      TendsToField e atBot z (gaugeField he u γ x) ∧ TendsToField e atTop z (gaugeField he u γ' x'))
    {γ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice) {W : ℝ → D.Slice → Fin 3 → ℝ} {T : ℝ}
    {b : Fin k → ℝ → ℝ} {η : Fin k → D.Slice → Fin 3 → ℝ}
    {left right : MonopoleFloer.Field D.Slice} (h : D.IsRigidLine W T b η left right
      fun t => gaugeField D.isLocalFrameOn D.field γ (reverseField z t)) {s t : D.Limit}
    (hs : D.IsLimitAt (W (-T)) left s) (ht : D.IsLimitAt (W T) right t) :
    (∀ {v t'}, D.IsLimitAt v (oppositeField x) t' → ∃ k : D.turns, t = k • t') ∧
      ∀ {v s'}, D.IsLimitAt v (oppositeField x') s' → ∃ k : D.turns, s = k • s' := by
  obtain ⟨γ₀, hγ₀, γ₁, hγ₁, h₀, h₁⟩ := hz
  have h2 := isSmoothField_of_isSmoothFamily h.isMovingLine.smooth
  have h3 : gaugeField he u = gaugeField he u₁ := by
    funext γ x
    simp only [gaugeField, hu]
  rw [h3] at h₀ h₁
  exact ⟨exists_eq_smul_of_tendsToField hD he hγ hγ₀ tendsto_neg_atTop_atBot h₀ h2 h.tendsto_atTop
    ht, exists_eq_smul_of_tendsToField hD he hγ hγ₁ tendsto_neg_atBot_atTop h₁ h2
      h.isMovingLine.tendsto_atBot hs⟩

variable {g n : ℕ}

/-- **The line has the sign of the operator `S` on the strip** of the curve `X`, at the scale `r`:
if the ends of the line have the number `c` beside a copy of the partner `Q`, then this is the
product of both signs. There are `m` further columns. -/
def WideCurve.HasStripSign (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : D.Slice) → TangentSpace (𝓡 3) y) (v : ℝ → D.Slice → Fin 3 → ℝ) (Z : StripSize g)
    (f : ℂ → ℝ) (ξ : Fin g → ℝ → ℝ) (χ : ℂ → ℝ) (ε r : ℝ) (m : ℕ)
    (W₁ : Fin n → ℝ → D.Slice → SpinorPair) (A φ : ℝ → D.Slice → ℍ[ℝ]) (Q : Partner D.Slice g)
    {p q : ℕ} (S : SquarePaths (IntervalFunctions g Z.α Z.β) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (IntervalFunctions g Z.α Z.β) × (Fin q → ℝ)) (X : WideCurve D.Slice g) : Prop :=
  ∀ {τ : ℝ} {β : D.ZeroTerm} {k : D.Slice → ℂ} {x x' : D.Slice → Fin 3 → ℝ}
    {s t : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    {b : unitInterval → ℝ →ᵇ D.ZeroTerm}
    {W : unitInterval → Fin n → SquarePaths (Completion (SmoothSection D.pairs))}
    {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs))} {Xs Xt : WideCurve D.Slice g},
    WideCurve.HasOperators he u Z f ξ τ r χ ε W₁ A φ β k v x x' Q.first.v s t b W N N' X Xs Xt →
  let R : PathOperator (Completion (SmoothSection D.pairs)) := oppositeOperator (D.green β)
  ∀ {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι' : (ℝ → D.Slice → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
    {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
    Q.IsCopy v he u Z f ξ r (fun V => D.oppositePath k (turnBack v Q.first.v 1 V)) R ι' R' s' B J
      C →
  ∀ {𝓛 : Type} {β₁ : 𝓛 → IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
    {β₂ : 𝓛 → D.ZeroTerm} {σ₁ σ₂ τ₀} {l l' : 𝓛} {c : ℤ},
    AreAdjointSums (one_mul (1 : ℝ)) Z.green R β₁ β₂ σ₁ σ₂ τ₀ →
    β₁ l = s.β₁ → β₁ l' = t.β₁ → β₂ l = s.start → β₂ l' = t.start →
    (∀ a : Fin m → SquarePaths (Completion (SmoothSection D.pairs)),
      IsCoupledLine 1 Z.green R (greenSum Z.green (adjoint R')) J C (Z.M / Z.r) s.toCoupledEnd
          t.toCoupledEnd (s'.path (Z.M / Z.r) 1) (X.stripTerm Z) (b 1) N N' a →
        IsRatioBeside 1 (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R')) J C
          (s.path (Z.M / Z.r)) (t.path (Z.M / Z.r)) (s'.path (Z.M / Z.r) 1) (τ₀ l l') c) →
    σ₁ l l' S * σ₂ l l' (clockPath R (W 0) (b 0)) = c

end SeibergWitten.VortexSurface
