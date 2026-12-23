/-
Ends of both copies whose signs agree along a leg.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DiscSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyLegs

/-!
# Ends which agree along a leg

Two families of data, the copies, have ways with a resting part, the leg. Paths of limits on two
strips beside the official ones stand at its beginning and at its end. They need not move along the
leg, but the signs of both copies together agree along it.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.AreAgreeingEnds`: such paths of limits.
-/

open ContinuousLinearMap (adjoint)
open Manifold UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot

variable {H K K' W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [NormedAddCommGroup K'] [InnerProductSpace ℝ K']
  {T T' : W → Type*} [∀ w, NormedAddCommGroup (T w)] [∀ w, InnerProductSpace ℝ (T w)]
  [∀ w, CompleteSpace (T w)] [∀ w, NormedAddCommGroup (T' w)] [∀ w, InnerProductSpace ℝ (T' w)]
  [∀ w, CompleteSpace (T' w)]

/-- **The ends `q₀`, `q₀'` at the beginning of the leg `ℓ` and `q₁`, `q₁'` at its end agree**: the
signs `f` of both copies together agree along the limits `x` and `x'` beside the limits `b` and `b'`
on the strips. -/
structure AreAgreeingEnds (A : ∀ w, T w ≃L[ℝ] K) (A' : ∀ w, T' w ≃L[ℝ] K') (R : PathOperator H)
    (F : ∀ w, PathOperator (T w)) (F' : ∀ w, PathOperator (T' w))
    (J C : ∀ w, Copies H (T w) H (T' w) →L[ℝ] Copies H (T w) H (T' w))
    (f : ∀ w, (unitInterval → Copies H (T w) H (T' w) →L[ℝ] Copies H (T w) H (T' w)) →
      BorderFunction (SquarePaths (Copies H (T w) H (T' w)))
        (SquarePaths (Copies H (T w) H (T' w))))
    (ℓ : unitInterval → W) (b b' : H →L[ℝ] H) (x : ∀ v, T (ℓ v) →L[ℝ] T (ℓ v))
    (x' : ∀ v, T' (ℓ v) →L[ℝ] T' (ℓ v))
    (q₀ : unitInterval → WithLp 2 (H × T (ℓ 0)) →L[ℝ] WithLp 2 (H × T (ℓ 0)))
    (q₀' : unitInterval → WithLp 2 (H × T' (ℓ 0)) →L[ℝ] WithLp 2 (H × T' (ℓ 0)))
    (q₁ : unitInterval → WithLp 2 (H × T (ℓ 1)) →L[ℝ] WithLp 2 (H × T (ℓ 1)))
    (q₁' : unitInterval → WithLp 2 (H × T' (ℓ 1)) →L[ℝ] WithLp 2 (H × T' (ℓ 1))) : Prop where
  apply_zero : q₁ 0 = termSum b (x 1)
  apply_zero' : q₁' 0 = termSum b' (x' 1)
  arePartnerPaths : ArePartnerPaths (greenSum R (F (ℓ 1))) (greenSum R (F' (ℓ 1))) (J (ℓ 1))
    (C (ℓ 1)) q₁ q₁'
  agreeAlong : AgreeAlong (fun v => copiesEquiv H H (A (ℓ v)) (A' (ℓ v))) 1
    (fun v => copiesGreen R (F (ℓ v)) R (F' (ℓ v)))
    (fun v => termSum (termSum b (x v)) (termSum b' (x' v)))
    (f (ℓ 0) (besidePath (J (ℓ 0)) (C (ℓ 0)) q₀ q₀'))
    (f (ℓ 1) (besidePath (J (ℓ 1)) (C (ℓ 1)) q₁ q₁'))

end InstantonKnot

namespace MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {W : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The paths of limits on a strip beside the official ones of the datum `Q.datum v`. -/
abbrev BesidePath (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Q : DataPath Y W)
    (v : W) : Type _ :=
  unitInterval → WithLp 2 (H × Completion (SmoothSection (Q.datum v).pairs)) →L[ℝ]
    WithLp 2 (H × Completion (SmoothSection (Q.datum v).pairs))

/-- **The ends `q₀`, `q₀'` at the beginning of the leg `ℓ` and `q₁`, `q₁'` at its end agree**, with
the limits `x` and `x'` of both copies, seen from the references `t` and `t'`. -/
def AreAgreeingEnds [CompleteSpace H] {Q Q' : DataPath Y W} {S : Set W} (R : PathOperator H)
    (t : ∀ z : S, (Q.datum z).Limit) (t' : ∀ z : S, (Q'.datum z).Limit)
    (J C : ∀ z : S, CopiesAt H Q Q' z →L[ℝ] CopiesAt H Q Q' z)
    (f : ∀ z : S, (unitInterval → CopiesAt H Q Q' z →L[ℝ] CopiesAt H Q Q' z) →
      BorderFunction (SquarePaths (CopiesAt H Q Q' z)) (SquarePaths (CopiesAt H Q Q' z)))
    (ℓ : unitInterval → S) (b b' : H →L[ℝ] H) (x : ∀ v, (Q.datum (ℓ v)).Limit)
    (x' : ∀ v, (Q'.datum (ℓ v)).Limit) (q₀ : BesidePath H Q (ℓ 0)) (q₀' : BesidePath H Q' (ℓ 0))
    (q₁ : BesidePath H Q (ℓ 1)) (q₁' : BesidePath H Q' (ℓ 1)) : Prop :=
  InstantonKnot.AreAgreeingEnds (fun z : S => Q.sliceChange z 0) (fun z : S => Q'.sliceChange z 0) R
    (fun z => -(Q.datum z).green (t z).term) (fun z => -(Q'.datum z).green (t' z).term) J C f ℓ b b'
    (fun v => adjoint ((t (ℓ v)).term - (x v).term))
    (fun v => adjoint ((t' (ℓ v)).term - (x' v).term)) q₀ q₀' q₁ q₁'

end MonopoleKnot.DataPath

end FurtherProofs
