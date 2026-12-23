/-
Paths of monopoles that begin near an explicit pair.
-/
import Canon.Lemmas.MonopoleFloer.Levels.OnlyMonopoles
import Canon.Lemmas.MonopoleFloer.Opposite.Flow
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSet
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyOver
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField

/-!
# Monopoles that stay near an explicit pair

The monopoles near a generator of a Heegaard diagram move with the metric and the exact field. If
nothing moves near the lines of the generator, then they stay near one explicit pair with narrow
vortices along these lines.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.HasNearPaths`: such paths of monopoles.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Monopoles along the leg `D`** near the generator `x`, for the fields `r • D t`. For large `r`,
let the monopole `z₀` for `r • D 0` be an explicit pair `(A, φ)` and a small variation. Then there
is a path of monopoles which begins at `z₀`. Over `B` they are `(A, φ)` and slowly small variations,
and off `B₀` their spinors are large and nearly parallel to the fields. -/
def PlugField.HasNearPaths {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
    (F : PlugField o ι a b c thin T L) (m : M → Fin 3 → ℝ) (ε : ℝ) (x : SymmetricProductSpace S g)
    (k : ℕ) (D : ℝ → ExactField o) (B₀ B : Set M) : Prop :=
  let he := (D 0).isFrame
  let u (y : M) : TangentSpace (𝓡 3) y := (D 0).vector (m y) y
  ∃ c C : ℝ, 0 < c ∧ ∀ K τ₀ τ τ₁ : ℝ, 0 < τ₀ → τ₀ ≤ τ → 14 * τ < τ₁ → τ₁ ≤ 1 / 4 → ∀ᶠ r in atTop,
    -- the monopole at the beginning
    ∀ z₀ : MonopoleFloer.Field M, IsStationary he u (fun _ => (r • (D 0).field, 0)) z₀ →
      F.HasLabel m ε x k (z₀.1, (√r)⁻¹ • z₀.2) →
      ∀ (v n : M → Fin 3 → ℝ) (A φ : M → ℍ[ℝ]) (V : M → SpinorPair),
      IsMovingStart he u (fun _ => r • (D 0).field) (fun _ => v) (fun _ => n) K τ₀ √r (fun _ _ => 1)
        ![] (fun _ => A) (fun _ => φ) →
      IsSlowlySmall he u (fun _ => v) (fun _ => n) τ √r (fun _ _ => 1) (fun _ => V) →
      IsNearbyEnd (D 0).frame τ √r A φ V z₀ →
    -- the data
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (X : DataPath M W) (p : ℝ → W),
      X.direction = m → ContDiff ℝ ∞ p → (∀ t, X.frame (p t) = fun i y => -(D t).frame i y) →
      (∀ t ∈ Icc (0 : ℝ) 1, X.form (p t) = r • (D t).field) →
    ∃ (z : ℝ → MonopoleFloer.Field M) (U : ℝ → M → SpinorPair), z 0 = oppositeField z₀ ∧
      X.IsMonopolePath p (F.labelSet m ε r x k) z ∧
      ContinuousOn (fun q : ℝ × M => U q.1 q.2) (Icc 0 1 ×ˢ univ) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        IsNearbyOver he u v n τ₁ √r A φ B (U t) (oppositeField (z t)) ∧ ∀ y ∉ interior B₀,
          ‖(z t).2 y‖ ≤ C * √r ∧
          c * √r ^ 2 + ∑ i, ‖VortexSurface.spinorDeriv (X.isLocalFrameOn (p t))
            (X.datum (p t)).field (fun _ y => imQ ((z t).1 y)) (fun _ => (z t).2) 0 y
              (VortexSurface.unit i)‖ ≤ ‖(z t).2 y‖ ^ 2 ∧
          ‖betaPart ((√((D t).field y ⬝ᵥ (D t).field y))⁻¹ • (D t).field y) (m y) ((z t).2 y)‖ ≤ C

end SeibergWitten.HeegaardPlug
