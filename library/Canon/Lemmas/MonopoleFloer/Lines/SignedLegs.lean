/-
Entries along ways on which the only monopole with a given label moves continuously.
-/
import Canon.Lemmas.MonopoleFloer.Levels.OnlyMonopoles
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceSigns
import Canon.Lemmas.MonopoleFloer.Signs.OfficialSigns

/-!
# The entries of resting parts of a way

On some parts of a way the only monopole with a given label moves continuously with the data. There
the entry of normal maps is a product of two signs, one for each end: those of operators which lead
from a reference to the monopole.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.HasLegEntry`
-/

open Manifold MeasureTheory MonopoleFloer Set UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot SliceDatum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : Type*} {A : Λ → ℝ}

/-- Let `z` be a path of monopoles along `τ` which are the only ones with the label `l`, with the
limits `x`. Let operators `T` lead to them from limits `r` with the reference signs `u`. Then the
entry of normal maps over `C` along `τ` is the product of the signs of `T` at both ends. -/
def HasLegEntry (P : DataPath Y V) (C : Set V) (h : ℝ)
    (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (a : ℝ) (l : Λ) (O : OfficialLines)
    (τ : ℝ → V) : Prop :=
  ∀ {z : ℝ → MonopoleFloer.Field Y} {x r : ∀ v : unitInterval, (P.datum (τ v)).Limit}
    {u : ∀ v : unitInterval, (P.datum (τ v)).LimitSigns → ℤ} {m n : ℕ}
    {T : ∀ v : unitInterval, SquarePaths (Completion (SmoothSection (P.datum (τ v)).pairs)) ×
      (Fin m → ℝ) →L[ℝ] SquarePaths (Completion (SmoothSection (P.datum (τ v)).pairs)) ×
        (Fin n → ℝ)} {τ₀ : (P.datum (τ 0)).PathSigns} {τ₁ : (P.datum (τ 1)).PathSigns},
    P.IsMonopolePath τ (⋃ d, lab ⟨l, d⟩) z →
    (∀ v : unitInterval, (P.datum (τ v)).IsLimitAt (P.form (τ v)) (z v) (x v)) →
    P.IsMovingLimit (fun v : unitInterval => τ v) r →
    P.IsReferenceSign (fun v : unitInterval => τ v) r u →
    P.IsMovingOperator (fun v : unitInterval => τ v) r x T →
    IsPathLine (r 0).term (O.line (P.datum (τ 0))) τ₀ →
    IsPathLine (r 1).term (O.line (P.datum (τ 1))) τ₁ →
      ∃ r₁ > 0, P.HasEntry C h lab l (O.signs r₁ A a) (τ 0) (τ 1)
        ((τ₀ (r 0) (x 0) (T 0) * u 0 (O.line _) * O.path _ (.const (x 0))) *
          (τ₁ (r 1) (x 1) (T 1) * u 1 (O.line _) * O.path _ (.const (x 1))))

end FurtherProofs.MonopoleKnot.DataPath
