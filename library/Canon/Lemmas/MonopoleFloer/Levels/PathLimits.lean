/-
The limits of operators at monopoles which move, for any one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MovingLimits
import Canon.Lemmas.MonopoleFloer.Levels.OnlyMonopoles
import Canon.Lemmas.MonopoleFloer.Levels.ReferencePaths
import Canon.Lemmas.MonopoleFloer.Signs.GeneratorSigns

/-!
# Limits at a path of monopoles

Monopoles that are not degenerate move continuously along a path of data. Each of them gives a limit
of operators over the cylinder. These limits only depend on the frames and on the monopoles, so they
also belong to a second family of data with the same frames and any one-forms.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsMonopolePath.exists_isMovingLimit`
-/

open Manifold MonopoleFloer Set
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- The limits of `P'` at the monopoles `z` are limits of `P`. -/
private theorem exists_isMovingLimit_of_frame_eq {P P' : DataPath Y} (hf : P'.frame = P.frame)
    (hd : P'.direction = P.direction) {w : ℝ → Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
    (h : ∃ x : ∀ v : unitInterval, (P'.datum v).Limit,
      (∀ v : unitInterval, (P'.datum v).IsLimitAt (w v) (z v) (x v)) ∧
        P'.IsMovingLimit (fun v : unitInterval => (v : ℝ)) x) :
    ∃ x : ∀ v : unitInterval, (P.datum v).Limit,
      (∀ v : unitInterval, (P.datum v).IsLimitAt (w v) (z v) (x v)) ∧
        P.IsMovingLimit (fun v : unitInterval => (v : ℝ)) x := by
  obtain ⟨e, he, he', m, hm, hm0, α, hα, ht⟩ := P
  obtain ⟨e₁, he₁, he₁', m₁, hm₁, hm0₁, α₁, hα₁, ht₁⟩ := P'
  obtain rfl : e₁ = e := hf
  obtain rfl : m₁ = m := hd
  exact h

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **The limits at a path of monopoles** exist and move continuously. They may belong to data `Q`
with the same frames and other one-forms. -/
theorem IsMonopolePath.exists_isMovingLimit {X : DataPath Y V} {τ : ℝ → V}
    {C : Set (MonopoleFloer.Field Y)} {z : ℝ → MonopoleFloer.Field Y} (hz : X.IsMonopolePath τ C z)
    (hτ : ContDiff ℝ ∞ τ) {Q : DataPath Y W} {γ : ℝ → W} (hγ : ContDiff ℝ ∞ γ)
    (hf : ∀ t, X.frame (τ t) = Q.frame (γ t)) (hd : X.direction = Q.direction) :
    ∃ x : ∀ v : unitInterval, (Q.datum (γ v)).Limit,
      (∀ v : unitInterval, (Q.datum (γ v)).IsLimitAt (X.form (τ v)) (z v) (x v)) ∧
        Q.IsMovingLimit (fun v : unitInterval => γ v) x := by
  choose x hx using fun v : unitInterval => SliceDatum.IsNondegenerate.exists_isLimitAt
    (D := (X.comp hτ).datum v) (h := ((X.comp hτ).datum v).isTame) (hz.1 v v.2).2.1
  obtain ⟨y, hy, h⟩ := exists_isMovingLimit_of_frame_eq (P := Q.comp hγ) (P' := X.comp hτ)
    (funext hf) hd ⟨x, hx, isMovingLimit_of_tendsto (P := X.comp hτ) hz.2 hx⟩
  exact ⟨y, hy, (isMovingLimit_comp hγ).1 h⟩

end FurtherProofs.MonopoleKnot.DataPath
