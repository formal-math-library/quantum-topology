/-
The property of the solutions on one horizon that the long-time estimates use.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LocalEntropySurgery.History
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.Truncation

/-!
# The solutions on one horizon

`Geometrisation.supply_of_estimates` takes an abstract property `Base` of the histories.  The one
that the surgery construction gives is recorded here.  The numbers that depend on the horizon
alone are in `HorizonData`: the constant and the scale of the canonical neighbourhoods, the
non-collapsing, the entropy and the horn coordinates.  The ratio `E` of the threshold to `h⁻²`
comes after the quality of surgery; the quality `ε` and the constant `C₀` of the horns are
universal.

* `Geometrisation.HorizonData`: the numbers.
* `Geometrisation.IsHorizonSolution`: the property.
* `Geometrisation.isTruncationStable_isHorizonSolution`: it passes to truncations.
-/

open Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian Riemannian.Surgery

set_option maxSynthPendingDepth 3

noncomputable section

namespace Geometrisation

universe u

/-- The numbers that may depend on the horizon. -/
structure HorizonData where
  /-- The horizon. -/
  T : ℝ
  /-- The constant of canonical neighbourhoods. -/
  C : ℝ
  /-- The scale below which there are canonical neighbourhoods. -/
  r : ℝ
  /-- The constant of non-collapsing. -/
  κ : ℝ
  /-- The scale of non-collapsing. -/
  σ : ℝ
  /-- The bound of the entropy. -/
  μ : ℝ
  /-- The bound of the curvature at the top of the horns. -/
  Λ : ℝ
  /-- The factor of the layers of the horns. -/
  ρ : ℝ
  /-- The curvature at the foot of the horns. -/
  R₀ : ℝ
  T_pos : 0 < T
  one_le_C : 1 ≤ C
  r_pos : 0 < r
  κ_pos : 0 < κ
  σ_pos : 0 < σ
  one_le_ρ : 1 ≤ ρ
  pow_ρ_le : ρ ^ 3 ≤ 2
  R₀_nonneg : 0 ≤ R₀

/-- A solution on the horizon of `D`: canonical neighbourhoods of quality `ε` at all times,
non-collapsing, an entropy bound, horn coordinates of constant `C₀` and a threshold
at most `E h⁻²`. -/
structure IsHorizonSolution (ε C₀ : ℝ) (D : HorizonData) (E : ℝ) (P : SurgeryParams) (S : Stage.{u})
    (H : History S) : Prop where
  ε_le : P.ε ≤ ε
  C_nonneg : 0 ≤ P.C
  C_le : P.C ≤ D.C
  le_r : D.r ≤ P.r
  T_le : P.T ≤ D.T
  exp_le : Real.exp 4 ≤ P.Θ
  threshold_le : P.Θ ≤ E / P.h ^ 2
  horn : HasHornCoordinates.{u} P C₀ D.Λ D.ρ D.R₀ D.T
  canonical : ∀ b, H.CanonicalBefore P b
  noncollapsed : H.IsNoncollapsed D.κ D.σ
  entropy : H.ForallTimes fun A s => ∀ τ ∈ Ioc 0 D.T, A.EntropyGe s τ D.μ

/-- The property passes to truncations. -/
theorem isTruncationStable_isHorizonSolution (ε C₀ : ℝ) (D : HorizonData) (E : ℝ) (P : SurgeryParams) :
    History.IsTruncationStable (IsHorizonSolution.{u} ε C₀ D E P) := by
  have h₁ : ∀ b, History.IsTruncationStable.{u} fun _ H => H.CanonicalBefore P b := fun b =>
    History.isTruncationStable_forallTimes fun _ _ _ _ _ _ hp => hp
  have h₂ : History.IsTruncationStable.{u} fun _ H => H.IsNoncollapsed D.κ D.σ :=
    History.isTruncationStable_forallTimes fun _ _ _ _ _ _ hp => hp
  have h₃ : History.IsTruncationStable.{u} fun _ H => H.ForallTimes fun A s =>
      ∀ τ ∈ Ioc 0 D.T, A.EntropyGe s τ D.μ :=
    History.isTruncationStable_forallTimes fun _ _ _ _ _ _ hp => hp
  exact
    { drop_last := fun H B old h =>
        { h with
          canonical := fun b => (h₁ b).drop_last H B old (h.canonical b)
          noncollapsed := h₂.drop_last H B old h.noncollapsed
          entropy := h₃.drop_last H B old h.entropy }
      shorten_start := fun S t h h' hH =>
        { hH with
          canonical := fun b => (h₁ b).shorten_start S t h h' (hH.canonical b)
          noncollapsed := h₂.shorten_start S t h h' hH.noncollapsed
          entropy := h₃.shorten_start S t h h' hH.entropy }
      shorten_surgery := fun H B old t h h' hH =>
        { hH with
          canonical := fun b => (h₁ b).shorten_surgery H B old t h h' (hH.canonical b)
          noncollapsed := h₂.shorten_surgery H B old t h h' hH.noncollapsed
          entropy := h₃.shorten_surgery H B old t h h' hH.entropy } }

end Geometrisation
