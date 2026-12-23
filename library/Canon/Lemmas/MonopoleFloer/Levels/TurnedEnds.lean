/-
The limits of coupled operators after a turn of the one-forms, while the data change elsewhere.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TurnedFamilies

/-!
# Coupled operators after a turn of the one-forms

The linearised monopole equations over a slice are coupled to other operators near some curves, and
the one-forms are turned from a direction `v` to a direction `w`.  Away from these curves the data,
the pair and both directions may change.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.HasLargeMass.isChangedEnd`
-/

open Manifold Set UniformSpace
open ContinuousLinearMap (adjoint)
open scoped ContDiff Matrix

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The limits of coupled operators** after the whole turn from `v` to `w`.  Over the open set `O`
they are the same for the data `s` and `t`. -/
theorem HasLargeMass.isChangedEnd {P : DataPath Y V} {θ : C(Y, ℝ)} {ε : ℝ} {s t : V}
    {β : (P.datum s).ZeroTerm} {T T' T₀ T₀' : C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (hm : P.HasLargeMass θ ε β (β - (P.datum s).fieldTerm T))
    (hβ : ((P.datum s).line (.const ℝ β)).IsInvertible) (hβs : β.toLinearMap.IsSymmetric)
    (ha : adjoint ((P.datum s).fieldTerm T) = (P.datum s).fieldTerm T) {v w v₀ w₀ : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w)
    (h : ∀ y, 0 < 1 + w y ⬝ᵥ v y) (hT : ∀ y, T' y = (P.datum s).turnedPart v w T 1 y)
    (hT₀ : ∀ y, T₀' y = (P.datum t).turnedPart v₀ w₀ T₀ 1 y) {L O : Set Y} (hO : IsOpen O)
    (hst : ∀ y ∈ O, (∀ k, P.frame s k y = P.frame t k y) ∧ v y = v₀ y ∧ w y = w₀ y ∧ T y = T₀ y)
    {β₀ : (P.datum t).ZeroTerm} (hβ₀ : ((P.datum t).line (.const ℝ β₀)).IsInvertible)
    (hβ₀s : β₀.toLinearMap.IsSymmetric) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {e : CoupledEnd H (Completion (SmoothSection (P.datum t).pairs))}
    (he : adjoint e.β₂ = β₀ - (P.datum t).fieldTerm T₀')
    (hn : ∃ n, P.HasValuesIn L t n ∧ ‖e.n - n‖ ≤ ε)
    (hn' : ∃ n', P.HasValuesIn L t n' ∧ ‖e.n' - n'‖ ≤ ε) :
    P.IsChangedEnd L O θ ε β β₀ T' T₀' e := by
  obtain ⟨k, hk, hk'⟩ := isCompact_univ.exists_forall_le' (f := fun y => 1 + w y ⬝ᵥ v y)
    (continuous_const.add (hw.continuous.dotProduct hv.continuous)).continuousOn (a := 0)
      fun y _ => h y
  replace hk' (y : Y) := hk' y (mem_univ y)
  exact
    { frame_eq y hy := (hst y hy).1
      part_eq y hy := (hT y).trans <| (P.turnedPart_congr hO (fun y hy => (hst y hy).1)
        (fun y hy => (hst y hy).2.1) (fun y hy => (hst y hy).2.2.1) hy (hst y hy).2.2.2 1).trans
          (hT₀ y).symm
      hasLargeMass := hm.turnedPart hβ hv hw hk hk' (r := 1) hT
      isInvertible := hβ
      isInvertible_start := hβ₀
      isSymmetric := hβs
      isSymmetric_start := hβ₀s
      adjoint_eq := SliceDatum.adjoint_turnedPart (D := P.datum s) hv hw hk hk' hβ (r := 1) hT hβs
        ((map_sub _ _ _).trans (congrArg₂ (· - ·)
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hβs).adjoint_eq ha))
      adjoint_start := he
      exists_hasValuesIn := hn
      exists_hasValuesIn' := hn' }

end FurtherProofs.MonopoleKnot.DataPath
