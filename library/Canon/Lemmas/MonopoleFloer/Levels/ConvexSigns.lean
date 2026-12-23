/-
Signs for two families of data over a convex set of parameters.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceExists
import Canon.Lemmas.MonopoleFloer.Levels.SliceSigns
import Canon.Lemmas.MonopoleFloer.Levels.SpinorReferences

/-!
# Signs over a convex set of data

A convex set of parameters, such as a closed disc, is simply connected. So there are limits of
operators which move with its data, signs of these references, and signs for strips beside pairs
over the slices of two families.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_isReferenceSign_of_convex`: references over a
  compact convex set, with their signs.
* `FurtherProofs.MonopoleKnot.DataPath.exists_areCopiesSigns_of_convex`: signs for two families
  of data over a convex set.
-/

open Manifold
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P P' : DataPath Y V) {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] {S : Set V}

/-- **References over a compact convex set** of data, with their signs. -/
theorem exists_isReferenceSign_of_convex (hc : IsCompact S) (hS : Convex ℝ S) (hne : S.Nonempty) :
    ∃ (r : ∀ w : S, (P.datum w).Limit) (u : ∀ w : S, (P.datum w).LimitSigns → ℤ),
      P.IsMovingLimit (fun w : S => (w : V)) r ∧ (∀ w, (r w).term.toLinearMap.IsSymmetric) ∧
        P.IsReferenceSign (fun w : S => (w : V)) r u := by
  have := hS.contractibleSpace hne
  have := hS.locallyPathConnectedSpace
  obtain ⟨r, hr, hrs⟩ := P.exists_isMovingLimit hc
  obtain ⟨u, hu⟩ := P.exists_isReferenceSign continuous_subtype_val hr
  exact ⟨r, u, hr, hrs, hu⟩

/-- **Signs for two families of data** over a convex set, with limits for references. -/
theorem exists_areCopiesSigns_of_convex (hS : Convex ℝ S) (hne : S.Nonempty) {σ : ℝ}
    {hσ : σ * σ = 1} {a : ℝ} (ha : a ≠ 0) {R : PathOperator H} {R' : PathOperator H'}
    (hR : IsStatic a R) (hR' : IsStatic a R') {r : ∀ w : S, (P.datum w).Limit}
    {r' : ∀ w : S, (P'.datum w).Limit} (hr : P.IsMovingLimit (fun w : S => (w : V)) r)
    (hr' : P'.IsMovingLimit (fun w : S => (w : V)) r')
    (hrs : ∀ w, (r w).term.toLinearMap.IsSymmetric)
    (hrs' : ∀ w, (r' w).term.toLinearMap.IsSymmetric) {J C}
    (hJ : AreCopiesStructures (fun w : S => P.sliceChange w 0) (fun w : S => P'.sliceChange w 0) R
      (fun w => -(P.datum w).green (r w).term) R' (fun w => -(P'.datum w).green (r' w).term) J C) :
    ∃ f, AreCopiesSigns (fun w : S => P.sliceChange w 0) (fun w : S => P'.sliceChange w 0) hσ R
      (fun w => -(P.datum w).green (r w).term) R' (fun w => -(P'.datum w).green (r' w).term) J C
        f := by
  have := hS.contractibleSpace hne
  have := hS.locallyPathConnectedSpace
  exact P.exists_areCopiesSigns P' continuous_subtype_val 0 ha hR hR' hr hr' hrs hrs'
    (fun w => (r w).isInvertible_line) (fun w => (r' w).isInvertible_line) hJ

end FurtherProofs.MonopoleKnot.DataPath
