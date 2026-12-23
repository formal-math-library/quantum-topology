/-
The Feynman series carries boundedly many residual variables at each order.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.FactorDifference
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph

/-!
# Residual variables of the Feynman series

At each order the Feynman series vanishes on long lists of residual variables, and without
vertices it is one on the empty list and zero on the others.

## Main results

* `QuantisationTheory.BVBFV.hasLeafBound_feynmanState`
* `QuantisationTheory.BVBFV.coeff_zero_feynmanState_residual`
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {W : ResidualSpace P}

/-- **The Feynman series carries boundedly many residual variables at each order**, none without
vertices. -/
theorem hasLeafBound_feynmanState (V : Interaction n P.M ι) (W : ResidualSpace P) :
    HasLeafBound variableWeight
        (fun x : (W.gaugeData.variables ι).Point => CompositeIndex.block? x.1 = none)
        (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) ∧
      ∀ res : List (W.gaugeData.variables ι).Point,
        (∀ x ∈ res, CompositeIndex.block? x.1 = none) → res ≠ [] →
          PowerSeries.coeff 0 (feynmanState V W.gaugeData P.orientation P.boundaryOrientation res) =
            0 := by
  obtain ⟨A, hA⟩ :=
    exists_forall_coeff_feynmanState_eq_zero V W.gaugeData P.orientation P.boundaryOrientation
  refine ⟨fun K C => ⟨K * A + C, fun res l hres hC h => ?_⟩, fun res hres hne => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := exists_eq_map_inl hres
    refine hA K r l ?_
    have hw : (l.map fun x => ((CompositeIndex.block? x.1).getD (true, [])).2.length).sum ≤
        (l.map variableWeight).sum := (sum_variableWeight l).symm ▸ Nat.le_add_left _ _
    rw [hr]
    exact lt_of_le_of_lt (Nat.add_le_add_left (hw.trans hC) _) h
  · obtain ⟨r, hr, rfl⟩ := exists_eq_map_inl hres
    have h := hA 0 r [] (by
      rw [hr]
      simpa using List.length_pos_of_ne_nil hne)
    rwa [List.append_nil] at h

/-- The Feynman series is one at order zero on residual variables. -/
theorem coeff_zero_feynmanState_residual (V : Interaction n P.M ι)
    (res : List (W.gaugeData.variables ι).Point)
    (hres : ∀ x ∈ res, CompositeIndex.block? x.1 = none) :
    PowerSeries.coeff 0 (feynmanState V W.gaugeData P.orientation P.boundaryOrientation res) =
      if res = [] then 1 else 0 := by
  split_ifs with h
  · rw [h]
    exact coeff_zero_feynmanState_empty P.orientation P.boundaryOrientation
  · exact (hasLeafBound_feynmanState V W).2 res hres h

end QuantisationTheory.BVBFV
