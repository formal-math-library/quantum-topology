/-
The spaces of the exact part of a change of a space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TestVariation.ShiftedSpace

/-!
# The exact part of a change

A change of a space into another on the same complex is an exact change of the propagator followed
by a change of the representatives with the products that go with it.  For the exact part each
time gives a space of residual fields, with the representatives of the first space; the rest
changes the propagator by forms smooth at all pairs with the conditions on the parts.

## Main definitions

* `QuantisationTheory.BVBFV.SpaceChange.exactPrimitive`: the primitive of the exact part.
* `QuantisationTheory.BVBFV.SpaceChange.exactSpace`: the space at a time.

## Main results

* `QuantisationTheory.BVBFV.SpaceChange.propagator_sub_exactSpace`: the rest of the change.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV AcyclicPair

variable {m : ℕ} {P : PolarisedManifold (m + 1)} {W W' : ResidualSpace P} {e : W.Res ≃ W'.Res}
  (D : SpaceChange W W' e)

/-- The primitive of the exact part: less the products of the two primitives. -/
def SpaceChange.exactPrimitive : P.PairForm m :=
  D.lam - middleSum W D.a D.b

theorem SpaceChange.isAdmissible_exactPrimitive : IsAdmissible P univ D.exactPrimitive :=
  D.admissible.sub (isRegular_of_mem_pairForms (productSum_mem _ _ _ _)).isAdmissible

/-- The rest of the change of the propagator at pairs of distinct points. -/
theorem SpaceChange.propagator_sub_eq {z : P.M × P.M} (hne : z.1 ≠ z.2) :
    W'.propagator z - W.propagator z =
      (firstSum W D.a W.chiDual + secondSum W (fun r => W.chi r + changeFormA D.a r) D.b) z +
        Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) D.exactPrimitive z := by
  have hz : z ∈ (univ : Set (P.M × P.M)) ∩ {z | z.1 ≠ z.2} := ⟨mem_univ z, hne⟩
  have hU := (isRegular_of_mem_pairForms
    (productSum_mem (fun r => kernelSign W r * (-1) ^ W.deg r) D.a D.b m)).smooth
  rw [SpaceChange.exactPrimitive,
    D.admissible.smooth.1.extDeriv_sub (hU.mono inter_subset_left) hz, D.propagator_sub z hne]
  refine ContinuousAlternatingMap.ext fun w => ?_
  show firstSum W D.a W.chiDual z w + secondSum W W.chi D.b z w +
      firstSum W D.a (changeFormB D.b) z w + Manifold.extDeriv _ D.lam z w =
    firstSum W D.a W.chiDual z w + secondSum W (fun r => W.chi r + changeFormA D.a r) D.b z w +
      (Manifold.extDeriv _ D.lam z w - Manifold.extDeriv _ (middleSum W D.a D.b) z w)
  have h2 : secondSum W (fun r => W.chi r + changeFormA D.a r) D.b z w =
      secondSum W W.chi D.b z w + secondSum W (changeFormA D.a) D.b z w := by
    refine (productSum_apply _ _ _ _ z w).trans (Eq.trans ?_ (congrArg₂ (· + ·)
      (productSum_apply _ _ _ _ z w) (productSum_apply _ _ _ _ z w)).symm)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => (congrArg (_ * ·) (crossValue_add_left (W.chi r).1
      (changeFormA D.a r).1 _ z.1 w)).trans (mul_add _ _ _)
  rw [h2, extDeriv_middleSum W D.a D.b z w]
  ring

/-- **The space at a time**: the propagator is changed by the exact part. -/
@[reducible]
def SpaceChange.exactSpace (t : ℝ) : ResidualSpace P :=
  primitiveShift W (isSmoothOnTwoPointsIn_univ_iff.1 D.isAdmissible_exactPrimitive.smooth)
    D.isAdmissible_exactPrimitive.vanishes t

/-- **The rest of the change**: products of the primitives with representatives. -/
theorem SpaceChange.propagator_sub_exactSpace {z : P.M × P.M} (hne : z.1 ≠ z.2) :
    W'.propagator z - (D.exactSpace 1).propagator z =
      (firstSum W D.a W.chiDual + secondSum W (fun r => W.chi r + changeFormA D.a r) D.b) z := by
  show W'.propagator z - (W.propagator z + (1 : ℝ) •
    Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) D.exactPrimitive z) = _
  rw [one_smul, ← sub_sub, D.propagator_sub_eq hne, add_sub_cancel_right]

end QuantisationTheory.BVBFV

end
