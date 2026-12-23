/-
Every exact change of a propagator is the exact part of a change of spaces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.ExactSpace

/-!
# Exact changes as changes of spaces

Every form on pairs that is smooth on the blown-up pairs and satisfies the conditions on the parts
is the primitive of the exact part of a change of a given space of residual fields.

## Main results

* `StatementNotions.BVBFV.exists_exactPrimitive_eq`
-/

open Set
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {m : ℕ} {P : PolarisedManifold (m + 1)} (R : ResidualSpace P) {lam : P.PairForm m}

/-- **Every exact change** is the exact part of a change of spaces. -/
theorem exists_exactPrimitive_eq (hlam : IsSmoothOnTwoPoints P lam)
    (hparts : VanishesOnParts P univ lam) :
    ∃ (R' : ResidualSpace P) (e : R.Res ≃ R'.Res) (D : SpaceChange R R' e),
      D.exactPrimitive = lam := by
  obtain ⟨D⟩ := nonempty_spaceChange (W := R) (W' := R) (e := Equiv.refl _)
    ⟨fun _ => rfl, fun _ _ => rfl, fun q a β' β _ h => congrArg _
      (closed_ext fun x w => (h x w).2.trans (h x w).1.symm)⟩
  have hμ : IsAdmissible P univ (lam + middleSum R D.a D.b) :=
    IsAdmissible.add ⟨isSmoothOnTwoPointsIn_univ_iff.2 hlam, hparts⟩
      (isRegular_of_mem_pairForms (productSum_mem _ _ _ _)).isAdmissible
  have hs := hμ.sub D.admissible
  refine ⟨primitiveShift R (isSmoothOnTwoPointsIn_univ_iff.1 hs.smooth) hs.vanishes 1,
    Equiv.refl _, ⟨D.a, D.b, _, hμ, D.chi_eq, D.chiDual_eq, fun z hz => ?_⟩,
    add_sub_cancel_right _ _⟩
  have h := eq_neg_of_add_eq_zero_left ((D.propagator_sub z hz).symm.trans (sub_self _))
  rw [h]
  refine (add_sub_cancel_left _ _).trans ((one_smul ℝ _).trans ?_)
  exact (hμ.smooth.1.extDeriv_sub D.admissible.smooth.1 ⟨mem_univ z, hz⟩).trans
    (neg_add_eq_sub _ _).symm

end StatementNotions.BVBFV
