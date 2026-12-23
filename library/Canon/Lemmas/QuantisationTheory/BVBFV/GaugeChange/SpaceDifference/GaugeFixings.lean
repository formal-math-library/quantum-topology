/-
Two gauge fixings as two spaces on one complex.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Primitives
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transported

/-!
# Two gauge fixings on one complex

The minimal spaces of residual fields of two gauge fixings in the same classes are spaces on one
complex, with zero differential.

## Main results

* `QuantisationTheory.BVBFV.isSameComplex_transportedBases`
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}

/-- **Two gauge fixings give, in the same classes, two spaces on one complex.** -/
theorem isSameComplex_transportedBases (c : ResidualBases gf) (gf' : GaugeFixing P) :
    IsSameComplex (ResidualSpace.ofBases c) (ResidualSpace.ofBases (transportedBases c gf'))
      (Equiv.refl _) where
  deg_eq _ := rfl
  differential_eq _ _ := rfl
  class_eq q a β' β ha h := by
    by_cases hq : q < n + 2
    · have hp : ∀ r : (Σ p : Fin (n + 2), Fin (c.rank p)), r.1 ≠ ⟨q, hq⟩ → a r = 0 :=
        fun r hr => ha r fun e => hr (Fin.ext e)
      have e : β = gf.repA q (∑ j, a ⟨⟨q, hq⟩, j⟩ • c.basisA ⟨q, hq⟩ j) :=
        Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun w =>
          (h x w).2.trans (sum_representatives c ⟨q, hq⟩ a hp x w)))
      have e' : β' = gf'.repA q (∑ j, a ⟨⟨q, hq⟩, j⟩ • c.basisA ⟨q, hq⟩ j) :=
        Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun w =>
          (h x w).1.trans (sum_representatives (transportedBases c gf') ⟨q, hq⟩ a hp x w)))
      rw [e, e', gf.classA_repA, gf'.classA_repA]
    · exact (P.cohomologyA_eq_zero (by omega) _).trans (P.cohomologyA_eq_zero (by omega) _).symm

end QuantisationTheory.BVBFV

end
