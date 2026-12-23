/-
The symplectic form of Atiyah and Bott is the symplectic form of the moduli space.
-/
import Canon.Lemmas.Supplements.QuantumRep.ModuliPairing
import Canon.QuantumRep.SUn.AtiyahBottForm

/-!
# The symplectic form of Atiyah and Bott

The symplectic form of Atiyah and Bott is given by representatives of the tangent vectors.  It is
the symplectic form that the moduli space carries, whatever the representatives.

## Main result

* `Supplements.atiyahBottForm_eq`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn

namespace Supplements

variable {g n : ℕ} {d : ZMod n} [hg : Fact (2 ≤ g)]

/-- **The symplectic form of Atiyah and Bott** is the symplectic form of the moduli space. -/
theorem atiyahBottForm_eq (m : irreducibleModuli g n d) :
    atiyahBottForm n d m = (moduliForm hg.out n d).1 m := by
  have hs := fun (ρ : IrreducibleRep g n d) => LinearMap.congr_fun
    ((ModuliTangent.ofCocycle ρ).1.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (ModuliTangent.ofCocycle ρ).2.surjective)).choose_spec
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => Eq.symm ?_
  exact moduliForm_eq_atiyahBottPairing hg.out (ModuliTangent.ofCocycle _).2
    (isOpenQuotientMap_toModuli.surjective m).choose_spec (hs _ v) (hs _ w)

end Supplements
