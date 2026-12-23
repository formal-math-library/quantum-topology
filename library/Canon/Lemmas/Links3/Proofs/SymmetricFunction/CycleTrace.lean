import Canon.Lemmas.Checks.SymmetricCharacter
import Canon.Published3.SymmetricFunction.CycleType

/-!
# Cycle traces of the Hecke algebras at the parameter `1`

At the parameter `1` the Hecke algebra on `n` strands is the group algebra of the symmetric group,
by `HeckeAlgebraB.permAlgEquiv`.  Under this isomorphism the trace
`HeckeAlgebraB.ContentRep.cycleTraceFamily p n` of a sequence `p` is the linear map that sends a
permutation to the product of the elements `p k` over the lengths `k` of its cycles.

## Main results

* `cycleTraceFamily_eq_cycleLengthProduct`
* `cycleTraceFamily_powerSum`: the trace of the power sums is `Published3.cyclePowerSum`.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep SymmetricFunction

namespace Published3.Links

variable {K : Type*} [Field K]

/-- The trace of a sequence `p` is the linear map of the products of `p` over the cycle lengths. -/
theorem cycleTraceFamily_eq_cycleLengthProduct {S : Type*} [CommRing S] [Algebra K S] (p : ℕ → S)
    (n : ℕ) :
    cycleTraceFamily (K := K) p n = cycleLengthProduct K p n ∘ₗ
      (permAlgEquiv (n := n) (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) (sub_self _) rfl).toLinearMap := by
  refine congrArg (· ∘ₗ (permAlgHom K n).toLinearMap) ?_
  refine (MonoidAlgebra.basis (Equiv.Perm (Fin n)) K).ext fun w => ?_
  rw [cycleLengthProduct, Module.Basis.constr_basis]
  simp [Checks.SymmetricCharacter.cycleWeight_eq_prod_parts]

/-- The trace of the power sums is `Published3.cyclePowerSum`. -/
theorem cycleTraceFamily_powerSum (n : ℕ) :
    cycleTraceFamily (K := K) (powerSum K) n = cyclePowerSum K n ∘ₗ
      (permAlgEquiv (n := n) (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) (sub_self _) rfl).toLinearMap :=
  cycleTraceFamily_eq_cycleLengthProduct (powerSum K) n

end Published3.Links
