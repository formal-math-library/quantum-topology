import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Links3.Proofs.YangBaxter.LetterOperator
import Canon.Other.Proofs.QuantumInvariant.ModuleInvariant
import Canon.Published3.QuantumInvariant.ModuleInvariant

/-!
# The number of a framed closed braid

An enhanced Yang–Baxter operator attaches a number to every braid, read as a framed link.  The
proofs and the official definition give the same number, when the operators are identified by
`LetterOperator.ofOther` and the braid groups by the isomorphism that keeps the generators.

## Main results

* `braidRep_groupEquiv`: the two representations of the braid group agree.
* `framedInvariant_groupEquiv`: the two numbers agree.
-/

noncomputable section

namespace Published3.Links.FramedInvariant

open TensorProduct LetterOperator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Nontrivial V] (e : Canon.EnhancedYangBaxterOperator K V) {n : ℕ}

/-- The two representations of the braid group on a tensor power agree. -/
theorem braidRep_groupEquiv (β : Braid.BraidGroup n) :
    (e.braidRep n (Bridge.Braid.groupEquiv n β) : Module.End K (⨂[K]^n V)) =
      ((ofOther e).braidRepresentation n β).toLinearMap := by
  have h : (e.braidRep n).comp (Bridge.Braid.groupEquiv n).toMonoidHom =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (⨂[K]^n V)).symm.toMonoidHom.comp
        ((ofOther e).braidRepresentation n) := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    have h1 : (e.braidRep n (Bridge.Braid.groupEquiv n (Braid.BraidGroup.σ i)) :
        Module.End K (⨂[K]^n V)) = YangBaxter.adjacentSite K V n i e.R.toLinearMap := by
      rw [Bridge.Braid.groupEquiv_σ, Canon.EnhancedYangBaxterOperator.braidRep_σ]
      exact PiTensorProduct.ext (MultilinearMap.ext fun v =>
        (Canon.pairMap_tprod _ _ v).trans (YangBaxter.adjacentSite_tprod n i _ v).symm)
    exact h1
  exact congrArg Units.val (DFunLike.congr_fun h β)

/-- **The numbers of a framed closed braid agree.** -/
theorem framedInvariant_groupEquiv (β : Braid.BraidGroup n) :
    e.framedInvariant (Bridge.Braid.groupEquiv n β) =
      QuantumInvariant.framedInvariant (ofOther e) β := by
  rw [Canon.EnhancedYangBaxterOperator.framedInvariant, Canon.EnhancedYangBaxterOperator.invariant,
    QuantumInvariant.framedInvariant, ← braidRep_groupEquiv, ← mul_assoc, ← Units.val_mul,
    ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul, zpow_neg, zpow_natCast]
  rfl

end Published3.Links.FramedInvariant
