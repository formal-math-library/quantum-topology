import Canon.Bridge.Proofs.QuantumGroup.Formal.Core
import Canon.Published3.QuantumGroup.CoreTensorPower

/-!
# Tensors of rescaled monomials

The completed tensor powers of the quantum group over series in `√h` contain the tensors of the
rescaled monomials `h^{‖n‖/2} e_h(n)`.  The proofs write them as products of elements in the legs of
a completed tensor power that is presented by generators.  They are the official tensors.

## Main result

* `Published3.Links.CoreTensor.power_coreTensor`: the tensors agree.
-/

open PowerSeries Canon.FormalQuantumGroup Bridge.UhFormal QuantumGroup

namespace Published3.Links.CoreTensor

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I} {w : List I}

/-- **Tensors of rescaled monomials**: the isomorphism `Bridge.UhFormal.power` of the completed
tensor powers takes the official tensors to those of the proofs. -/
theorem power_coreTensor (h : IsStandardData C.toOther (scaling k C) w) {n : ℕ}
    (J : Fin n → PBWIndex w) :
    power k C n (DrinfeldJimbo.coreTensor k C w fun i =>
        ((J i).1, Finsupp.equivFunOnFinite.symm (J i).2.1, (J i).2.2)) =
      coreTensorBasis C.toOther (scaling k C) w h J := by
  have hC : C.IsFiniteType := fun x hx => by
    have := h.isFiniteType.2 (Finsupp.equivFunOnFinite.symm x)
      fun e => hx (by simpa using congrArg DFunLike.coe e)
    rwa [QuantumGroup.CartanDatum.form_toOther_self, Finsupp.coe_equivFunOnFinite_symm] at this
  refine (power_tprod _).trans ((congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))).trans
    (h.coreTensorBasis_eq_prod J).symm)
  rw [← single_coreGen h, coreGen, PBWIndex.degree, pbwElement_eq hC,
    Finsupp.sum_fintype _ _ fun _ => rfl]
  exact (placeLeg_single i _).symm

end Published3.Links.CoreTensor
