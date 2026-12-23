/-
The pivotal element `K_{2ρ}` of the restricted quantum group of a Cartan datum of finite type.
-/
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumGroup.RestrictedHopf

/-!
# The pivotal element `K_{2ρ}`

For a Cartan datum of finite type the sum `2ρ` of the positive roots pairs with each simple
root `α_i` to `(α_i, α_i) = 2 d_i`.  The square of the antipode of the restricted quantum group
is therefore the conjugation by `K_{2ρ}`, at every value of the parameter.

* `QuantumGroup.RestrictedUq.pairing_twoRho`: the pairing of `2ρ` with the simple roots.
* `QuantumGroup.RestrictedUq.isPivotalElem_K_twoRho`: `K_{2ρ}` is a pivotal element.
-/

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- For a Cartan datum of finite type the pairing of the sum `2ρ` of the positive roots with
each simple root `α_i` is `(α_i, α_i) = 2 d_i`. -/
theorem pairing_twoRho (hC : C.IsFiniteType) (i : I) :
    (RootDatum.rootLattice C).pairing i C.twoRho = 2 * (C.d i : ℤ) := by
  classical
  rw [← hC.form_twoRho_simpleRoot i]
  simp [RootDatum.rootLattice, Finsupp.liftAddHom_apply, Finsupp.sum_fintype, CartanDatum.form,
    CartanDatum.simpleRoot]

variable {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- For a Cartan datum of finite type the element `K_{2ρ}` of the restricted quantum group is a
pivotal element, at every value of the parameter: it is group-like, and the square of the
antipode is the conjugation by it. -/
theorem isPivotalElem_K_twoRho (hC : C.IsFiniteType) :
    Hopf.IsPivotalElem k (K (RootDatum.rootLattice C) k ζ C.twoRho) :=
  isPivotalElem_K _ k ζ _ (pairing_twoRho C hC)

end RestrictedUq

end QuantumGroup
