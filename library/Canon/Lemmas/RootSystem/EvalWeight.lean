/-
Values of elements of the group ring of the weight lattice.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.RootSystem.WeylFacts

/-!
# Values of elements of the group ring of the weight lattice

Let `C` be a Cartan datum and `ζ` a unit of a field `k`.  An element `ν` of the root lattice
gives the character `μ ↦ ζ ^ (μ | ν)` of the weight lattice, `(μ | ν) = C.weight μ ν`, and with
it a homomorphism from the group ring of the weight lattice to `k`.

* `CartanDatum.evalWeight C ζ ν`: the homomorphism `e^μ ↦ ζ ^ (μ | ν)`.
* `CartanDatum.evalWeight_apply`: the value of an element is the sum of its coefficients times
  the values of the character.
* `CartanDatum.evalWeight_weylAlternant`: the value of a Weyl alternant.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- The character `μ ↦ ζ ^ (μ | ν)` of the weight lattice given by an element `ν` of the root
lattice, as a homomorphism from the multiplicative copy of the weight lattice. -/
noncomputable def zpowWeightHom (ν : I →₀ ℤ) : Multiplicative (I → ℤ) →* k :=
  (Units.coeHom k).comp ((zpowersHom kˣ ζ).comp (AddMonoidHom.toMultiplicative
    { toFun := fun μ => C.weight μ ν
      map_zero' := by rw [weight_zero, AddMonoidHom.zero_apply]
      map_add' := fun μ μ' => by rw [weight_add, AddMonoidHom.add_apply] }))

/-- The character of the weight lattice given by `ν` sends `μ` to `ζ ^ (μ | ν)`. -/
theorem zpowWeightHom_apply (ν : I →₀ ℤ) (μ : I → ℤ) :
    C.zpowWeightHom ζ ν (Multiplicative.ofAdd μ) = ((ζ ^ C.weight μ ν : kˣ) : k) :=
  rfl

/-- The value of an element of the group ring of the weight lattice at the character
`μ ↦ ζ ^ (μ | ν)` given by an element `ν` of the root lattice: the homomorphism of rings that
sends `e^μ` to `ζ ^ (μ | ν)`. -/
noncomputable def evalWeight (ν : I →₀ ℤ) : AddMonoidAlgebra ℤ (I → ℤ) →ₐ[ℤ] k :=
  AddMonoidAlgebra.lift ℤ k (I → ℤ) (C.zpowWeightHom ζ ν)

/-- The value of a multiple of a basis element `e^μ`. -/
theorem evalWeight_single (ν : I →₀ ℤ) (μ : I → ℤ) (n : ℤ) :
    C.evalWeight ζ ν (AddMonoidAlgebra.single μ n) = (n : k) * ((ζ ^ C.weight μ ν : kˣ) : k) := by
  rw [evalWeight, AddMonoidAlgebra.lift_single, zpowWeightHom_apply, zsmul_eq_mul]

/-- The value of an element of the group ring at the character `μ ↦ ζ ^ (μ | ν)` is the sum of
its coefficients times the values of the character. -/
theorem evalWeight_apply (ν : I →₀ ℤ) (f : AddMonoidAlgebra ℤ (I → ℤ)) :
    C.evalWeight ζ ν f = ∑ᶠ μ : I → ℤ, (f.coeff μ : k) * ((ζ ^ C.weight μ ν : kˣ) : k) := by
  rw [evalWeight, AddMonoidAlgebra.lift_apply, Finsupp.sum,
    finsum_eq_sum_of_support_subset (s := f.coeff.support)]
  · exact Finset.sum_congr rfl fun μ _ => by rw [zpowWeightHom_apply, zsmul_eq_mul]
  · intro μ hμ
    rw [Function.mem_support] at hμ
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    rintro h
    rw [h, Int.cast_zero, zero_mul] at hμ
    exact hμ rfl

/-- The value of a Weyl alternant of a datum with finite Weyl group at the character
`μ ↦ ζ ^ (μ | ν)`: the alternating sum of the values `ζ ^ (w y | ν)`. -/
theorem evalWeight_weylAlternant [Finite C.weylGroup] (ν : I →₀ ℤ) (y : I → ℤ) :
    C.evalWeight ζ ν (C.weylAlternant y) =
      ∑ᶠ w : C.weylGroup, (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : k) *
        ((ζ ^ C.weight ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) ν : kˣ) : k) := by
  rw [weylAlternant, map_finsum _ (Set.toFinite _)]
  exact finsum_congr fun w => evalWeight_single C ζ ν _ _

end QuantumGroup.CartanDatum
