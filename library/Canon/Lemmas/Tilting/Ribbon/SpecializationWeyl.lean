/-
The specialization of the lattice of an integrable highest weight module is the Weyl module.
-/
import Canon.Lemmas.Tilting.Ribbon.SpecializationWeylMap
import Canon.Lemmas.Tilting.Ribbon.SpecializationWeylBijective

/-!
# The specialization of the lattice `V_A'(n)` is the Weyl module

Let `V(n)` be the integrable highest weight module of the generic quantum group of a Cartan datum
of finite type and `V_A'(n) = U_A' v_n` its lattice over Lusztig's form `U_A'`,
`A' = ℚ[q, q⁻¹]`.  For a commutative `ℚ`-algebra `B` and a unit `ζ` of `B`, the specialization
`B ⊗_A' V_A'(n)` is the Weyl module of highest weight `n` of the restricted quantum group at `ζ`.

* `Tilting.nonempty_specialization_rationalWeyl_equiv`: the specialization of `V_A'(n)` is
  isomorphic to the Weyl module, as modules over the restricted quantum group.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- The specialization at `ζ` of the lattice `V_A'(n)` of the integrable highest weight module
`V(n)` is isomorphic to the Weyl module of highest weight `n` at `ζ`, as modules over the
restricted quantum group: the map `c ⊗ w ↦ c ⊗ x`, for corresponding vectors `w` of the lattice of
the Weyl module and `x` of `V_A'(n)`, is linear over the restricted quantum group and carries a
basis to a basis. -/
theorem nonempty_specialization_rationalWeyl_equiv [Fintype I] (hC : C.IsFiniteType)
    (n : I → ℕ) :
    Nonempty (Specialization C B ζ (RationalWeyl C n)
      ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ]
        WeylModule C B ζ (fun i => (n i : ℤ))) := by
  obtain ⟨e, Φ, he, hΦ⟩ := exists_linearMap_weylModule_specialization C B ζ hC n
  exact ⟨(LinearEquiv.ofBijective Φ (bijective_of_forall_tmul_eq_mk C hC n B ζ e he Φ hΦ)).symm⟩

end Tilting
