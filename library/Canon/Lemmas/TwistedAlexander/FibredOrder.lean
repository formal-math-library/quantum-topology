import Canon.TwistedAlexander.Divisibility
import Canon.Lemmas.LaurentPolynomial.FreeOrder
import Canon.Lemmas.TwistedAlexander.IntegerHom
import Canon.Lemmas.TwistedAlexander.RegularKernel
import Canon.Lemmas.TwistedAlexander.RestrictScalars
import Canon.Lemmas.TwistedAlexander.CyclicOrbits

/-!
# The twisted Alexander polynomial of a group whose class has a kernel of finite rank

Let `φ : π → ℤ` be a non-trivial homomorphism and `α : π → G` a surjection onto a finite group.
Write `φ'` for the restriction of `φ` to the kernel of `α`, of divisibility `d'`.  If the
abelianisation of the kernel of `φ'` is free of finite rank `r`, the twisted Alexander module
`H₁(π; ℤ[G][t^{±1}])` is, as an abelian group, free of rank `d' r`, and the twisted Alexander
polynomial of `π` for `ℤ[G]` has a representative that is monic of breadth `d' r`.

## Main statements

* `TwistedAlexanderB.exists_basis_T_tmul_one`: the elements `t^j ⊗ 1` form a basis of
  `ℤ[t^{±1}] ⊗ ℤ` over `ℤ`.
* `TwistedAlexanderB.free_finite_finrank_groupModule_trivial`: for a non-trivial `ψ : Γ → ℤ` of
  divisibility `d` whose kernel has free abelianisation of finite rank `r`, the abelian group
  `H₁(Γ; ℤ[t^{±1}])` is free of rank `d r`.
* `TwistedAlexanderB.exists_isGroupPolynomial_isMonic_breadth`: the monic representative.
-/

open scoped LaurentPolynomial TensorProduct

namespace TwistedAlexanderB

/-- The abelian group `ℤ[t^{±1}] ⊗ ℤ` is free on the elements `t^j ⊗ 1`, `j` an integer. -/
theorem exists_basis_T_tmul_one :
    ∃ b : Module.Basis ℤ ℤ (ℤ[T;T⁻¹] ⊗[ℤ] ℤ),
      ∀ j : ℤ, b j = (LaurentPolynomial.T j : ℤ[T;T⁻¹]) ⊗ₜ[ℤ] (1 : ℤ) := by
  let e : ℤ[T;T⁻¹] ⊗[ℤ] ℤ ≃+ (ℤ →₀ ℤ) :=
    (TensorProduct.rid ℤ ℤ[T;T⁻¹]).toAddEquiv.trans AddMonoidAlgebra.coeffAddEquiv
  refine ⟨Module.Basis.ofRepr e.toIntLinearEquiv, fun j => ?_⟩
  have h : e ((LaurentPolynomial.T j : ℤ[T;T⁻¹]) ⊗ₜ[ℤ] (1 : ℤ)) = Finsupp.single j 1 := by
    change AddMonoidAlgebra.coeffAddEquiv (TensorProduct.rid ℤ ℤ[T;T⁻¹] _) = _
    rw [TensorProduct.rid_tmul, one_smul]
    rfl
  rw [← Module.Basis.repr_symm_single_one, ← h]
  exact e.symm_apply_apply _

/-- Let `ψ : Γ → ℤ` be a non-trivial homomorphism of divisibility `d` whose kernel has free
abelianisation of finite rank `r`.  Then `H₁(Γ; ℤ[t^{±1}])`, with `Γ` acting on `ℤ[t^{±1}]`
through `ψ`, is as an abelian group free of rank `d r`: the action permutes the basis `t^j ⊗ 1`
of the coefficients by `j ↦ j + ψ(g)`, and the homology groups do not depend on the ring of
scalars. -/
theorem free_finite_finrank_groupModule_trivial {Γ : Type} [Group Γ]
    (ψ : Γ →* Multiplicative ℤ) (hψ : ψ ≠ 1)
    [Module.Free ℤ (Additive (Abelianization ↥ψ.ker))]
    [Module.Finite ℤ (Additive (Abelianization ↥ψ.ker))] :
    Module.Free ℤ (groupModule ψ (Representation.trivial ℤ Γ ℤ) 1) ∧
      Module.Finite ℤ (groupModule ψ (Representation.trivial ℤ Γ ℤ) 1) ∧
      Module.finrank ℤ (groupModule ψ (Representation.trivial ℤ Γ ℤ) 1) =
        ψ.divisibility * Module.finrank ℤ (Additive (Abelianization ↥ψ.ker)) := by
  obtain ⟨b, hb⟩ := exists_basis_T_tmul_one
  let ρ := coefficientRep ψ (Representation.trivial ℤ Γ ℤ)
  let ρ' : Representation ℤ Γ (ℤ[T;T⁻¹] ⊗[ℤ] ℤ) :=
    { toFun := fun g => (ρ g).toAddMonoidHom.toIntLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  have hρ : ∀ g a, ρ' g a = ρ g a := fun _ _ => rfl
  obtain ⟨e⟩ := nonempty_groupHomology_addEquiv_restrictScalars ρ ρ' hρ 1
  obtain ⟨hfree, hfin, hrank⟩ := free_finite_finrank_groupHomology_one_of_basis ψ hψ ρ' b
    (fun g j => by
      rw [hρ, hb, hb, coefficientRep_apply_tmul, ← LaurentPolynomial.T_add, add_comm]
      rfl)
  let e' : groupModule ψ (Representation.trivial ℤ Γ ℤ) 1 ≃ₗ[ℤ] groupHomology (Rep.of ρ') 1 :=
    e.toIntLinearEquiv
  exact ⟨Module.Free.of_equiv e'.symm, Module.Finite.equiv e'.symm, by rw [e'.finrank_eq, hrank]⟩

/-- Let `φ : π → ℤ` be a non-trivial homomorphism and `α : π → G` a surjection onto a finite
group.  If the kernel of the restriction of `φ` to the kernel of `α` has free abelianisation of
finite rank `r`, then the twisted Alexander polynomial of `π` for `ℤ[G]` has a representative that
is monic of breadth `d' r`, where `d'` is the divisibility of that restriction: by Shapiro's lemma
the module is `H₁(ker α; ℤ[t^{±1}])`, which is free of rank `d' r` as an abelian group, and the
characteristic polynomial of `t` on it is an order. -/
theorem exists_isGroupPolynomial_isMonic_breadth {π : Type} [Group π]
    (φ : π →* Multiplicative ℤ) (hφ : φ ≠ 1) {G : Type} [Group G] [Finite G] (α : π →* G)
    (hα : Function.Surjective α)
    [Module.Free ℤ (Additive (Abelianization ↥(φ.comp α.ker.subtype).ker))]
    [Module.Finite ℤ (Additive (Abelianization ↥(φ.comp α.ker.subtype).ker))] :
    ∃ Δ : ℤ[T;T⁻¹], IsGroupPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
      Δ.IsMonic ∧ Δ.breadth = ((φ.comp α.ker.subtype).divisibility *
        Module.finrank ℤ (Additive (Abelianization ↥(φ.comp α.ker.subtype).ker)) : ℕ) := by
  obtain ⟨e⟩ := nonempty_groupModule_leftRegular_linearEquiv φ α hα 1
  obtain ⟨hfree, hfin, hrank⟩ := free_finite_finrank_groupModule_trivial
    (φ.comp α.ker.subtype) (comp_subtype_ne_one hφ α.ker)
  obtain ⟨Δ, hΔ, hmonic, hbreadth⟩ := exists_isOrderB_isMonic_breadth_of_free
    (groupModule (φ.comp α.ker.subtype) (Representation.trivial ℤ ↥α.ker ℤ) 1)
  exact ⟨Δ, Module.IsOrderB.map_linearEquiv e.symm hΔ, hmonic, by rw [hbreadth, hrank]⟩

end TwistedAlexanderB
