import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Other.Proofs.Lemmas.QuantumGroup.AdjointCharacter
import Canon.Published3.RootSystem.AdjointCharacter

/-!
# The character of the adjoint representation

The proofs add up `e^β` and `e^(-β)` over the positive roots `β` of a datum of finite type; the
official character adds up `e^β` over all roots. Every Cartan datum of the proofs is
`QuantumGroup.CartanDatum.toOther C` for exactly one official Cartan datum `C`.

## Main results

* `Published3.Links.RootCharacter.adjointCharacter_eq`: the characters agree.
-/

open QuantumGroup Set

namespace Published3.Links.RootCharacter

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The weight of an element of the root lattice. -/
theorem rootHom_eq (β : I →₀ ℤ) : C.toOther.weightLattice.rootHom β = C.toWeight β := by
  funext k
  simp [Canon.RootDatum.rootHom, Canon.CartanDatum.weightLattice, CartanDatum.toWeight,
    CartanDatum.simpleRoot, Finsupp.linearCombination_apply, Finsupp.sum_fintype, mul_comm]

variable {C}

/-- A datum of finite type in the proofs is one of finite type. -/
theorem isFiniteType (h : C.toOther.IsFiniteType) : C.IsFiniteType := fun β hβ => by
  have h0 : Finsupp.equivFunOnFinite.symm β ≠ 0 := fun e => hβ (by
    simpa using congrArg (fun x : I →₀ ℤ => ⇑x) e)
  simpa [CartanDatum.form_toOther_self] using h.2 _ h0

/-- The roots are the positive roots and their opposites. -/
theorem roots_eq (h : C.toOther.IsFiniteType) :
    C.roots = (fun β : I →₀ ℤ => ⇑β) '' C.toOther.positiveRoots ∪
      (fun β : I →₀ ℤ => ⇑(-β)) '' C.toOther.positiveRoots := by
  ext β
  constructor
  · intro hβ
    rcases (isFiniteType h).nonneg_or_nonpos_of_mem_roots hβ with h0 | h0
    · exact .inl ⟨Finsupp.equivFunOnFinite.symm β, C.mem_positiveRoots_toOther.2 ⟨hβ, h0⟩, rfl⟩
    · exact .inr ⟨Finsupp.equivFunOnFinite.symm (-β), C.mem_positiveRoots_toOther.2
        ⟨CartanDatum.neg_mem_roots hβ, neg_nonneg.2 h0⟩, neg_neg β⟩
  · rintro (⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩)
    · exact (C.mem_positiveRoots_toOther.1 hβ).1
    · exact CartanDatum.neg_mem_roots (C.mem_positiveRoots_toOther.1 hβ).1

/-- **The characters agree.** -/
theorem adjointCharacter_eq (h : C.toOther.IsFiniteType) :
    h.adjointCharacter = adjointCharacter C := by
  have hfin := h.finite_positiveRoots
  have hinj : Function.Injective fun β : I →₀ ℤ => ⇑(-β) :=
    DFunLike.coe_injective.comp neg_injective
  have hd : Disjoint ((fun β : I →₀ ℤ => ⇑β) '' C.toOther.positiveRoots)
      ((fun β : I →₀ ℤ => ⇑(-β)) '' C.toOther.positiveRoots) := by
    rw [Set.disjoint_left]
    rintro _ ⟨β, hβ, rfl⟩ ⟨γ, hγ, e⟩
    obtain rfl : -γ = β := DFunLike.coe_injective e
    exact Canon.CartanDatum.ne_zero_of_mem_positiveRoots hγ
      (le_antisymm (neg_nonneg.1 hβ.2) hγ.2)
  rw [adjointCharacter, roots_eq h, finsum_mem_union hd (hfin.image _) (hfin.image _),
    finsum_mem_image DFunLike.coe_injective.injOn, finsum_mem_image hinj.injOn,
    ← finsum_mem_add_distrib hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Canon.CartanDatum.IsFiniteType.adjointCharacter]
  simp [rootHom_eq, CartanDatum.toWeight_neg, AddMonoidAlgebra.smul_single]

end Published3.Links.RootCharacter
