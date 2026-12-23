/-
Expansions of invariant elements of the group ring of the weight lattice in Weyl characters.
-/
import Canon.Lemmas.RootSystem.WeylMultiplicity
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Expansions in Weyl characters

In finite type the Weyl characters of the dominant weights are a basis of the invariants of the
Weyl group in the group ring of the weight lattice.  So the image of a Weyl character under the
endomorphism `e^ν ↦ e^(m ν)`, the Adams operation on formal characters, is a combination of Weyl
characters with uniquely determined integers as coefficients.

## Main results

* `CartanDatum.IsFiniteType.exists_eq_sum_smul_weylCharacter`: an invariant element is a
  combination of Weyl characters of dominant weights.
* `CartanDatum.IsFiniteType.eq_of_sum_smul_weylCharacter_eq`: the combination is unique.
* `CartanDatum.IsFiniteType.existsUnique_mapDomain_nsmul_weylCharacter_eq_sum`: the expansion of
  `e^ν ↦ e^(m ν)` applied to a Weyl character.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- In finite type an element of the group ring of the weight lattice that is invariant under the
Weyl group is a combination of the Weyl characters of dominant weights. -/
theorem IsFiniteType.exists_eq_sum_smul_weylCharacter (hC : C.IsFiniteType)
    {E : AddMonoidAlgebra ℤ (I → ℤ)}
    (hE : ∀ w : C.weylGroup,
      AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) E = E) :
    ∃ c : (I → ℤ) →₀ ℤ, (∀ μ ∈ c.support, C.IsDominant μ) ∧
      E = c.sum fun μ a => a • C.weylCharacter μ := by
  classical
  set P := E * C.weylAlternant C.rho with hP
  have hskew : ∀ w : C.weylGroup, ∀ μ : I → ℤ,
      P.coeff ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) μ) =
        ((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) * P.coeff μ :=
    fun w μ => coeff_apply_of_mapDomain_eq w (by
      rw [hP, AddMonoidAlgebra.mapDomain_mul, hE, mapDomain_weylAlternant, mul_smul_comm]) μ
  set T := P.coeff.support.filter fun ν => ∀ i, 0 < ν i with hT
  have hexp := hC.eq_sum_coeff_smul_weylAlternant hskew T
    (fun ν hν => (Finset.mem_filter.1 hν).2) fun ν hν hνT =>
      Finsupp.notMem_support_iff.1 fun h => hνT (Finset.mem_filter.2 ⟨h, hν⟩)
  refine ⟨∑ ν ∈ T, Finsupp.single (ν - C.rho) (P.coeff ν), ?_, ?_⟩
  · intro μ hμ
    obtain ⟨ν, hν, hμν⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hμ)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hμν)]
    intro i
    have h := (Finset.mem_filter.1 hν).2 i
    simp only [Pi.sub_apply, rho]
    omega
  · rw [← Finsupp.sum_finsetSum_index (h := fun μ a => a • C.weylCharacter μ)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    simp only [zero_smul, Finsupp.sum_single_index]
    apply mul_left_cancel₀ hC.weylAlternant_rho_ne_zero
    rw [Finset.mul_sum, mul_comm, ← hP]
    refine hexp.trans (Finset.sum_congr rfl fun ν _ => ?_)
    rw [mul_smul_comm, hC.weylAlternant_rho_mul_weylCharacter, sub_add_cancel]

/-- In finite type the coefficients of a combination of the Weyl characters of dominant weights
are determined by the combination. -/
theorem IsFiniteType.eq_of_sum_smul_weylCharacter_eq (hC : C.IsFiniteType)
    {c c' : (I → ℤ) →₀ ℤ} (hc : ∀ μ ∈ c.support, C.IsDominant μ)
    (hc' : ∀ μ ∈ c'.support, C.IsDominant μ)
    (h : (c.sum fun μ a => a • C.weylCharacter μ) = c'.sum fun μ a => a • C.weylCharacter μ) :
    c = c' := by
  classical
  rw [← sub_eq_zero]
  by_contra hne
  obtain ⟨z, hz⟩ := Finsupp.support_nonempty_iff.2 hne
  refine Finsupp.mem_support_iff.1 hz
    (hC.eq_zero_of_sum_smul_weylCharacter_eq_zero (c - c').support (fun μ hμ => ?_) _ ?_ hz)
  · rcases Finset.mem_union.1 (Finsupp.support_sub hμ) with h | h
    exacts [hc μ h, hc' μ h]
  · change ((c - c').sum fun μ a => a • C.weylCharacter μ) = 0
    rw [Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _, h, sub_self]

/-- In finite type the image of a Weyl character under `e^ν ↦ e^(m ν)`, the `m`-th Adams
operation on formal characters, has exactly one expansion in the Weyl characters of dominant
weights. -/
theorem IsFiniteType.existsUnique_mapDomain_nsmul_weylCharacter_eq_sum (hC : C.IsFiniteType)
    (m : ℕ) (x : I → ℤ) :
    ∃! c : (I → ℤ) →₀ ℤ, (∀ μ ∈ c.support, C.IsDominant μ) ∧
      AddMonoidAlgebra.mapDomain (fun ν : I → ℤ => m • ν) (C.weylCharacter x) =
        c.sum fun μ a => a • C.weylCharacter μ := by
  obtain ⟨c, hc, hcE⟩ := hC.exists_eq_sum_smul_weylCharacter
    (E := AddMonoidAlgebra.mapDomain (fun ν : I → ℤ => m • ν) (C.weylCharacter x)) fun w => by
      conv_rhs => rw [← mapDomain_weylCharacter C w x]
      apply AddMonoidAlgebra.coeff_injective
      simp only [AddMonoidAlgebra.coeff_mapDomain, ← Finsupp.mapDomain_comp]
      congr 1
      funext ν
      exact map_nsmul _ m ν
  exact ⟨c, ⟨hc, hcE⟩, fun c' hc' =>
    hC.eq_of_sum_smul_weylCharacter_eq hc'.1 hc (hc'.2.symm.trans hcE)⟩

end CartanDatum

end QuantumGroup
