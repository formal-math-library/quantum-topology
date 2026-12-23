import Canon.Lemmas.Links3.Proofs.QuantumGroup.SpecialisationWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylTopWeight
import Canon.Published3.QuantumGroup.MaximalWeight

/-!
# Maximal weights at a value of the parameter

For a Cartan datum of finite type the maximal weights of a module over the specialisation of
Lusztig's form are those of the representation of the restricted quantum group.

## Main result

* `Published3.Links.MaximalWeight.isMaximalWeight_iff`
-/

open QuantumGroup

namespace Published3.Links.MaximalWeight

variable {I : Type} [Fintype I] (C : CartanDatum I) {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  (ζ : kˣ) (V : Type*) [AddCommGroup V] [Module k V]
  [Module (Canon.LusztigSpecialisation C.toOther ζ) V]
  [IsScalarTower k (Canon.LusztigSpecialisation C.toOther ζ) V]

/-- **The maximal weights** agree, for a Cartan datum of finite type. -/
theorem isMaximalWeight_iff (hC : C.IsFiniteType) (x : I → ℤ) :
    Canon.LusztigSpecialisation.IsMaximalWeight C.toOther ζ V x ↔
      IsMaximalWeight (RestrictedUq.otherRep C ζ V) x := by
  have hinj := (C.isFiniteType_toOther hC).rootHom_injective
  simp only [IsMaximalWeight, ← SpecialisationWeights.weightSpace_eq,
    Canon.LusztigSpecialisation.IsMaximalWeight, C.mem_closure_range_simpleRoot_iff]
  refine and_congr_right fun _ => ⟨fun h y hy ⟨β, hβ, e⟩ => ?_, fun h η hη hne => ?_⟩
  · obtain ⟨η, rfl⟩ := Finsupp.equivFunOnFinite.surjective β
    have hy' : y = x + C.toOther.weightLattice.rootHom η := by
      rw [C.rootHom_weightLattice_toOther, ← sub_eq_iff_eq_add']
      exact e
    by_cases hη : η = 0
    · rw [hy', hη, map_zero, add_zero]
    · exact absurd (h η hβ hη) (hy' ▸ hy)
  · by_contra hb
    have h1 := h _ hb ⟨η, hη, by rw [add_sub_cancel_left, C.rootHom_weightLattice_toOther]⟩
    exact hne (hinj ((add_eq_left.1 h1).trans (map_zero _).symm))

end Published3.Links.MaximalWeight
