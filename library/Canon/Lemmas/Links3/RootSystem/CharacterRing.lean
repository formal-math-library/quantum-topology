/-
The Weyl characters as a basis of the invariants of the Weyl group.
-/
import Canon.Lemmas.RootSystem.AdamsExpansion
import Canon.Published3.RootSystem.CharacterRing

/-!
# The Weyl characters in the character ring

* `Published3.mem_characterRing`: the elements of the character ring.
* `Published3.weylCharacter_mem_characterRing`: the Weyl characters belong to it.
* `Published3.linearIndependent_weylCharacter`, `Published3.top_le_span_weylCharacter`: in finite
  type those of the dominant weights are a basis of it.
-/

namespace Published3

open QuantumGroup

variable {I : Type*}

/-- The character ring consists of the elements that are invariant under the Weyl group. -/
theorem mem_characterRing {C : CartanDatum I} {E : AddMonoidAlgebra ℤ (I → ℤ)} :
    E ∈ characterRing C ↔
      ∀ w : C.weylGroup, AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) E = E := by
  simp only [characterRing, Subring.mem_iInf]
  rfl

/-- The Weyl characters belong to the character ring. -/
theorem weylCharacter_mem_characterRing (C : CartanDatum I) (x : I → ℤ) :
    C.weylCharacter x ∈ characterRing C :=
  mem_characterRing.2 fun w => CartanDatum.mapDomain_weylCharacter C w x

variable [Fintype I] {C : CartanDatum I}

/-- In finite type the Weyl characters of the dominant weights are linearly independent. -/
theorem linearIndependent_weylCharacter (hC : C.IsFiniteType) :
    LinearIndependent ℤ fun x : {x : I → ℤ // C.IsDominant x} =>
      (⟨C.weylCharacter x, weylCharacter_mem_characterRing C x⟩ : characterRing C) := by
  classical
  rw [linearIndependent_iff']
  intro s g h i hi
  have h1 := hC.eq_zero_of_sum_smul_weylCharacter_eq_zero (s.map (.subtype _))
    (fun z hz => Finset.property_of_mem_map_subtype s hz)
    (fun z => if hz : C.IsDominant z then g ⟨z, hz⟩ else 0) (by
      rw [Finset.sum_map]
      simpa [Subtype.prop] using congrArg (characterRing C).subtype h) (Finset.mem_map_of_mem _ hi)
  simpa [i.2] using h1

/-- In finite type the Weyl characters of the dominant weights span the character ring. -/
theorem top_le_span_weylCharacter (hC : C.IsFiniteType) :
    ⊤ ≤ Submodule.span ℤ (Set.range fun x : {x : I → ℤ // C.IsDominant x} =>
      (⟨C.weylCharacter x, weylCharacter_mem_characterRing C x⟩ : characterRing C)) := by
  rintro ⟨E, hE⟩ -
  obtain ⟨c, hc, rfl⟩ := hC.exists_eq_sum_smul_weylCharacter (mem_characterRing.1 hE)
  have h : (⟨c.sum fun μ a => a • C.weylCharacter μ, hE⟩ : characterRing C) =
      ∑ μ ∈ c.support, c μ • ⟨C.weylCharacter μ, weylCharacter_mem_characterRing C μ⟩ := by
    refine Subtype.ext ?_
    simp [Finsupp.sum]
  rw [h]
  exact Submodule.sum_mem _ fun μ hμ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨μ, hc μ hμ⟩, rfl⟩)

end Published3
