/-
The basis of the group of a surface with one boundary circle, in two halves.
-/
import Canon.Casson.Heegaard

/-!
# The two halves of the basis of the group of a surface

## Main statement

* `ComparisonTheorems.Walker.exists_basis_evenTerms_oddTerms`
-/

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

/-- The basis `a 0, b 0, a 1, …` of a free group with the `a i` and the `b i` apart. -/
theorem exists_basis_evenTerms_oddTerms {g : ℕ} {F : Type*} [Group F]
    (c : FreeGroupBasis (Fin (2 * g)) F) :
    ∃ B : FreeGroupBasis (Fin g ⊕ Fin g) F,
      evenTerms c = (fun i => B (Sum.inl i)) ∧ oddTerms c = fun i => B (Sum.inr i) := by
  let f : Fin g ⊕ Fin g → Fin (2 * g) :=
    Sum.elim (fun i => ⟨2 * i, by omega⟩) fun i => ⟨2 * i + 1, by omega⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun k => ?_⟩
    · rcases x with i | i <;> rcases y with j | j <;> simp [f, Fin.ext_iff] at h ⊢ <;> omega
    · rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
      · exact ⟨Sum.inl ⟨m, by omega⟩, Fin.ext hm.symm⟩
      · exact ⟨Sum.inr ⟨m, by omega⟩, Fin.ext hm.symm⟩
  exact ⟨c.reindex (Equiv.ofBijective f hf).symm, rfl, rfl⟩

end ComparisonTheorems.Walker
