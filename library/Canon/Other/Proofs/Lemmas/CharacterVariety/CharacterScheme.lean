/-
Points of the character scheme and characters.
-/
import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterPoints
import Canon.Other.Proofs.Lemmas.CharacterVariety.EqualCharacters

/-!
# The set of characters is the set of points of the character scheme

For every group two representations give the same point of the character scheme exactly when their
characters agree; for a finitely generated group every point arises, so that characters and points
of the character scheme correspond.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

universe u

variable {G : Type u} [Group G]

/-- Two representations give the same point of the character scheme iff their characters agree. -/
theorem characterPoint_eq_iff (ρ ρ' : G →* SL(2, ℂ)) :
    characterPoint ρ = characterPoint ρ' ↔ character ρ = character ρ' := by
  refine ⟨fun h => funext fun g => ?_, fun h =>
    AlgHom.ext fun f => evalRepresentation_eq_of_character_eq (congrFun h) f.2⟩
  have := DFunLike.congr_fun h (traceElement G g)
  simpa [characterPoint, traceElement, evalRepresentation_trace, character] using this

/-- Every point of the character scheme of a finitely generated group comes from a
representation. -/
theorem characterPoint_surjective [Group.FG G] :
    Function.Surjective (characterPoint : (G →* SL(2, ℂ)) → (characterRing G →ₐ[ℂ] ℂ)) := by
  obtain ⟨n, a, ha⟩ : ∃ (n : ℕ) (a : Fin n → G), Subgroup.closure (Set.range a) = ⊤ := by
    obtain ⟨S, hS⟩ := Group.fg_iff'.mp ‹Group.FG G›
    obtain ⟨T, -, hT⟩ := hS
    refine ⟨T.card, fun i => (T.equivFin.symm i).1, ?_⟩
    rw [← hT]
    congr 1
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (T.equivFin.symm i).2,
      fun hx => ⟨T.equivFin ⟨x, hx⟩, by simp⟩⟩
  intro φ
  obtain ⟨ρ, hρ⟩ := exists_evalRepresentation_eq ha le_rfl (trace_universalMatrix_mem G) φ
  exact ⟨ρ, AlgHom.ext hρ⟩

/-- The points of the character scheme of a finitely generated group are its characters. -/
theorem exists_equiv_characterVariety [Group.FG G] :
    ∃ e : characterVariety G ≃ (characterRing G →ₐ[ℂ] ℂ),
      ∀ ρ : G →* SL(2, ℂ), e ⟨character ρ, Set.mem_range_self ρ⟩ = characterPoint ρ := by
  let f : characterVariety G → (characterRing G →ₐ[ℂ] ℂ) := fun χ => characterPoint χ.2.choose
  have hf : ∀ ρ : G →* SL(2, ℂ), f ⟨character ρ, Set.mem_range_self ρ⟩ = characterPoint ρ :=
    fun ρ => (characterPoint_eq_iff _ _).mpr
      (Set.mem_range_self (f := character (R := ℂ)) ρ).choose_spec
  refine ⟨Equiv.ofBijective f ⟨?_, fun φ => ?_⟩, hf⟩
  · rintro ⟨_, ρ, rfl⟩ ⟨_, ρ', rfl⟩ h
    rw [hf, hf, characterPoint_eq_iff] at h
    exact Subtype.ext h
  · obtain ⟨ρ, rfl⟩ := characterPoint_surjective φ
    exact ⟨_, hf ρ⟩

end Canon.CharacterVariety
