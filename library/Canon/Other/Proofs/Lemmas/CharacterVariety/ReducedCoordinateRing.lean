import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterPoints
import Canon.Other.Proofs.Lemmas.CharacterVariety.EqualCharacters
import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Isomorphism

/-!
# A reduced character ring is the coordinate ring of the characters

For a finitely generated group an invariant function that vanishes at every representation is
nilpotent. So, when the character ring is reduced, sending it to its values at the characters is
an isomorphism onto the coordinate ring of the character variety.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {G : Type*} [Group G]

/-- An element of the representation algebra of a finitely generated group that vanishes at every
representation is nilpotent. -/
theorem isNilpotent_of_forall_evalRepresentation_eq_zero [Group.FG G] {f : representationRing G}
    (hf : ∀ ρ : G →* SL(2, ℂ), evalRepresentation ρ f = 0) : IsNilpotent f := by
  obtain ⟨n, a, ha⟩ : ∃ (n : ℕ) (a : Fin n → G), Subgroup.closure (Set.range a) = ⊤ := by
    obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 ‹Group.FG G›
    obtain ⟨n, a, rfl⟩ := hfin.fin_embedding
    exact ⟨n, a, hS⟩
  have := finiteType_representationRing ha
  have : IsJacobsonRing (representationRing G) := isJacobsonRing_of_finiteType (A := ℂ)
  rw [← mem_nilradical, nilradical, Ideal.radical_eq_jacobson, Ideal.jacobson, Submodule.mem_sInf]
  rintro m ⟨-, hm⟩
  obtain ⟨ψ, hψ⟩ := exists_algHom_le_ker (k := ℂ) hm.ne_top
  have h0 : ψ f = 0 := by
    rw [← representationEquiv.symm_apply_apply ψ]
    exact hf _
  by_contra hfm
  obtain ⟨y, hy⟩ := hm.exists_inv hfm
  obtain ⟨i, hi, hyi⟩ := hy
  have := congrArg ψ hyi
  simp [h0, hψ i hi] at this

/-- The values of an invariant function at the characters. -/
def characterValues : characterRing G →ₐ[ℂ] (characterVariety G → ℂ) :=
  AlgHom.pi fun χ => (evalRepresentation χ.2.choose).comp (characterRing G).val

theorem characterValues_traceElement (g : G) :
    characterValues (traceElement G g) = traceFunction G g :=
  funext fun χ => by
    change evalRepresentation χ.2.choose (universalMatrix G g).trace = χ.1 g
    rw [evalRepresentation_trace]
    exact congrFun χ.2.choose_spec g

/-- The trace elements generate the character ring. -/
theorem adjoin_range_traceElement :
    Algebra.adjoin ℂ (Set.range (traceElement G)) = ⊤ := by
  let π : MvPolynomial G ℂ →ₐ[ℂ] GroupSkeinAlgebra ℂ G :=
    Ideal.Quotient.mkₐ ℂ (Ideal.span (groupSkeinRelations ℂ G))
  have hsurj : Function.Surjective ((GroupSkein.toCharacterRing G).comp π) :=
    GroupSkein.toCharacterRing_surjective.comp Ideal.Quotient.mk_surjective
  rw [← (AlgHom.range_eq_top _).2 hsurj, ← Algebra.map_top, ← MvPolynomial.adjoin_range_X,
    AlgHom.map_adjoin, ← Set.range_comp]
  exact congrArg (fun f => Algebra.adjoin ℂ (Set.range f))
    (funext fun g => (GroupSkein.toCharacterRing_gen g).symm)

/-- The values at the characters of invariant functions make up the coordinate ring. -/
theorem range_characterValues :
    (characterValues : characterRing G →ₐ[ℂ] _).range = coordinateRing G := by
  rw [← Algebra.map_top, ← adjoin_range_traceElement, AlgHom.map_adjoin, coordinateRing,
    ← Set.range_comp]
  exact congrArg (fun f => Algebra.adjoin ℂ (Set.range f)) (funext characterValues_traceElement)

/-- A reduced character ring of a finitely generated group is the coordinate ring of the character
variety, each trace element going to the trace function. -/
theorem exists_equiv_coordinateRing [Group.FG G] [IsReduced (characterRing G)] :
    ∃ e : characterRing G ≃ₐ[ℂ] coordinateRing G,
      ∀ g, (e (traceElement G g)).1 = traceFunction G g := by
  have hinj : Function.Injective (characterValues : characterRing G →ₐ[ℂ] _) :=
    (injective_iff_map_eq_zero _).2 fun f hf => by
      refine (?_ : IsNilpotent f).eq_zero
      have h0 : ∀ ρ : G →* SL(2, ℂ), evalRepresentation ρ (f : representationRing G) = 0 := by
        intro ρ
        have hχ := congrFun hf ⟨character ρ, Set.mem_range_self ρ⟩
        refine Eq.trans (evalRepresentation_eq_of_character_eq (fun g => ?_) f.2) hχ
        exact (congrFun (Set.mem_range_self (f := character (R := ℂ)) ρ).choose_spec g).symm
      obtain ⟨n, hn⟩ := isNilpotent_of_forall_evalRepresentation_eq_zero h0
      exact ⟨n, Subtype.ext hn⟩
  refine ⟨(AlgEquiv.ofInjective _ hinj).trans (Subalgebra.equivOfEq _ _ range_characterValues),
    fun g => ?_⟩
  exact characterValues_traceElement g

end Canon.CharacterVariety

end
