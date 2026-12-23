import Canon.Other.Proofs.Lemmas.CharacterVariety.UniversalProperty
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The representation algebra of isomorphic groups

An isomorphism of groups carries the representation algebra, its invariant subalgebra and their
reducedness along.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {G H : Type*} [Group G] [Group H]

/-- The isomorphism of representation algebras that an isomorphism of groups induces. -/
def representationRingCongr (e : G ≃* H) : representationRing G ≃ₐ[ℂ] representationRing H :=
  AlgEquiv.ofAlgHom (evalRepresentation ((universalRepresentation H).comp e.toMonoidHom))
    (evalRepresentation ((universalRepresentation G).comp e.symm.toMonoidHom))
    (map_universalRepresentation_injective fun g => by
      simp [map_comp_apply, map_evalRepresentation]
      rfl)
    (map_universalRepresentation_injective fun g => by
      simp [map_comp_apply, map_evalRepresentation]
      rfl)

/-- Evaluating after the isomorphism is evaluating the representation composed with it. -/
theorem evalRepresentation_representationRingCongr {R : Type*} [CommRing R] [Algebra ℂ R]
    (e : G ≃* H) (ρ : H →* SL(2, R)) (f : representationRing G) :
    evalRepresentation ρ (representationRingCongr e f) =
      evalRepresentation (ρ.comp e.toMonoidHom) f := by
  refine DFunLike.congr_fun (?_ : (evalRepresentation ρ).comp
    (evalRepresentation ((universalRepresentation H).comp e.toMonoidHom)) = _) f
  refine map_universalRepresentation_injective fun g => ?_
  simp only [map_comp_apply, map_evalRepresentation, MonoidHom.comp_apply]

/-- Reducedness of the representation algebra does not depend on the presentation of the group. -/
theorem isReduced_representationRing_of_mulEquiv (e : G ≃* H)
    [IsReduced (representationRing G)] : IsReduced (representationRing H) :=
  isReduced_of_injective (representationRingCongr e).symm (representationRingCongr e).symm.injective

/-- The isomorphism commutes with conjugation. -/
theorem representationRingCongr_conjugationAction (e : G ≃* H) (A : SL(2, ℂ))
    (f : representationRing G) :
    representationRingCongr e (conjugationAction G A f) =
      conjugationAction H A (representationRingCongr e f) := by
  refine DFunLike.congr_fun (?_ : (representationRingCongr e).toAlgHom.comp
    (conjugationAction G A) = (conjugationAction H A).comp (representationRingCongr e).toAlgHom) f
  refine map_universalRepresentation_injective fun g => ?_
  simp only [map_comp_apply, map_conjugationAction, map_mul, map_inv, map_algebraMap]
  simp only [representationRingCongr, AlgEquiv.toAlgHom_ofAlgHom, map_evalRepresentation,
    MonoidHom.comp_apply, map_conjugationAction]

/-- An isomorphism of groups embeds the character ring of one in that of the other. -/
theorem exists_injective_characterRing_of_mulEquiv (e : G ≃* H) :
    ∃ φ : characterRing H →ₐ[ℂ] characterRing G, Function.Injective φ := by
  have hmem : ∀ f : characterRing H,
      (representationRingCongr e).symm (f : representationRing H) ∈ characterRing G := fun f => by
    rw [mem_characterRing]
    refine fun A => (representationRingCongr e).injective ?_
    rw [representationRingCongr_conjugationAction, AlgEquiv.apply_symm_apply,
      (mem_characterRing H).1 f.2]
  exact ⟨((representationRingCongr e).symm.toAlgHom.comp (characterRing H).val).codRestrict
      (characterRing G) hmem,
    fun a b h => Subtype.ext ((representationRingCongr e).symm.injective (congrArg Subtype.val h))⟩

/-- Reducedness of the character ring does not depend on the presentation of the group. -/
theorem isReduced_characterRing_of_mulEquiv (e : G ≃* H) [IsReduced (characterRing G)] :
    IsReduced (characterRing H) :=
  let ⟨φ, hφ⟩ := exists_injective_characterRing_of_mulEquiv e
  isReduced_of_injective φ hφ

end Canon.CharacterVariety

end
