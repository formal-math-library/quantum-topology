import Canon.Lemmas.Port.CharacterVariety.UniversalProperty
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The representation algebra of isomorphic groups

An isomorphism of groups carries the representation algebra, its invariant subalgebra and their
reducedness along.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Port.CharacterVariety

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

end Port.CharacterVariety

end
