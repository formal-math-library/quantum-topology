/-
Simplicial complexes given by a finite list of facets, and two small examples.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.DeriveFintype

/-!
# Complexes spanned by facets

Support for the tests of normal surface theory: the complex on `Fin n` spanned by a finite set of
vertex sets, the complex of two tetrahedra glued along a triangle, and the description of their
tetrahedra.
-/

namespace NormalSurface

variable {n : ℕ}

/-- The simplicial complex on `Fin n` spanned by the vertex sets in `𝒯`: its faces are the
nonempty sets of vertices that are contained in a member of `𝒯` or consist of one vertex. -/
def facetComplex (𝒯 : Finset (Finset (Fin n))) : AbstractSimplicialComplex (Fin n) where
  faces := {s | s.Nonempty ∧ ((∃ t ∈ 𝒯, s ⊆ t) ∨ ∃ v, s = {v})}
  isRelLowerSet_faces := by
    rintro s ⟨hs, h⟩
    refine ⟨hs, fun b hb hbne => ⟨hbne, ?_⟩⟩
    rcases h with ⟨t, ht, hst⟩ | ⟨v, rfl⟩
    · exact Or.inl ⟨t, ht, hb.trans hst⟩
    · rcases Finset.subset_singleton_iff.mp hb with rfl | rfl
      · exact absurd hbne (by simp)
      · exact Or.inr ⟨v, rfl⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, Or.inr ⟨v, rfl⟩⟩

/-- Membership in the complex spanned by `𝒯`. -/
theorem mem_facetComplex {𝒯 : Finset (Finset (Fin n))} {s : Finset (Fin n)} :
    s ∈ facetComplex 𝒯 ↔ s.Nonempty ∧ ((∃ t ∈ 𝒯, s ⊆ t) ∨ ∃ v, s = {v}) :=
  Iff.rfl

/-- If all members of `𝒯` have four vertices, the tetrahedra of the complex spanned by `𝒯` are
the members of `𝒯`. -/
theorem mem_facetComplex_card_four {𝒯 : Finset (Finset (Fin n))}
    (h𝒯 : ∀ t ∈ 𝒯, t.card = 4) {s : Finset (Fin n)} :
    s ∈ facetComplex 𝒯 ∧ s.card = 4 ↔ s ∈ 𝒯 := by
  constructor
  · rintro ⟨⟨-, ⟨t, ht, hst⟩ | ⟨v, rfl⟩⟩, hs⟩
    · have : s = t := Finset.eq_of_subset_of_card_le hst (by rw [h𝒯 t ht, hs])
      exact this ▸ ht
    · simp at hs
  · intro hs
    have h4 := h𝒯 s hs
    exact ⟨⟨Finset.card_pos.mp (by omega), Or.inl ⟨s, hs, subset_rfl⟩⟩, h4⟩

/-- Two tetrahedra `{0, 1, 2, 3}` and `{1, 2, 3, 4}` glued along the triangle `{1, 2, 3}`: a
triangulated ball. -/
def twoTetrahedra : AbstractSimplicialComplex (Fin 5) :=
  facetComplex {{0, 1, 2, 3}, {1, 2, 3, 4}}

/-- The tetrahedra of `twoTetrahedra`. -/
theorem mem_twoTetrahedra_card_four {s : Finset (Fin 5)} :
    s ∈ twoTetrahedra ∧ s.card = 4 ↔ s = {0, 1, 2, 3} ∨ s = {1, 2, 3, 4} := by
  unfold twoTetrahedra
  rw [mem_facetComplex_card_four (by decide)]
  simp

/-- The first tetrahedron of `twoTetrahedra`. -/
def tetA : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} :=
  ⟨{0, 1, 2, 3}, mem_twoTetrahedra_card_four.mpr (Or.inl rfl)⟩

/-- The second tetrahedron of `twoTetrahedra`. -/
def tetB : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} :=
  ⟨{1, 2, 3, 4}, mem_twoTetrahedra_card_four.mpr (Or.inr rfl)⟩

/-- `twoTetrahedra` has exactly the two tetrahedra `tetA` and `tetB`. -/
theorem eq_tetA_or_tetB (s : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4}) :
    s = tetA ∨ s = tetB := by
  rcases mem_twoTetrahedra_card_four.mp s.2 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- The two tetrahedra of `twoTetrahedra` are different. -/
theorem tetA_ne_tetB : tetA ≠ tetB := by
  intro h
  have : ({0, 1, 2, 3} : Finset (Fin 5)) = {1, 2, 3, 4} := congrArg Subtype.val h
  exact absurd this (by decide)

/-- The full simplex on four vertices has exactly one tetrahedron. -/
theorem eq_univ_of_mem_top {s : Finset (Fin 4)} (hs : s.card = 4) : s = Finset.univ :=
  Finset.eq_univ_of_card s (by simpa using hs)

/-- The tetrahedron of the full simplex on four vertices. -/
def tetTop : {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧ s.card = 4} :=
  ⟨Finset.univ, ⟨Finset.univ_nonempty, by simp⟩⟩

/-- Every tetrahedron of the full simplex on four vertices is `tetTop`. -/
theorem eq_tetTop
    (s : {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧ s.card = 4}) :
    s = tetTop :=
  Subtype.ext (eq_univ_of_mem_top s.2.2)

end NormalSurface
