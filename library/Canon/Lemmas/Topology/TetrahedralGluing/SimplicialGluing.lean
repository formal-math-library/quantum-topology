/-
Second barycentric subdivisions of gluings as simplicial complexes.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.EdgeSubdivision
import Canon.Lemmas.Topology.TetrahedralGluing.MarkedRoots
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# The complex of the second barycentric subdivision

The sets of vertices of the tetrahedra of a gluing, with their faces, form an abstract simplicial
complex on its vertices.  For the second barycentric subdivision this is the triangulation of the
glued space, and the original vertices are its roots.
-/

open Equiv Finset

namespace TetrahedralGluing

variable {σ : Type} (H : TetrahedralGluing σ)

/-- The vertex at a corner, as a vertex. -/
def cornerVertex (c : σ × Fin 4) : H.Vertices :=
  ⟨H.cornerClass c, H.tail_cornerClass c⟩

open Classical in
/-- The vertices of a tetrahedron. -/
noncomputable def facet (t : σ) : Finset H.Vertices :=
  univ.image fun i => H.cornerVertex (t, i)

/-- The complex of the sets of vertices of the tetrahedra and their faces. -/
def simplicialComplex : AbstractSimplicialComplex H.Vertices where
  faces := {s | s.Nonempty ∧ ∃ t, s ⊆ H.facet t}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp fun _ h => hts.trans h⟩⟩
  singleton_mem v := by
    classical
    obtain ⟨⟨t, i⟩, hc⟩ := exists_cornerClass v.2
    exact ⟨singleton_nonempty v, t,
      singleton_subset_iff.2 (mem_image.2 ⟨i, mem_univ i, Subtype.ext hc⟩)⟩

variable (K : TetrahedralGluing σ)

/-- The second barycentric subdivision. -/
abbrev secondSubdivision : TetrahedralGluing ((σ × Perm (Fin 4)) × Perm (Fin 4)) :=
  subdivision (subdivision K)

/-- The corners of the second subdivision at original vertices. -/
abbrev originalMarks : ((σ × Perm (Fin 4)) × Perm (Fin 4)) × Fin 4 → Prop :=
  subdivisionMarks (subdivisionMarks fun _ => True)

/-- The original vertices among those of the second subdivision. -/
def originalVertices : Set (secondSubdivision K).Vertices :=
  {v | v.1 ∈ markRoots (secondSubdivision K) originalMarks}

end TetrahedralGluing
