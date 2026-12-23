/-
The dual spine of a gluing as a subcomplex of the second barycentric subdivision.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.SimplicialGluing
import Canon.Lemmas.Topology.SpineModels.Realisation

/-!
# The dual spine of a gluing

In the first barycentric subdivision the dual spine is spanned by the barycentres of the cells of
positive dimension; in the second one it is the full subcomplex on the barycentres of the chains
of such cells.  In each tetrahedron it is the butterfly.
-/

noncomputable section

open Equiv

namespace TetrahedralGluing

variable {σ : Type} (K : TetrahedralGluing σ)

/-- The barycentres of the chains of cells of positive dimension: in the flag of the subdivision
with order `ρ`, the corner `j` is such a point when the label `0` comes after `j`. -/
def dualSpineVertices : Set (secondSubdivision K).Vertices :=
  {v | ∃ x j, j < x.2.symm 0 ∧ (secondSubdivision K).cornerVertex (x, j) = v}

/-- The dual spine as an abstract complex on the vertices of the second subdivision. -/
def dualSpine : PreAbstractSimplicialComplex (secondSubdivision K).Vertices where
  faces := {s | s ∈ (secondSubdivision K).simplicialComplex.faces ∧ ↑s ⊆ K.dualSpineVertices}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨((secondSubdivision K).simplicialComplex.isRelLowerSet_faces hs.1).1, fun _ hts ht =>
      ⟨((secondSubdivision K).simplicialComplex.isRelLowerSet_faces hs.1).2 hts ht,
        (Finset.coe_subset.2 hts).trans hs.2⟩⟩

variable [Fintype (secondSubdivision K).Vertices] [DecidableEq (secondSubdivision K).Vertices]

/-- The dual spine realised among the weights on the vertices of the second subdivision. -/
def dualSpineComplex :
    Geometry.SimplicialComplex ℝ ((secondSubdivision K).Vertices → ℝ) :=
  SpineModels.realise K.dualSpine

/-- The dual spine is a subcomplex of the realised second subdivision. -/
theorem faces_dualSpineComplex_subset : K.dualSpineComplex.faces ⊆
    (SpineModels.realise
      (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex).faces := by
  intro t ht
  obtain ⟨a, ha, rfl⟩ := SpineModels.mem_faces_realise_iff.1 ht
  exact SpineModels.image_corner_mem_faces_iff.2 ha.1

/-- A point of the realised second subdivision lies in the dual spine exactly when all its
weights off the dual spine vanish. -/
theorem mem_space_dualSpineComplex_iff {x : (secondSubdivision K).Vertices → ℝ} :
    x ∈ K.dualSpineComplex.space ↔
      x ∈ (SpineModels.realise
        (secondSubdivision K).simplicialComplex.toPreAbstractSimplicialComplex).space ∧
      ∀ v, x v ≠ 0 → v ∈ K.dualSpineVertices := by
  simp only [dualSpineComplex, SpineModels.mem_space_realise_iff]
  constructor
  · rintro ⟨h0, h1, hf, hs⟩
    exact ⟨⟨h0, h1, hf⟩, fun v hv => hs (Finset.mem_coe.2 (by simp [hv]))⟩
  · rintro ⟨⟨h0, h1, hf⟩, hs⟩
    exact ⟨h0, h1, hf, fun v hv => hs v (by simpa using hv)⟩

end TetrahedralGluing

end
