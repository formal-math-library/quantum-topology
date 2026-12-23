/-
The prism over a triangulation: a triangulated cylinder.
-/
import Canon.FiniteGauge.Cylinder
import Canon.Lemmas.Triangulation.PrismTriangulation

/-!
# The prism over a triangulation as a triangulated cylinder

The prism over a triangulation `T` of a space `X`, the triangulation of `X × [0, 1]` with a bottom
copy `a⁰` and a top copy `a¹` of every vertex `a` of `T` and the simplices
`{a₀⁰, …, aᵢ⁰, aⱼ¹, …, a_d¹}` with `a₀ < ⋯ < aᵢ ≤ aⱼ < ⋯ < a_d` vertices of a simplex of `T`
(`TriangulationB.prismTriangulation`), is a triangulated cylinder over `T`: both ends carry `T`.

## Main definitions and results

* `TriangulationB.prism`: the prism as a triangulated cylinder over `T`.
* `TriangulationB.mem_prism_faces_iff`: its simplices.
-/

namespace TriangulationB

open AbstractSimplicialComplex

section Prism

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The bottom copy of a simplex of `T` in the prism is the simplex at height `0`. -/
theorem prism_toSingular_castAdd {d : ℕ} (s : T.Simplex d) (p : stdSimplex ℝ (Fin (d + 1))) :
    (Simplex.map (W := T.prismTriangulation) (Fin.castAddOrderEmb T.numVertices)
      (fun _ hs => T.map_castAdd_mem_prismFaces hs) s).toSingular p = (s.toSingular p, 0) :=
  T.prismTriangulation_toSingular_castAdd s _ (fun i => Simplex.map_vertex _ _ s i) p

/-- The top copy of a simplex of `T` in the prism is the simplex at height `1`. -/
theorem prism_toSingular_natAdd {d : ℕ} (s : T.Simplex d) (p : stdSimplex ℝ (Fin (d + 1))) :
    (Simplex.map (W := T.prismTriangulation) (Fin.natAddOrderEmb T.numVertices)
      (fun _ hs => T.map_natAdd_mem_prismFaces hs) s).toSingular p = (s.toSingular p, 1) :=
  T.prismTriangulation_toSingular_natAdd s _ (fun i => Simplex.map_vertex _ _ s i) p

/-- The **prism** over a triangulation `T` of `X`: the triangulated cylinder over `T` whose
vertices are the bottom copies `a⁰` of the vertices of `T` followed by their top copies `a¹`,
and whose simplices are the sets `{a₀⁰, …, aᵢ⁰, aⱼ¹, …, a_d¹}` with `a₀ < ⋯ < aᵢ ≤ aⱼ < ⋯ < a_d`
vertices of a simplex of `T`. -/
noncomputable def prism : T.Cylinder where
  toTriangulationB := T.prismTriangulation
  bottom := Fin.castAddOrderEmb T.numVertices
  top := Fin.natAddOrderEmb T.numVertices
  bottom_mem := fun _ hs => T.map_castAdd_mem_prismFaces hs
  top_mem := fun _ hs => T.map_natAdd_mem_prismFaces hs
  toSingular_bottom := T.prism_toSingular_castAdd
  toSingular_top := T.prism_toSingular_natAdd

/-- The simplices of the prism: the image of the set over the vertices of `T` is a simplex of
`T`, and no top copy comes before a bottom copy. -/
theorem mem_prism_faces_iff {s : Finset (Fin (T.numVertices + T.numVertices))} :
    s ∈ T.prism.toTriangulationB.faces ↔ s.image (prismProj T.numVertices) ∈ T.faces ∧
      ∀ a b : Fin T.numVertices, Fin.natAdd T.numVertices a ∈ s →
        Fin.castAdd T.numVertices b ∈ s → b ≤ a :=
  Iff.rfl

end Prism

end TriangulationB
