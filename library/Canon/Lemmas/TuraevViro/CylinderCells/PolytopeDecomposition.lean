/-
Polytope decompositions of the cylinder over a surface.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.CylinderCut
import Canon.PL.Map
import Canon.Triangulation.Basic

/-!
# Polytope decompositions of a cylinder

A polytope decomposition in the sense of Balsam and Kirillov is what the moves M1, M2 and M3 make of
a triangulation.  Here the manifold is the cylinder `S × [0, 1]` over a closed oriented surface, and
the decompositions of its two ends are drawn on `S`.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.IsTriangulation`: a combinatorial 3-manifold is a
  triangulation of a space.
* `TuraevViro.IsCylinderTriangulation`: a combinatorial cobordism is a triangulation of the cylinder
  that extends decompositions of the ends.
* `TuraevViro.DecomposedCylinder.IsPolytopeDecomposition`: the decompositions that arise by moves.
-/

universe s

namespace TuraevViro

open BordismPresentation.StringNet CombinatorialMapB Set
open scoped Manifold

/-- The 3-cells of the combinatorial 3-manifold `M` are the tetrahedra of the triangulation `T` of a
space, glued along the triangles that they have in common.  The dart `d` runs from the vertex
`v d 0` to the vertex `v d 1` of a tetrahedron, on the triangle with the third vertex `v d 2`, and
`v d 3` is the fourth vertex of the tetrahedron. -/
structure CombinatorialThreeManifold.IsTriangulation (M : CombinatorialThreeManifold) {X : Type*}
    [TopologicalSpace X] (T : TriangulationB X)
    (v : (Σ p, M.Dart p) → Fin 4 → Fin T.numVertices) : Prop where
  /-- The four vertices are different. -/
  injective_apply : ∀ d, Function.Injective (v d)
  /-- They are those of a tetrahedron. -/
  mem_faces : ∀ d, Finset.univ.image (v d) ∈ T.faces
  /-- Every tetrahedron is a 3-cell. -/
  exists_image_eq : ∀ t ∈ T.faces, t.card = 4 → ∃ d, Finset.univ.image (v d) = t
  /-- It is only one. -/
  fst_eq : ∀ d d', Finset.univ.image (v d) = Finset.univ.image (v d') → d.1 = d'.1
  /-- A side of a triangle, run in one direction, is the side of one 3-cell. -/
  eq_of_side_eq : ∀ d d', v d 0 = v d' 0 → v d 1 = v d' 1 → v d 2 = v d' 2 → d = d'
  /-- The other dart of an edge runs on the other triangle. -/
  flip_apply : ∀ d, v (M.toCellGluing.flip d) = v d ∘ ![1, 0, 3, 2]
  /-- The sides of a triangle follow each other. -/
  step_apply : ∀ d, v (M.toCellGluing.step d) = v d ∘ ![1, 2, 0, 3]
  /-- The two sides of a triangle are glued. -/
  glue_eq_iff : ∀ d d', d ≠ d' →
    (M.glue d = d' ↔ v d' 0 = v d 1 ∧ v d' 1 = v d 0 ∧ v d' 2 = v d 2)

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- The combinatorial cobordism `W` is the triangulation `T` of the cylinder `S × [0, 1]`, which is
piecewise linear, and it extends the decompositions `Δ` at the height `0` and `Δ'` at the height
`1`: their vertices, edges and 2-cells are simplices of `T`.  The first surface has the opposite
orientation on the boundary of the cylinder, so a dart of `Δ` has the 2-cell on its right there. -/
structure IsCylinderTriangulation {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
    {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    (Δ : CellDecomposition σ M base) (Δ' : CellDecomposition σ M' base')
    (W : CombinatorialCobordism M M') (T : TriangulationB (S × Icc (0 : ℝ) 1))
    (v : (Σ p, W.manifold.Dart p) → Fin 4 → Fin T.numVertices) : Prop where
  isTriangulation : W.manifold.IsTriangulation T v
  isPLMap_fst : PL.IsPLMap 𝓘(ℝ, ℂ) fun x => (T.toHomeomorph x).1
  isPLMap_snd : PL.IsPLMap 𝓘(ℝ) fun x => ((T.toHomeomorph x).2 : ℝ)
  source_point : ∀ x, T.simplex {v (W.side (.inl x)).1 0} = {(Δ.point (M.vert x), 0)}
  source_arc : ∀ x, T.simplex {v (W.side (.inl x)).1 0, v (W.side (.inl x)).1 1} =
    (fun t => (Δ.arc x t, 0)) '' Icc 0 1
  source_cell : ∀ x, T.simplex {v (W.side (.inl x)).1 0, v (W.side (.inl x)).1 1,
    v (W.side (.inl x)).1 2} = (fun z => (Δ.cell (M.face (M.flip x)) z, 0)) '' unitSquare
  target_point : ∀ x, T.simplex {v (W.side (.inr x)).1 0} = {(Δ'.point (M'.vert x), 1)}
  target_arc : ∀ x, T.simplex {v (W.side (.inr x)).1 0, v (W.side (.inr x)).1 1} =
    (fun t => (Δ'.arc x t, 1)) '' Icc 0 1
  target_cell : ∀ x, T.simplex {v (W.side (.inr x)).1 0, v (W.side (.inr x)).1 1,
    v (W.side (.inr x)).1 2} = (fun z => (Δ'.cell (M'.face x) z, 1)) '' unitSquare

/-- The cobordism `W'` is the cobordism `W` with other names for its cells. -/
def CombinatorialCobordism.IsRenaming {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
    (W W' : CombinatorialCobordism M M') : Prop :=
  ∃ ε : (Σ p, W.manifold.Dart p) ≃ Σ p, W'.manifold.Dart p,
    (∀ d, ε (W.manifold.toCellGluing.flip d) = W'.manifold.toCellGluing.flip (ε d)) ∧
    (∀ d, ε (W.manifold.toCellGluing.step d) = W'.manifold.toCellGluing.step (ε d)) ∧
    (∀ d, ε (W.manifold.glue d) = W'.manifold.glue (ε d)) ∧
    ∀ x, ε (W.side x).1 = (W'.side x).1

/-- A combinatorial cobordism between two surfaces that are drawn on `S` as cell decompositions. -/
structure DecomposedCylinder (σ : SurfaceOrientation S) where
  {D V E F D' V' E' F' : Type}
  [finite : Finite D]
  [finite' : Finite D']
  {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  /-- The decomposition at the height `0`. -/
  source : CellDecomposition σ M base
  /-- The decomposition at the height `1`. -/
  target : CellDecomposition σ M' base'
  /-- The cells of the cylinder. -/
  cobordism : CombinatorialCobordism M M'

namespace DecomposedCylinder

instance (X : DecomposedCylinder σ) : Finite X.D := X.finite

instance (X : DecomposedCylinder σ) : Finite X.D' := X.finite'

/-- The second decomposition arises from the first one by a move M1, M2 or M3 of Balsam and
Kirillov: a vertex, an edge or a 2-cell is removed inside, or a vertex or an edge on one of the
ends.  The names of the cells may change. -/
inductive Erases : DecomposedCylinder σ → DecomposedCylinder σ → Prop
  | rename {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
      {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
      {Δ' : CellDecomposition σ M' base'} {W W' : CombinatorialCobordism M M'} :
      W.IsRenaming W' → Erases ⟨Δ, Δ', W⟩ ⟨Δ, Δ', W'⟩
  | inside {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
      {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
      {Δ' : CellDecomposition σ M' base'} {W W' : CombinatorialCobordism M M'} :
      W.IsErasure W' → Erases ⟨Δ, Δ', W⟩ ⟨Δ, Δ', W'⟩
  | sourceVertex {D V E F D₁ V₁ E₁ F₁ D' V' E' F' : Type} [Finite D] [Finite D₁] [Finite D']
      {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
      {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
      {Δ₁ : CellDecomposition σ M₁ base₁} {Δ' : CellDecomposition σ M' base'}
      (W : CombinatorialCobordism M₁ M') {ι : D₁ → D} {d : D} (h : M.IsVertexErasure M₁ ι d)
      {e : E₁} (he : ∀ x, M₁.edge x = e ↔ M.flip (ι x) ∉ range ι) : Extends Δ₁ Δ ι →
      Erases ⟨Δ, Δ', W.subdivideSource h.isSubdivision he⟩ ⟨Δ₁, Δ', W⟩
  | targetVertex {D V E F D₁ V₁ E₁ F₁ D' V' E' F' : Type} [Finite D] [Finite D₁] [Finite D']
      {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
      {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
      {Δ₁ : CellDecomposition σ M₁ base₁} {Δ' : CellDecomposition σ M' base'}
      (W : CombinatorialCobordism M' M₁) {ι : D₁ → D} {d : D} (h : M.IsVertexErasure M₁ ι d)
      {e : E₁} (he : ∀ x, M₁.edge x = e ↔ M.flip (ι x) ∉ range ι) : Extends Δ₁ Δ ι →
      Erases ⟨Δ', Δ, W.subdivideTarget h.isSubdivision he⟩ ⟨Δ', Δ₁, W⟩
  | sourceEdge {D V E F D₁ V₁ E₁ F₁ D' V' E' F' : Type} [Finite D] [Finite D₁] [Finite D']
      {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
      {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
      {Δ₁ : CellDecomposition σ M₁ base₁} {Δ' : CellDecomposition σ M' base'}
      (W : CombinatorialCobordism M₁ M') {ι : D₁ → D} {d : D} (h : M.IsEdgeErasure M₁ ι d) :
      Extends Δ₁ Δ ι → Erases ⟨Δ, Δ', W.cutSource h⟩ ⟨Δ₁, Δ', W⟩
  | targetEdge {D V E F D₁ V₁ E₁ F₁ D' V' E' F' : Type} [Finite D] [Finite D₁] [Finite D']
      {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
      {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
      {Δ₁ : CellDecomposition σ M₁ base₁} {Δ' : CellDecomposition σ M' base'}
      (W : CombinatorialCobordism M' M₁) {ι : D₁ → D} {d : D} (h : M.IsEdgeErasure M₁ ι d) :
      Extends Δ₁ Δ ι → Erases ⟨Δ', Δ, W.cutTarget h⟩ ⟨Δ', Δ₁, W⟩

/-- The cobordism is a **polytope decomposition** of the cylinder `S × [0, 1]` that extends the two
decompositions of its ends: the moves M1, M2, M3 and their inverses lead to it from a triangulation.

See more: kirillov-balsam-turaev-viro-extended-tqft p.11 -/
def IsPolytopeDecomposition (X : DecomposedCylinder σ) : Prop :=
  ∃ (Y : DecomposedCylinder σ) (T : TriangulationB (S × Icc (0 : ℝ) 1))
    (v : (Σ p, Y.cobordism.manifold.Dart p) → Fin 4 → Fin T.numVertices),
    IsCylinderTriangulation Y.source Y.target Y.cobordism T v ∧ Relation.EqvGen Erases Y X

end DecomposedCylinder

end TuraevViro
