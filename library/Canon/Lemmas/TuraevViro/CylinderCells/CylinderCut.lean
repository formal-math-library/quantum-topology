/-
Cell decompositions of the cylinder over a surface.
-/
import Canon.BordismPresentation.StringNet.Operators
import Canon.Lemmas.TuraevViro.CylinderCells.CutCobordism
import Canon.Lemmas.TuraevViro.CylinderCells.EdgeErasure.Basic
import Canon.Lemmas.TuraevViro.CylinderCells.Empty
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.IsOperator
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Cobordism
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Cobordism

/-!
# Cell decompositions of a cylinder

The cell decompositions of the cylinder over a closed surface that extend two decompositions of the
surface are the combinatorial cobordisms that are obtained from products by gluing, by drawing
vertices and edges on the ends, and by the moves of Balsam and Kirillov inside, which relate any two
cell decompositions of a 3-manifold that agree on the boundary.

## Main definitions

* `TuraevViro.CombinatorialCobordism.IsErasure`: the moves inside.
* `TuraevViro.IsCylinderCut`: a cobordism is a cell decomposition of the cylinder.
-/

universe s

namespace TuraevViro

open BordismPresentation.StringNet CombinatorialMapB
open scoped Manifold

/-- The cobordism `W'` is the cobordism `W` without a vertex, an edge or a 2-cell in the interior:
the moves M1, M2 and M3 of Balsam and Kirillov.  The sides on the boundary are kept.

See more: kirillov-balsam-turaev-viro-extended-tqft p.11
See more: kirillov-balsam-turaev-viro-extended-tqft p.12 -/
inductive CombinatorialCobordism.IsErasure {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} :
    CombinatorialCobordism M M' → CombinatorialCobordism M M' → Prop
  /-- A vertex in the interior where two edges meet, and no more, is removed. -/
  | vertex {W W' : CombinatorialCobordism M M'} {τ : W'.manifold.Cell ≃ W.manifold.Cell}
      {ι : ∀ p, W'.manifold.Dart p → W.manifold.Dart (τ p)}
      (h : W.manifold.IsSubdivision W'.manifold τ ι)
      (hι : ∀ x, (W.side x).1 = Sigma.map τ ι (W'.side x).1)
      {e : W'.manifold.toCellGluing.MEdge}
      (he : ∀ x, W.manifold.toCellGluing.flip (Sigma.map τ ι x) ∉ Set.range (Sigma.map τ ι) ↔
        W'.manifold.toCellGluing.edgeOf x = e)
      (he' : ¬ W'.manifold.toCellGluing.IsBoundaryEdge e) : IsErasure W W'
  /-- An edge where two 2-cells meet is removed. -/
  | edge {W W' : CombinatorialCobordism M M'} {τ : W'.manifold.Cell ≃ W.manifold.Cell}
      {ι : ∀ p, W'.manifold.Dart p → W.manifold.Dart (τ p)} {d : Σ p, W.manifold.Dart p}
      (h : W.manifold.IsEdgeErasure W'.manifold τ ι d)
      (hι : ∀ x, Sigma.map τ ι (W'.side x).1 = (W.side x).1) : IsErasure W W'
  /-- A regular 2-cell between two 3-cells is removed. -/
  | face {W W' : CombinatorialCobordism M M'}
      {ι : (Σ p, W'.manifold.Dart p) → Σ p, W.manifold.Dart p} {d : Σ p, W.manifold.Dart p}
      (h : W.manifold.IsFaceErasure W'.manifold ι d)
      (hι : ∀ x, ι (W'.side x).1 = (W.side x).1) : IsErasure W W'

/-- A combinatorial cobordism between two decompositions drawn on one surface is a cell
decomposition of the cylinder over the surface that extends them.  The first constructors give one
such decomposition for any two decompositions of the surface; the moves inside, which keep the
boundary, lead from it to every other (Theorem 3.4 of Balsam and Kirillov). -/
inductive IsCylinderCut {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} :
    ∀ {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F}
      {base : {b : F → D // ∀ f, M.face (b f) = f}} (_ : CellDecomposition σ M base)
      {D' V' E' F' : Type} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} (_ : CellDecomposition σ M' base'),
      CombinatorialCobordism M M' → Prop
  | product {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F}
      {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base) :
      IsCylinderCut Δ Δ (.product M)
  | glue {D V E F D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D] [Finite D₁] [Finite D₂]
      {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
      {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}} {Δ : CellDecomposition σ M base}
      {Δ₁ : CellDecomposition σ M₁ base₁} {Δ₂ : CellDecomposition σ M₂ base₂}
      {W : CombinatorialCobordism M M₁} {W' : CombinatorialCobordism M₁ M₂} :
      IsCylinderCut Δ Δ₁ W → IsCylinderCut Δ₁ Δ₂ W' → IsCylinderCut Δ Δ₂ (W.trans W')
  | eraseVertex {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
      {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
      {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
      {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}
      (h : M.IsVertexErasure M' ι d) {e : E'} (he : ∀ x, M'.edge x = e ↔ M.flip (ι x) ∉ Set.range ι)
      (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) : Extends Δ' Δ ι →
      IsCylinderCut Δ Δ' ((CombinatorialCobordism.product M').subdivideSource h.isSubdivision he)
  | addVertex {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
      {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
      {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
      {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}
      (h : M.IsVertexErasure M' ι d) {e : E'} (he : ∀ x, M'.edge x = e ↔ M.flip (ι x) ∉ Set.range ι)
      (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) : Extends Δ' Δ ι →
      IsCylinderCut Δ' Δ ((CombinatorialCobordism.product M').subdivideTarget h.isSubdivision he)
  | eraseEdge {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
      {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
      {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
      {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}
      (h : M.IsEdgeErasure M' ι d) (hd : base.1 (M.face d) = d)
      (hd' : base.1 (M.face (M.flip d)) = M.flip d)
      (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
        base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) : Extends Δ' Δ ι →
      IsCylinderCut Δ Δ' ((CombinatorialCobordism.product M').cutSource h)
  | addEdge {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
      {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
      {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
      {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}
      (h : M.IsEdgeErasure M' ι d) (hd : base.1 (M.face d) = d)
      (hd' : base.1 (M.face (M.flip d)) = M.flip d)
      (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
        base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) : Extends Δ' Δ ι →
      IsCylinderCut Δ' Δ ((CombinatorialCobordism.product M').cutTarget h)
  | ofIsEmpty {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] [IsEmpty D] [IsEmpty D']
      {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
      {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
      (Δ : CellDecomposition σ M base) (Δ' : CellDecomposition σ M' base') : IsEmpty S →
      IsCylinderCut Δ Δ' (.ofIsEmpty M M')
  | move {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
      {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
      {base : {b : F → D // ∀ f, M.face (b f) = f}}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
      {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'}
      {W W' : CombinatorialCobordism M M'} : IsCylinderCut Δ Δ' W →
      W.IsErasure W' ∨ W'.IsErasure W → IsCylinderCut Δ Δ' W'

end TuraevViro
