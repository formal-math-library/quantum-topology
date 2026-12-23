/-
The kinds of the vertices of split pieces and their models.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.HorizontalKindExists
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeKindExists
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallKindModelled
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalKindExists

/-!
# The kinds of vertices and their models

The vertices of split pieces are lattice, vertical, horizontal or small ones.  When each model of
a modelled code is of one of these kinds, each vertex passes the test of the sum of the four
kinds, so the code passes the test of all its vertices.

## Main definitions

* `LowDimensionalTopology.Refuter.allKinds`.
* `LowDimensionalTopology.Refuter.IsLatticeKindModel`, `LowDimensionalTopology.Refuter.IsVerticalKindModel`,
  `LowDimensionalTopology.Refuter.IsHorizontalKindModel`, `LowDimensionalTopology.Refuter.IsKindModel`.

## Main results

* `LowDimensionalTopology.Refuter.IsModelledCode.exists_allKinds`,
  `LowDimensionalTopology.Refuter.IsModelledCode.exists_vertexTest`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.SeifertBordered

noncomputable section

-- The types of codes and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- A certificate of a vertex of one of the four kinds. -/
abbrev AllCert : Type := ((Exact.LatticeVertexCert ⊕ VerticalCert) ⊕ HorizontalCert) ⊕ SmallCert

/-- **The four kinds of vertices as one.** -/
def allKinds : KindTest AllCert :=
  ((latticeKind.sum verticalKind).sum horizontalKind).sum smallKind

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)}

section

variable {x : X} (M : VertexModel T χ x)

/-- A model of a lattice vertex: it has no fibre, its even part is a torsion free lattice with
its ends as cusps, and its mirrors are odd involutions that list the odd involutions. -/
structure IsLatticeKindModel : Prop where
  /-- It has no fibre. -/
  fibre : M.vertex.fibre = 1
  /-- The lattice with the marks. -/
  lattice : IsLatticeModel M.vertex
  /-- The ends are even. -/
  evenEnd : ∀ e ∈ M.vertex.ends, IsEvenEnd M.vertex.parity (M.vertex.mark e)
  /-- The even part has no torsion. -/
  torsionFree : ∀ g, M.vertex.parity g = 1 → IsOfFinOrder g → g = 1
  /-- The odd involutions are listed. -/
  allMirrors : ∀ g, g * g = 1 → M.vertex.parity g ≠ 1 →
    ∃ j ∈ M.vertex.mirrors, IsConj g (M.vertex.mirror j)
  /-- The mirrors are odd involutions. -/
  mirrorsOdd : ∀ j ∈ M.vertex.mirrors,
    M.vertex.mirror j * M.vertex.mirror j = 1 ∧ M.vertex.parity (M.vertex.mirror j) ≠ 1

/-- A model of a vertical vertex, with the ends off the mirrors glued. -/
def IsVerticalKindModel : Prop :=
  ∃ (c : VerticalCode) (ψ : c.Group ≃* listedGroup M.presentation),
    IsVerticalModel c M.vertex ψ ∧ M.vertex.fibre = ψ (vIncl fibre) ∧ M.vertex.mirrors.Nodup ∧
      ∀ k, k ∈ M.glued ↔ k ∈ c.allEnds ∧ ∀ j, c.full j = true → k ≠ c.endNum j 0

/-- A model of a horizontal vertex, with all ends glued. -/
def IsHorizontalKindModel : Prop :=
  M.glued = M.vertex.ends ∧ ∃ ε g n e,
    IsHorizontalVertex M.vertex ε g n M.vertex.ends M.vertex.mirrors e

variable (small klein : Set X)

/-- **The models of the four kinds.** -/
def IsKindModel : Prop :=
  (x ∈ small ∧ IsSmallVertexKind M.vertex (x ∈ klein)) ∨
    x ∉ small ∧ (IsLatticeKindModel M ∨ IsVerticalKindModel M ∨ IsHorizontalKindModel M)

end

variable {M : ∀ x, VertexModel T χ x} {small klein : Set X} {c : PieceCode}
  {χc : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  {Ψ : listedGroup c.1.toGraphCode.presentation ≃* O}
  {pos : Fin c.1.toGraphCode.numVertices → X}
  (h : IsModelledCode M small klein c χc m Ψ pos)

include h

/-- **A vertex of a modelled code at a model of one of the kinds passes.** -/
theorem IsModelledCode.exists_allKinds {v : Fin c.1.toGraphCode.numVertices}
    (hv : IsKindModel (M (pos v)) small klein) : ∃ κ, allKinds.test c v κ = true := by
  rcases hv with ⟨hs, hX⟩ | ⟨hs, hX | hX | hX⟩
  · exact (h.exists_smallKindTest hs hX).elim fun κ hκ => ⟨.inr κ, hκ⟩
  · exact (h.exists_latticeKindTest hs hX.fibre hX.lattice hX.evenEnd hX.torsionFree
      hX.allMirrors hX.mirrorsOdd).elim fun κ hκ => ⟨.inl (.inl (.inl κ)), hκ⟩
  · obtain ⟨C, ψ, hC, hfib, hmirrors, hglued⟩ := hX
    exact (h.exists_verticalKindTest hs hC hfib hmirrors hglued).elim
      fun κ hκ => ⟨.inl (.inl (.inr κ)), hκ⟩
  · obtain ⟨hg, ε, g, n, e, hV⟩ := hX
    exact (h.exists_horizontalTest hs hV (hg ▸ List.Subset.refl _)).elim
      fun κ hκ => ⟨.inl (.inr κ), hκ⟩

/-- **A code modelled on the four kinds passes the test of its vertices.** -/
theorem IsModelledCode.exists_vertexTest (hM : ∀ x, IsKindModel (M x) small klein) :
    ∃ κs, allKinds.vertexTest c κs = true := by
  choose κ hκ using fun v => h.exists_allKinds (v := v) (hM (pos v))
  refine ⟨List.ofFn κ, ?_⟩
  simp only [KindTest.vertexTest, List.all_eq_true, List.mem_range]
  intro v hv
  rw [List.getElem?_ofFn, dif_pos hv]
  exact hκ ⟨v, hv⟩

end LowDimensionalTopology.Refuter
