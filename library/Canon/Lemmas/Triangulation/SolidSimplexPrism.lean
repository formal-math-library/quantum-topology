/-
The prism over a full simplex.
-/
import Canon.Lemmas.Triangulation.Prism
import Canon.Lemmas.Triangulation.PrismOrientation
import Canon.SimplicialComplex.Ordered

/-!
# The prism over a full simplex

The edges and triangles of the prism over an edge and over a triangle are counted.
-/

open PreAbstractSimplicialComplex

namespace TriangulationB

/-- The full simplex on `n` vertices, triangulated by itself. -/
noncomputable abbrev solidSimplex (n : ℕ) :
    TriangulationB (⊤ : AbstractSimplicialComplex (Fin n)).stdRealization :=
  TriangulationB.ofHomeomorph (⊤ : AbstractSimplicialComplex (Fin n)) (Homeomorph.refl _)

/-- A set of vertices is a simplex of the prism over the full simplex exactly when it is
non-empty and no top copy comes before a bottom copy. -/
theorem mem_prism_solidSimplex {n : ℕ} {s : Finset (Fin (n + n))} :
    s ∈ (solidSimplex n).prism.toTriangulationB.faces ↔ s.Nonempty ∧
      ∀ a b : Fin n, Fin.natAdd n a ∈ s → Fin.castAdd n b ∈ s → b ≤ a := by
  rw [TriangulationB.mem_prism_faces_iff]
  refine and_congr ?_ Iff.rfl
  exact Finset.image_nonempty

/-- The ordered edges of the prism over the full simplex, as pairs of numbers. -/
def prismEdgeEquiv (n : ℕ) :
    (solidSimplex n).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge ≃
      {p : Fin (n + n) × Fin (n + n) // p.1 < p.2 ∧ ∀ a b : Fin n,
        Fin.natAdd n a ∈ ({p.1, p.2} : Finset _) → Fin.castAdd n b ∈ ({p.1, p.2} : Finset _) →
          b ≤ a} where
  toFun e := ⟨e.1, e.2.1, (mem_prism_solidSimplex.1 e.2.2).2⟩
  invFun p := ⟨p.1, p.2.1, mem_prism_solidSimplex.2 ⟨Finset.insert_nonempty _ _, p.2.2⟩⟩

/-- The ordered triangles of the prism over the full simplex, as triples of numbers. -/
def prismTriangleEquiv (n : ℕ) :
    (solidSimplex n).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle ≃
      {p : Fin (n + n) × Fin (n + n) × Fin (n + n) // p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
        ∀ a b : Fin n, Fin.natAdd n a ∈ ({p.1, p.2.1, p.2.2} : Finset _) →
          Fin.castAdd n b ∈ ({p.1, p.2.1, p.2.2} : Finset _) → b ≤ a} where
  toFun e := ⟨e.1, e.2.1, e.2.2.1, (mem_prism_solidSimplex.1 e.2.2.2).2⟩
  invFun p := ⟨p.1, p.2.1, p.2.2.1,
    mem_prism_solidSimplex.2 ⟨Finset.insert_nonempty _ _, p.2.2.2⟩⟩

/-- The edges and triangles of the prism over an edge. -/
theorem natCard_prism_two :
    Nat.card (solidSimplex 2).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge
        = 5 ∧
      Nat.card
        (solidSimplex 2).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle
          = 2 := by
  rw [Nat.card_congr (prismEdgeEquiv 2), Nat.card_congr (prismTriangleEquiv 2),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- The edges and triangles of the prism over a triangle. -/
theorem natCard_prism_three :
    Nat.card (solidSimplex 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge
        = 12 ∧
      Nat.card
        (solidSimplex 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle
          = 10 := by
  rw [Nat.card_congr (prismEdgeEquiv 3), Nat.card_congr (prismTriangleEquiv 3),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- The full simplex on two vertices has no triangles, the prism over it no tetrahedra. -/
theorem isEmpty_solidSimplex_two :
    IsEmpty (solidSimplex 2).complex.toPreAbstractSimplicialComplex.OrdTriangle ∧
      IsEmpty
        (solidSimplex 2).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
      := by
  refine ⟨⟨fun t => ?_⟩, ⟨fun τ => ?_⟩⟩
  · obtain ⟨⟨a, b, c⟩, hab, hbc, -⟩ := t
    exact (by decide : ∀ a b c : Fin 2, a < b → b < c → False) a b c hab hbc
  · obtain ⟨⟨a, b, c, d⟩, hab, hbc, hcd, h⟩ := τ
    exact (by decide : ∀ a b c d : Fin (2 + 2), a < b → b < c → c < d →
      (∀ x y : Fin 2, Fin.natAdd 2 x ∈ ({a, b, c, d} : Finset _) →
        Fin.castAdd 2 y ∈ ({a, b, c, d} : Finset _) → y ≤ x) → False)
      a b c d hab hbc hcd (mem_prism_solidSimplex.1 h).2

/-- A full simplex on at most three vertices has no signs to choose in dimension three. -/
noncomputable def solidSimplexOrientation (n : ℕ) (hn : n ≤ 3) : (solidSimplex n).Orientation 3 :=
  have : IsEmpty ((solidSimplex n).Simplex 3) :=
    ⟨fun s => absurd (s.2.2.symm.trans_le ((Finset.card_le_univ s.1).trans_eq
      (Fintype.card_fin n))) (by omega)⟩
  ⟨fun s => isEmptyElim s, fun _ _ => finsum_of_isEmpty _⟩

/-- The prism over a full simplex on at most three vertices is oriented. -/
noncomputable def solidSimplexPrismOrientation (n : ℕ) (hn : n ≤ 3) :
    (solidSimplex n).prism.Orientation (solidSimplexOrientation n hn) :=
  (solidSimplex n).prismOrientation _ fun s _ =>
    (Finset.card_le_univ s).trans_eq (Fintype.card_fin n) |>.trans (by omega)

end TriangulationB
