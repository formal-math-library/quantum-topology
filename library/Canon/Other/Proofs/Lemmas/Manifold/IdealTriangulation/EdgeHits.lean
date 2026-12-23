import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeStar

/-!
# Paths crossing the edges of a triangulation

A path between marked points is transverse to a triangulation when it meets the open edges at
finitely many times and at each of them passes from the sector of one side of the edge to the
sector of the other side.
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The times strictly inside the unit interval at which a path meets an open edge. -/
def edgeHits (γ : ℝ → S.carrier) : Set ℝ :=
  {t ∈ Ioo (0 : ℝ) 1 | ∃ i, γ t ∈ (T.edge i).inner}

/-- At time `t` the path passes through an edge from one of its two sides to the other. -/
def CrossesAt (γ : ℝ → S.carrier) (t : ℝ) : Prop :=
  ∃ p q : Fin T.numFaces × Fin 3, p ≠ q ∧ T.side p.1 p.2 = T.side q.1 q.2 ∧
    γ t ∈ (T.edge (T.side p.1 p.2)).inner ∧
    (∀ᶠ s in 𝓝[<] t, γ s ∈ T.face p.1 '' stdTriangleSector p.2) ∧
    ∀ᶠ s in 𝓝[>] t, γ s ∈ T.face q.1 '' stdTriangleSector q.2

/-- A path is transverse to the triangulation when it meets the open edges finitely often and
crosses from side to side each time. -/
def IsTransverse (γ : ℝ → S.carrier) : Prop :=
  (T.edgeHits γ).Finite ∧ ∀ t ∈ T.edgeHits γ, T.CrossesAt γ t

end Canon.IdealTriangulation

end
