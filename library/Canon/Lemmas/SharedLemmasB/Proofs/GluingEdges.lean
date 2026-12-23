import Canon.Bridge.Proofs.TuraevViro.VertexLink
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# The edges of a gluing of tetrahedra

The proofs use the gluings `Canon.TetrahedralGluing`, with marked corners, and the library
otherwise `TetrahedralGluing`, without marks. Both have edges: the edges of the tetrahedra, up to
the face gluings. The edges of a gluing correspond to those of the gluing without its marks,
`Canon.TetrahedralGluing.plain`.

## Main results

* `SharedLemmasB.GluingEdges.edgeEquiv`: the edges of the two gluings correspond.
* `SharedLemmasB.GluingEdges.edgeEquiv_edge`: the edge between two vertices of a tetrahedron goes to
  the edge between them.
-/

namespace SharedLemmasB.GluingEdges

variable (G : Canon.TetrahedralGluing)

/-- The edges of a gluing with marked corners are the edges of the gluing without the marks. -/
def edgeEquiv : G.plain.Edge ≃ G.Edge where
  toFun := Quot.map id fun _ _ ⟨i, h1, h2, h3⟩ => ⟨i, h1, h2.symm, h3⟩
  invFun := Quot.map id fun _ _ ⟨i, h1, h2, h3⟩ => ⟨i, h1, h2.symm, h3⟩
  left_inv e := by induction e using Quot.ind with | mk x => rfl
  right_inv e := by induction e using Quot.ind with | mk x => rfl

/-- The correspondence takes the edge between two vertices of a tetrahedron to the edge between
them. -/
theorem edgeEquiv_edge (t : G.Tetrahedron) (a b : Fin 4) (h : a ≠ b) :
    edgeEquiv G (G.plain.edge t a b h) = G.edge t a b h :=
  rfl

end SharedLemmasB.GluingEdges
