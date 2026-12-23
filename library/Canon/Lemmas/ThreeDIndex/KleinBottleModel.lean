/-
An oriented ideal triangulation with a normal Klein bottle.
-/
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.ThreeDIndex.NormalSurface

/-!
# A torus-cusped triangulation with a normal Klein bottle

* `kleinTriple`: three tetrahedra with one torus cusp, glued compatibly with orientations.
* `kleinTripleCuspEquiv`, `kleinTripleVertexEquiv`, `kleinTripleEdgeEquiv`: its cells.
* `kleinBottle`: a normal surface in it made of two triangles and a quadrilateral.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra.IndexExamples

open IdealExamples
open FigureEightCusp (ofValues)

/-- The gluing maps of `kleinTriple`. -/
@[reducible] def kleinTriplePerm : Fin 6 → Equiv.Perm (Fin 4) :=
  ![ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide),
    ofValues ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide),
    ofValues ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide),
    ofValues ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide),
    ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide)]

/-- The sides of the faces of `kleinTriple`. -/
@[reducible] def kleinTripleSide : Fin 6 × Bool ≃ Fin 3 × Fin 4 where
  toFun p := if p.2 then ![(0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (2, 3)] p.1
    else ![(0, 0), (0, 2), (0, 3), (1, 2), (1, 3), (2, 2)] p.1
  invFun q := (![![(0, false), (0, true), (1, false), (2, false)],
    ![(1, true), (2, true), (3, false), (4, false)],
    ![(3, true), (4, true), (5, false), (5, true)]] : Fin 3 → Fin 4 → Fin 6 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- Three tetrahedra with one torus cusp and a one-sided normal surface of Euler characteristic
zero. -/
abbrev kleinTriple :
    GluedTetrahedra (GluedSpace kleinTripleSide kleinTriplePerm fun _ _ => True) where
  Tet := Fin 3
  Face := Fin 6
  side := kleinTripleSide
  perm := kleinTriplePerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- It has one cusp. -/
def kleinTripleCuspEquiv : kleinTriple.Cusp ≃ Fin 1 :=
  quotEquiv (fun _ => 0) (fun _ _ _ => rfl) (fun _ => ((0 : Fin 3), 0))
    (fun x => (![![0, 1, 4, 3], ![3, 1, 2, 1], ![3, 2, 2, 2]] : Fin 3 → Fin 4 → ℕ) x.1 x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)

/-- The number of the vertex of the cusp triangulation at a corner of `kleinTriple`. -/
@[reducible] def kleinTripleVertexNumber (x : Fin 3 × Fin 4 × Fin 4) : Fin 6 :=
  (![![![0, 0, 1, 0], ![2, 0, 1, 0], ![3, 3, 0, 4], ![2, 2, 5, 0]],
    ![![0, 1, 3, 3], ![3, 0, 0, 0], ![1, 2, 0, 2], ![1, 2, 0, 0]],
    ![![0, 3, 2, 1], ![1, 0, 3, 0], ![0, 1, 0, 3], ![3, 2, 1, 0]]] :
    Fin 3 → Fin 4 → Fin 4 → _) x.1 x.2.1 x.2.2

/-- Its cusp triangulation has six vertices. -/
def kleinTripleVertexEquiv : kleinTriple.CuspVertex ≃ Fin 6 :=
  quotEquiv (fun x => kleinTripleVertexNumber x.1)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![(0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 2, 0), (0, 2, 3), (0, 3, 2)] v, by
      revert v; decide⟩)
    (fun x => (![![![0, 0, 0, 3], ![0, 0, 1, 2], ![0, 1, 0, 0], ![3, 2, 0, 0]],
      ![![0, 3, 2, 1], ![3, 0, 4, 1], ![2, 4, 0, 1], ![1, 1, 1, 0]],
      ![![0, 4, 3, 3], ![4, 0, 4, 2], ![3, 4, 0, 2], ![3, 2, 2, 0]]] :
      Fin 3 → Fin 4 → Fin 4 → _) x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

/-- The position of an edge of a tetrahedron in the lexicographic list of the six. -/
@[reducible] def edgePosition (s : TetEdge) : Fin 6 :=
  if (0 : Fin 4) ∈ s.1 then (if (1 : Fin 4) ∈ s.1 then 0 else if (2 : Fin 4) ∈ s.1 then 1 else 2)
  else if (3 : Fin 4) ∉ s.1 then 3 else if (2 : Fin 4) ∉ s.1 then 4 else 5

/-- It has three edges. -/
def kleinTripleEdgeEquiv : kleinTriple.Edge ≃ Fin 3 :=
  quotEquiv
    (fun x => (![![0, 1, 0, 1, 0, 2], ![1, 1, 1, 0, 0, 0], ![1, 0, 1, 1, 0, 1]] :
      Fin 3 → Fin 6 → Fin 3) x.1 (edgePosition x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![((0 : Fin 3), ⟨{0, 1}, rfl⟩), ((0 : Fin 3), ⟨{0, 2}, rfl⟩), ((0 : Fin 3), ⟨{2, 3}, rfl⟩)]
    (fun x => (![![0, 0, 3, 1, 2, 0], ![3, 2, 1, 4, 1, 1], ![4, 3, 3, 4, 2, 2]] :
      Fin 3 → Fin 6 → ℕ) x.1 (edgePosition x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- Two triangles and a quadrilateral in `kleinTriple`. -/
abbrev kleinBottle : kleinTriple.NormalSurface where
  tri t a := (![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]] : Fin 3 → Fin 4 → ℕ) t a
  quad t j := (![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]] : Fin 3 → Fin 3 → ℕ) t j
  admissible := by decide +kernel
  matching := by unfold faceArcs pairType; decide +kernel

end TuraevViro.GluedTetrahedra.IndexExamples

end
