import Canon.Other.Proofs.Complexity.Encoding
import Canon.Other.Proofs.Manifold.Triangulation
import Mathlib.Data.Finset.Sort

/-!
# Codes of triangulations by bit strings

A finite simplicial complex is handed to or produced by a machine as the number of its vertices
together with a list of its faces, each face written as the increasing list of its vertex
numbers.

## Main definitions

* `Canon.Complexity.faceListCode`: the code of a number of vertices and a list of faces.
* `Canon.Triangulation.IsListedBy`: the list is one of the combinatorial data of the
  triangulation.
-/

namespace Canon

open Complexity Computability

/-- The code by a bit string of the combinatorial data of a finite simplicial complex: the number
of vertices in binary, paired with the list of the faces, each a list of vertex numbers in
binary.

-/
def Complexity.faceListCode (x : ℕ × List (List ℕ)) : List Bool :=
  pairCode (encodeNat x.1) (listCode (listCode encodeNat) x.2)

/-- The pair `x` gives the combinatorial data of the triangulation `T`: its first entry is the
number of vertices of `T`, and its second lists exactly the faces of the simplicial complex of
`T`, each as the increasing list of its vertices.

-/
def Triangulation.IsListedBy {M : Type*} [TopologicalSpace M] (T : Triangulation M)
    (x : ℕ × List (List ℕ)) : Prop :=
  x.1 = T.numVertices ∧
    ∀ l : List ℕ, l ∈ x.2 ↔ ∃ s ∈ T.complex.faces, s.sort.map Fin.val = l

end Canon
