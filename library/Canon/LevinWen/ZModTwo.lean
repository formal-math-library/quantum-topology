import Canon.CombinatorialMap.Chain
import Canon.Quantum.PauliString
import Canon.Quantum.QubitSpace

/-!
# The Levin–Wen model of `ℤ/2`-graded vector spaces, and the toric code, on a combinatorial map

The Levin–Wen string-net model takes a fusion category as input. For the category of vector
spaces graded by `ℤ/2`, with trivial associator, there are two labels `0` and `1`, both of
quantum dimension `1`, and three labels may meet at a vertex exactly when their sum is `0`. The
Hilbert space has one qubit on each edge of a cell decomposition of a surface, the label of the
edge giving the basis state, so it is the space `Quantum.QubitSpace E` of the register of qubits
indexed by the edges; its basis vectors are the labellings `x : E → ZMod 2` of the edges.

The cell decomposition is a combinatorial map, with vertices of any valence: the fusion rule at a
vertex asks that the labels of all the ends of edges at the vertex add up to `0`.

## Main definitions

* `LevinWen.ZModTwo.vertexProj`: the vertex projector `Q_v`.
* `LevinWen.ZModTwo.plaquetteOp`: the plaquette operator `B_p`, built from the operators `B_p^s`
  of `LevinWen.ZModTwo.loopOp`, whose matrix entries are products of the F-symbols
  `LevinWen.ZModTwo.fSymbol`.
* `LevinWen.ZModTwo.hamiltonian`: the Hamiltonian `-∑ Q_v - ∑ B_p`.
* `CombinatorialMapB.toricHamiltonian`: the toric code Hamiltonian on the same Hilbert space,
  with products of `σˣ` at the vertices and of `σᶻ` around the faces, each kind with its own
  coupling constant; the Levin–Wen model is compared with the toric code Hamiltonian of the dual
  map.
-/

open Quantum

namespace LevinWen.ZModTwo

variable {D V E F : Type*} [Fintype D] [Fintype E] [DecidableEq E]

/-- The sum in `ℤ/2` of the labels of the ends of edges at the vertex `v`, for a labelling `x` of
the edges. A loop at `v` has two ends at `v`, so its label counts twice and cancels. -/
def vertexSum [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V) (x : E → ZMod 2) : ZMod 2 :=
  ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), x (M.edge d)

/-- The vertex projector `Q_v` of the Levin–Wen model of `ℤ/2`-graded vector spaces on a
combinatorial map: the diagonal operator that fixes the basis vector of a labelling `x` of the
edges when the fusion rule holds at the vertex `v`, that is when the labels of the ends of edges
at `v` add up to `0` in `ℤ/2`, and kills it otherwise. A loop at `v` has two ends at `v`.

See more: koenig-kuperberg-reichardt-tv-codes p.31 ; koenig-kuperberg-reichardt-tv-codes p.1
Convention: the input category is fixed, as in Section 4 of the source for the Fibonacci category: here the ℤ_2 category, its toric code case: N = 2 labels 0, 1, self-conjugate, so edges need no direction; δ_ijk = 1 exactly when i + j + k = 0; at any valence the labels of all ends of edges at v add up to 0. -/
noncomputable def vertexProj [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V) :
    QubitSpace E →L[ℂ] QubitSpace E :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun x : E → ZMod 2 => if vertexSum M v x = 0 then 1 else 0)

/-- The F-symbol of the category of `ℤ/2`-graded vector spaces with trivial associator, with its
six labels placed on the edges of a tetrahedron: `a, b, c` on one triangle and `d, e, f` on the
edges opposite to `a, b, c`. It is `1` when the labels add up to `0` around each of the four
triangles, and `0` otherwise. -/
def fSymbol (a b c d e f : ZMod 2) : ℂ :=
  if a + b + c = 0 ∧ a + e + f = 0 ∧ d + b + f = 0 ∧ d + e + c = 0 then 1 else 0

/-- The quantum dimension of a label of the category of `ℤ/2`-graded vector spaces: both labels
have dimension `1`. -/
def qdim (_ : ZMod 2) : ℂ := 1

/-- The label entering the corner of a face at a dart `d`, for a labelling `x` of the edges: the
sum of the labels of the ends of edges at the vertex of `d`, other than `d` and the next dart
`rot d`, which are the two sides of the corner. At a vertex with three edges this is the label of
the third edge. -/
def legLabel [DecidableEq V] (M : CombinatorialMapB D V E F) (x : E → ZMod 2) (d : D) : ZMod 2 :=
  vertexSum M (M.vert d) x - x (M.edge d) - x (M.edge (M.rot d))

/-- The operator `B_p^s` of the Levin–Wen model of `ℤ/2`-graded vector spaces: it inserts a loop
with label `s` in the face `p` and fuses it into the edges around `p`. The new labelling is
`x + s • ∂p`, where the boundary `∂p` of the face is its star in the dual map, each edge around
`p` gaining `s` once for each of its sides on `p`; the matrix entry
from a labelling `x` to it is the product of one F-symbol for each corner of `p`. The corner at a
dart `d` of `p` lies between the edges of `d` and of `rot d`; its F-symbol has the label entering
the corner and the labels of these two edges on one triangle, and opposite to them the label `s`
of the loop and the two new labels. -/
noncomputable def loopOp [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F) (p : F)
    (s : ZMod 2) : QubitSpace E →L[ℂ] QubitSpace E :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun x' x : E → ZMod 2 =>
      if x' = x + s • M.dual.star p then
        ∏ d ∈ Finset.univ.filter (fun d => M.face d = p),
          fSymbol (legLabel M x d) (x (M.edge d)) (x (M.edge (M.rot d)))
            s (x (M.edge (M.rot d)) + s) (x (M.edge d) + s)
      else 0)

/-- The plaquette operator `B_p = D⁻² ∑_s d_s B_p^s` of the Levin–Wen model of `ℤ/2`-graded vector
spaces on a combinatorial map, where `s` runs over the two labels, `d_s` is the quantum dimension
of `s` and `D² = ∑_s d_s²`. It vanishes on the labellings that break the fusion rule at a vertex of
the face `p`, because an F-symbol does.

See more: koenig-kuperberg-reichardt-tv-codes p.31 ; koenig-kuperberg-reichardt-tv-codes p.1
Convention: the input category is fixed, as in Section 4 of the source for the Fibonacci category: here the ℤ_2 category, its toric code case: N = 2, d_0 = d_1 = 1, D² = 2, F-symbols 1 or 0; at other valences the edges outside a corner are fused into one; a face on both sides of an edge fuses the loop in twice. -/
noncomputable def plaquetteOp [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F)
    (p : F) : QubitSpace E →L[ℂ] QubitSpace E :=
  (∑ s : ZMod 2, qdim s * qdim s)⁻¹ • ∑ s : ZMod 2, qdim s • loopOp M p s

/-- The Hamiltonian `H = -∑_v Q_v - ∑_p B_p` of the Levin–Wen model of `ℤ/2`-graded vector spaces
on a combinatorial map, the sums running over all vertices and all faces.

See more: koenig-kuperberg-reichardt-tv-codes p.17 ; koenig-kuperberg-reichardt-tv-codes p.1
Convention: the input category is fixed, as in Section 4 of the source for the Fibonacci category: here the ℤ_2 category (ℤ/2-graded vector spaces, trivial associator), the source's toric code case: N = 2, a qubit on each edge; the lattice is any combinatorial map, a closed surface: no boundary points. -/
noncomputable def hamiltonian [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (M : CombinatorialMapB D V E F) :
    QubitSpace E →L[ℂ] QubitSpace E :=
  -(∑ v, vertexProj M v) - ∑ p, plaquetteOp M p

end LevinWen.ZModTwo

namespace CombinatorialMapB

variable {D V E F : Type*} [Fintype D] [Fintype V] [Fintype E] [Fintype F] [DecidableEq V]
  [DecidableEq E] [DecidableEq F]

/-- The toric code Hamiltonian on a combinatorial map, with one qubit on each edge and two real
coupling constants: `H = -J_e ∑_v A_v - J_m ∑_p B_p`. Here `A_v` is the product of the Pauli
operators `σˣ` over the edges at the vertex `v`, its star, and `B_p` is the product of the Pauli
operators `σᶻ` over the edges around the face `p`, the star of `p` in the dual map, each edge
counted with multiplicity, so that a loop at `v`, or an edge with `p` on both sides, cancels. For
`J_e = J_m = J` it is `-J (∑_v A_v + ∑_p B_p)`. On the dual map the two kinds of terms change
places: the Hamiltonian of `M.dual` has the products of `σˣ` around the faces of `M`, with the
coupling `J_e`, and the products of `σᶻ` at its vertices, with the coupling `J_m`.

See more: kitaev-anyons p.21 ; entries p.12548
Convention: separate couplings J_e, J_m on the vertex and face sums, as in Eq. (3) of the source (Eq. (39): J_e = J_m), any real numbers; the lattice is any cell decomposition of a closed oriented surface, as a combinatorial map; edges count with multiplicity: loops and edges with a face on both sides cancel. -/
noncomputable def toricHamiltonian (M : CombinatorialMapB D V E F) (Je Jm : ℝ) :
    QubitSpace E →L[ℂ] QubitSpace E :=
  -(Je • ∑ v, pauliXString (M.star v)) - Jm • ∑ p, pauliZString (M.dual.star p)

end CombinatorialMapB
