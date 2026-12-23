import Canon.Other.Proofs.FiniteType.Skeleton
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Jacobi diagrams

A Jacobi diagram on a skeleton is a uni-trivalent graph, some of whose univalent vertices are
placed on the skeleton and the others of which (the legs) carry a colour, together with a cyclic
order of the three half-edges at every internal vertex. We encode it by the pairing of half-edge
ends given by its edges.

## Main definitions

* `Canon.FiniteType.JacobiDiagram`: Jacobi diagrams on a skeleton, with coloured legs.
* `Canon.FiniteType.JacobiDiagram.degree`: half the number of vertices.
* `Canon.FiniteType.JacobiDiagram.Iso`: isomorphisms preserving skeleton, colours and cyclic orders.
* `Canon.FiniteType.JacobiDiagram.HasNoClosedComponent`,
  `Canon.FiniteType.JacobiDiagram.IsConnected`: the two conditions on components used to cut out
  the various spaces of diagrams.
-/

namespace Canon.FiniteType

namespace JacobiDiagram

/-- The ends of the edges of a diagram with `v` internal vertices, `k x` vertices on the component
`x` of the skeleton and `l` legs: three at each internal vertex and one at each vertex of the two
other kinds. -/
abbrev End (v : ℕ) {ι : Type} (k : ι → ℕ) (l : ℕ) : Type :=
  (Fin v × Fin 3) ⊕ (Σ x, Fin (k x)) ⊕ Fin l

/-- The end numbered `i` at the internal vertex `w`. -/
abbrev vertexEnd {v : ℕ} {ι : Type} {k : ι → ℕ} {l : ℕ} (w : Fin v) (i : Fin 3) : End v k l :=
  .inl (w, i)

/-- The end at the vertex with number `p` on the component `x` of the skeleton. -/
abbrev pointEnd {v : ℕ} {ι : Type} {k : ι → ℕ} {l : ℕ} (x : ι) (p : Fin (k x)) : End v k l :=
  .inr (.inl ⟨x, p⟩)

/-- The end at the leg `j`. -/
abbrev legEnd {v : ℕ} {ι : Type} {k : ι → ℕ} {l : ℕ} (j : Fin l) : End v k l :=
  .inr (.inr j)

end JacobiDiagram

/-- A change of numbering of `k c` points on every component `c` that keeps their order: on a
circle a rotation, on an interval the identity. -/
def Skeleton.IsRenumbering (X : Skeleton) {k : X.Component → ℕ}
    (e : ∀ c, Equiv.Perm (Fin (k c))) : Prop :=
  (∀ c, ∃ r : ℕ, e (.inl c) = finRotate (k (.inl c)) ^ r) ∧ ∀ c, e (.inr c) = 1

open JacobiDiagram in
/-- A Jacobi diagram on the skeleton `X` with legs coloured by `C`: finitely many internal
trivalent vertices, finitely many vertices on each component of `X`, finitely many coloured
univalent legs, and edges, given as a fixed-point-free involution `mate` of their ends. The three
ends at an internal vertex are in the cyclic order `0, 1, 2`; the vertices on a component are
numbered along its orientation, cyclically for a circle. Loops and multiple edges are allowed.


-/
structure JacobiDiagram (X : Skeleton) (C : Type*) where
  /-- The number of internal vertices. -/
  numVertices : ℕ
  /-- The number of vertices on each component of the skeleton. -/
  numPoints : X.Component → ℕ
  /-- The number of legs. -/
  numLegs : ℕ
  /-- The colour of each leg. -/
  colour : Fin numLegs → C
  /-- The other end of the edge at each end. -/
  mate : End numVertices numPoints numLegs → End numVertices numPoints numLegs
  mate_involutive : Function.Involutive mate
  mate_ne : ∀ a, mate a ≠ a

namespace JacobiDiagram

variable {X : Skeleton} {C : Type*}

/-- The ends of the edges of `D`. -/
abbrev Ends (D : JacobiDiagram X C) : Type := End D.numVertices D.numPoints D.numLegs

@[simp]
theorem mate_mate (D : JacobiDiagram X C) (a : D.Ends) : D.mate (D.mate a) = a :=
  D.mate_involutive a

/-- The degree of a Jacobi diagram: half the number of its vertices, internal, on the skeleton and
legs together (the boundary points of the skeleton are not counted).


-/
def degree (D : JacobiDiagram X C) : ℕ :=
  (D.numVertices + ∑ x, D.numPoints x + D.numLegs) / 2

theorem even_card_ends (D : JacobiDiagram X C) : Even (Fintype.card D.Ends) := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_involution (fun a _ => D.mate a) (fun a _ => by decide)
    (fun a _ _ => D.mate_ne a) (fun a _ => Finset.mem_univ _) (fun a _ => D.mate_mate a)

/-- The number of vertices of a diagram is even. -/
theorem two_mul_degree (D : JacobiDiagram X C) :
    2 * D.degree = D.numVertices + ∑ x, D.numPoints x + D.numLegs := by
  obtain ⟨m, hm⟩ := D.even_card_ends
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin] at hm
  unfold degree
  omega

/-- Two ends lie in one edge or at one internal vertex. -/
def Adj (D : JacobiDiagram X C) (a b : D.Ends) : Prop :=
  D.mate a = b ∨ ∃ w i j, a = vertexEnd w i ∧ b = vertexEnd w j

/-- Two ends are joined by a path in the graph of internal vertices and edges; the skeleton is not
part of this graph. -/
def Reach (D : JacobiDiagram X C) : D.Ends → D.Ends → Prop :=
  Relation.ReflTransGen D.Adj

/-- Every component of the diagram has a vertex on the skeleton or a leg: from every internal
vertex a path leads to an end that is not at an internal vertex. Diagrams with no legs satisfy it
iff each component meets the skeleton, those on the empty skeleton iff each component has a leg.

-/
def HasNoClosedComponent (D : JacobiDiagram X C) : Prop :=
  ∀ w, ∃ b, D.Reach (vertexEnd w 0) (.inr b)

/-- A diagram is connected: it is not empty and the graph left after removing the skeleton is
connected.


-/
def IsConnected (D : JacobiDiagram X C) : Prop :=
  Nonempty D.Ends ∧ ∀ a b, D.Reach a b

/-- The diagram with given numbers of vertices, given colours and with edges the image of a pairing
`m` of a finite type `E` under a bijection `f` onto the ends. -/
def ofBijection {v l : ℕ} {k : X.Component → ℕ} (colour : Fin l → C) {E : Type}
    [Fintype E] (m : E → E) (hm : Function.Involutive m) (hne : ∀ e, m e ≠ e)
    (f : E → End v k l) (hf : Function.Bijective f) : JacobiDiagram X C where
  numVertices := v
  numPoints := k
  numLegs := l
  colour := colour
  mate a := f (m (Fintype.bijInv hf a))
  mate_involutive a := by
    simp only [Fintype.leftInverse_bijInv hf _, hm _, Fintype.rightInverse_bijInv hf _]
  mate_ne a h := hne (Fintype.bijInv hf a) <| by
    simpa [Fintype.leftInverse_bijInv hf (m (Fintype.bijInv hf a))] using
      congrArg (Fintype.bijInv hf) h

/-- The diagram with the same vertices whose edges are those of `D` carried by the permutation `g`
of its ends. -/
def rewire (D : JacobiDiagram X C) (g : Equiv.Perm D.Ends) : JacobiDiagram X C where
  numVertices := D.numVertices
  numPoints := D.numPoints
  numLegs := D.numLegs
  colour := D.colour
  mate a := g (D.mate (g.symm a))
  mate_involutive a := by simp
  mate_ne a h := D.mate_ne (g.symm a) (by simpa using congrArg g.symm h)

/-- The map of ends induced by a map `σ` of internal vertices with rotations `r` of the ends at
them, renumberings `π` of the vertices on each component and a map `τ` of legs. -/
def relabelEnd {v v' l l' : ℕ} {ι : Type} {k k' : ι → ℕ} (σ : Fin v → Fin v') (r : Fin v → Fin 3)
    (hk : k = k') (π : ∀ x, Fin (k x) → Fin (k x)) (τ : Fin l → Fin l') :
    End v k l → End v' k' l' :=
  Sum.map (fun w => (σ w.1, w.2 + r w.1))
    (Sum.map (fun p => ⟨p.1, Fin.cast (congrFun hk p.1) (π p.1 p.2)⟩) τ)

/-- An isomorphism of Jacobi diagrams: bijections of internal vertices and of legs, a rotation of
the three ends at each internal vertex and a renumbering of the vertices on each component (a
rotation on circles, the identity on intervals), which keep colours and edges. The components of
the skeleton stay in place.

-/
structure Iso (D D' : JacobiDiagram X C) where
  /-- The bijection of internal vertices. -/
  vertexEquiv : Fin D.numVertices ≃ Fin D'.numVertices
  /-- The rotation at each internal vertex. -/
  rotation : Fin D.numVertices → Fin 3
  numPoints_eq : D.numPoints = D'.numPoints
  /-- The renumbering of the vertices on each component. -/
  pointPerm : ∀ x, Equiv.Perm (Fin (D.numPoints x))
  isRenumbering : X.IsRenumbering pointPerm
  /-- The bijection of legs. -/
  legEquiv : Fin D.numLegs ≃ Fin D'.numLegs
  colour_comp : ∀ j, D'.colour (legEquiv j) = D.colour j
  mate_comm : ∀ a,
    relabelEnd vertexEquiv rotation numPoints_eq (fun x => pointPerm x) legEquiv (D.mate a) =
      D'.mate (relabelEnd vertexEquiv rotation numPoints_eq (fun x => pointPerm x) legEquiv a)

end JacobiDiagram

end Canon.FiniteType
