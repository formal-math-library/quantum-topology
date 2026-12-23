/-
Patterned pieces, their realisations, and trees of pieces.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.Basic
import Canon.Lemmas.Hyperbolic.Reflection.Wall
import Canon.Lemmas.Kleinian.GeometricallyFinite.BoundedParabolic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Index
import Mathlib.Data.Sign.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# Patterned pieces and their realisations

A piece of Thurston's induction is seen through its fundamental group `G`, acting on the set `F` of
the lifted mirror faces, and the graph `D` of adjacency of faces; the right-angled Coxeter group of
`D` extended by `G` is its reflection group `CoxeterExtension.Ext`.  A realisation represents `G`
by isometries of hyperbolic space and each face by a plane, adjacent faces by orthogonal planes
and the others by planes tangent or further apart, so that the reflection group is discrete and
geometrically finite with full limit set: every point at infinity is radial or a bounded
parabolic point on the whole sphere.  A piece also has a sign on its triangles of faces, which a
realisation shows as the orientation of the three planes.  With no faces this is a discrete
faithful representation of `G`.

A tree of pieces is what cutting along a surface gives: `G` acts on a tree, the stabiliser of a
vertex is the group of a child piece, whose faces are the halves of parent faces there and the new
faces on the two sides of the surface.

## Main definitions

* `Manifold3.Pattern.tripleSign`: the orientation of three planes.
* `Manifold3.Pattern.Realisation`: a realisation.
* `Manifold3.Pattern.TreeOfPieces`: a tree of pieces.
* `Manifold3.Pattern.TreeOfPieces.IsAtoroidal`: the condition under which realisations of the
  child pieces can be glued to one of the parent.
-/

open Hyperbolic
open scoped MatrixGroups

noncomputable section

namespace Manifold3.Pattern

/-- The reflection group of a family of planes together with a group of isometries, as a group of
matrices: the Möbius transformations in it. -/
def matrixGroup {G F : Type} [Group G] (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (wall : F → Wall) : Subgroup SL(2, ℂ) :=
  (φ.range ⊔ Subgroup.closure (Set.range fun x => (wall x).refl)).comap moebius

/-- The orientation of three planes: the sign of the determinant of their coefficients and those
of a timelike vector. -/
def tripleSign (u v w : Wall) : SignType :=
  SignType.sign (Matrix.det !![u.a, u.b.re, u.b.im, u.d; v.a, v.b.re, v.b.im, v.d;
    w.a, w.b.re, w.b.im, w.d; 1, 0, 0, 1])

/-- A realisation of the piece `(G, F, D)` with the sign `σ` on its triangles. -/
structure Realisation (G : Type) [Group G] {F : Type} [MulAction G F] (D : SimpleGraph F)
    (σ : F → F → F → SignType) where
  /-- The group as isometries. -/
  φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)
  /-- The planes of the faces, positive on the chamber. -/
  wall : F → Wall
  /-- The representation is faithful. -/
  injective : Function.Injective φ
  /-- It preserves the orientation. -/
  orientation : φ.range ≤ orientationPreserving
  /-- The planes move with the group. -/
  value_smul : ∀ g x p, (wall (g • x)).value (φ g p) = (wall x).value p
  /-- Adjacent faces are orthogonal. -/
  inner_eq_zero : ∀ x y, D.Adj x y → (wall x).inner (wall y) = 0
  /-- Other faces are tangent at infinity or disjoint, positively placed. -/
  inner_le : ∀ x y, x ≠ y → ¬ D.Adj x y → (wall x).inner (wall y) ≤ -1
  /-- A point of the open chamber. -/
  base : UpperHalfSpace
  /-- The point is on all positive sides. -/
  value_base_pos : ∀ x, 0 < (wall x).value base
  /-- Only finitely many planes come near a point. -/
  finite_near : ∀ (p : UpperHalfSpace) (R : ℝ), {x | |(wall x).value p| ≤ R}.Finite
  /-- The group acts properly discontinuously. -/
  finite_dist : ∀ (p : UpperHalfSpace) (r : ℝ), {g | dist (φ g p) p ≤ r}.Finite
  /-- Three mutually adjacent faces show their sign. -/
  tripleSign_eq : ∀ u v w, D.Adj u v → D.Adj v w → D.Adj w u →
    tripleSign (wall u) (wall v) (wall w) = σ u v w
  /-- Every point at infinity is a radial point of the reflection group or a bounded parabolic
  point of it on the whole sphere: a cusp of full rank. -/
  conical_or_cusp : ∀ z : OnePoint ℂ, Kleinian.IsRadialPoint (matrixGroup φ wall) z ∨
    Kleinian.IsBoundedParabolicPoint (matrixGroup φ wall) Set.univ z

/-- The faces `a` and `b` are opposite across the oriented edge `e`: mates on that edge, or halves
of one parent face at its two ends. -/
def Opposite {V K N F : Type} (kv : K → V) (old : K → F) (edge : N → V × V) (mate : N → N)
    (e : V × V) : K ⊕ N → K ⊕ N → Prop
  | .inl k, .inl k' => kv k = e.1 ∧ kv k' = e.2 ∧ old k' = old k
  | .inr n, .inr n' => edge n = e ∧ n' = mate n
  | _, _ => False

/-- A tree of child pieces over the piece `(G, F, D)` with the sign `σ` on its triangles. -/
structure TreeOfPieces (G : Type) [Group G] {F : Type} [MulAction G F] (D : SimpleGraph F)
    (σ : F → F → F → SignType) (V K N : Type) [MulAction G V] [MulAction G K] [MulAction G N]
    where
  /-- The tree. -/
  T : SimpleGraph V
  /-- It is a tree. -/
  isTree : T.IsTree
  /-- The group preserves it. -/
  adj_smul : ∀ (g : G) {x y : V}, T.Adj x y → T.Adj (g • x) (g • y)
  /-- No edge is inverted. -/
  not_inversion : ∀ (g : G) {x y : V}, T.Adj x y → ¬ (g • x = y ∧ g • y = x)
  /-- Finitely many oriented edges up to the group. -/
  finite_edges : ∃ E : Finset (V × V),
    ∀ x y, T.Adj x y → ∃ g : G, (g • x, g • y) ∈ E
  /-- Finitely many vertices up to the group. -/
  finite_vertices : ∃ E : Finset V, ∀ x, ∃ g : G, g • x ∈ E
  /-- The vertex of a kept face. -/
  kv : K → V
  /-- The parent of a kept face. -/
  old : K → F
  /-- The oriented edge of a new face, leaving the vertex where the face is. -/
  edge : N → V × V
  /-- The new face on the other side. -/
  mate : N → N
  /-- Adjacency of the faces of the children. -/
  D' : SimpleGraph (K ⊕ N)
  /-- The vertex moves with the face. -/
  kv_smul : ∀ (g : G) k, kv (g • k) = g • kv k
  /-- The parent moves with the face. -/
  old_smul : ∀ (g : G) k, old (g • k) = g • old k
  /-- The edge moves with the face. -/
  edge_smul : ∀ (g : G) n, edge (g • n) = g • edge n
  /-- The other side moves with the face. -/
  mate_smul : ∀ (g : G) n, mate (g • n) = g • mate n
  /-- New faces lie on edges. -/
  adj_edge : ∀ n, T.Adj (edge n).1 (edge n).2
  /-- The other side is on the reversed edge. -/
  edge_mate : ∀ n, edge (mate n) = (edge n).swap
  /-- The two sides correspond to each other. -/
  mate_mate : ∀ n, mate (mate n) = n
  /-- Adjacency of faces is invariant. -/
  adj'_smul : ∀ (g : G) {a b}, D'.Adj a b → D'.Adj (Sum.map (g • ·) (g • ·) a)
    (Sum.map (g • ·) (g • ·) b)
  /-- Adjacent faces are at one vertex. -/
  adj'_vertex : ∀ {a b}, D'.Adj a b →
    Sum.elim kv (fun n => (edge n).1) a = Sum.elim kv (fun n => (edge n).1) b
  /-- A parent face has at most one half at a vertex. -/
  old_injective : ∀ {k k'}, kv k = kv k' → old k = old k' → k = k'
  /-- Every parent face has a half somewhere. -/
  old_surjective : Function.Surjective old
  /-- At a vertex the kept faces are adjacent as their parents are. -/
  adj_old : ∀ {k k'}, kv k = kv k' → (D'.Adj (.inl k) (.inl k') ↔ D.Adj (old k) (old k'))
  /-- Every adjacency of parent faces is seen at some vertex. -/
  adj_lift : ∀ {u v}, D.Adj u v → ∃ k k', kv k = kv k' ∧ old k = u ∧ old k' = v
  /-- The halves of a parent face sit on a connected part of the tree. -/
  connected_old : ∀ u, (T.induce {x | ∃ k, kv k = x ∧ old k = u}).Preconnected
  /-- A face crosses an edge exactly when it is adjacent to a new face of the edge. -/
  cross_iff : ∀ k y, T.Adj (kv k) y → ((∃ k', kv k' = y ∧ old k' = old k) ↔
    ∃ n, edge n = (kv k, y) ∧ D'.Adj (.inl k) (.inr n))
  /-- Adjacent new faces belong to one edge. -/
  edge_eq_of_adj : ∀ {n m}, D'.Adj (.inr n) (.inr m) → edge n = edge m
  /-- The two sides of an edge have the same pattern. -/
  adj_mate : ∀ {n m}, D'.Adj (.inr n) (.inr m) → D'.Adj (.inr (mate n)) (.inr (mate m))
  /-- The two sides meet the same parent faces in the same way. -/
  adj_mate_old : ∀ {k n}, D'.Adj (.inl k) (.inr n) → ∃ k', kv k' = (edge n).2 ∧
    old k' = old k ∧ D'.Adj (.inl k') (.inr (mate n))
  /-- The new faces of an edge that touch one kept face form one arc. -/
  connected_touch : ∀ k x y,
    (D'.induce {a | ∃ n, a = .inr n ∧ edge n = (x, y) ∧ D'.Adj (.inl k) (.inr n)}).Preconnected
  /-- Adjacent kept faces that both touch an edge touch one new face of it. -/
  exists_common_touch : ∀ {k k' n m}, D'.Adj (.inl k) (.inl k') → D'.Adj (.inl k) (.inr n) →
    D'.Adj (.inl k') (.inr m) → edge n = edge m →
    ∃ r, edge r = edge n ∧ D'.Adj (.inl k) (.inr r) ∧ D'.Adj (.inl k') (.inr r)
  /-- Two non-adjacent neighbours of a new face that have another common neighbour have opposite
  faces with another common neighbour. -/
  square_mate : ∀ {n a b a' b' c}, D'.Adj (.inr n) a → D'.Adj (.inr n) b → a ≠ b → ¬ D'.Adj a b →
    D'.Adj a c → D'.Adj b c → c ≠ .inr n → Opposite kv old edge mate (edge n) a a' →
    Opposite kv old edge mate (edge n) b b' →
    ∃ c', c' ≠ .inr (mate n) ∧ D'.Adj a' c' ∧ D'.Adj b' c'
  /-- The sign on the triangles of the children. -/
  sign : K ⊕ N → K ⊕ N → K ⊕ N → SignType
  /-- Kept faces keep the sign of their parents. -/
  sign_old : ∀ {k k' k''}, D'.Adj (.inl k) (.inl k') → D'.Adj (.inl k') (.inl k'') →
    D'.Adj (.inl k'') (.inl k) →
    sign (.inl k) (.inl k') (.inl k'') = σ (old k) (old k') (old k'')
  /-- The group keeps the sign: it preserves the orientation. -/
  sign_smul : ∀ (g : G) {a b c}, D'.Adj a b → D'.Adj b c → D'.Adj c a →
    sign (Sum.map (g • ·) (g • ·) a) (Sum.map (g • ·) (g • ·) b) (Sum.map (g • ·) (g • ·) c) =
      sign a b c
  /-- The other side has the reversed sign. -/
  sign_mate : ∀ {n a b a' b'}, D'.Adj (.inr n) a → D'.Adj a b → D'.Adj b (.inr n) →
    Opposite kv old edge mate (edge n) a a' → Opposite kv old edge mate (edge n) b b' →
    sign (.inr (mate n)) a' b' = -sign (.inr n) a b
  /-- Every edge has a triangle with a new face. -/
  exists_triangle : ∀ x y, T.Adj x y → ∃ n a b, edge n = (x, y) ∧
    D'.Adj (.inr n) a ∧ D'.Adj a b ∧ D'.Adj b (.inr n)
  /-- Every edge has new faces. -/
  exists_edge : ∀ x y, T.Adj x y → ∃ n, edge n = (x, y)
  /-- The new faces of an edge form a connected pattern. -/
  connected_edge : ∀ x y, (D'.induce {a | ∃ n, a = .inr n ∧ edge n = (x, y)}).Preconnected
  /-- The pattern of the new faces of an edge is simply connected: a labelling of the adjacent
  pairs by elements of a group that is trivial around triangles and around induced squares is the
  coboundary of a labelling of the faces. -/
  simplyConnected_edge : ∀ x y (H : Type) [Group H] (ω : N → N → H),
    (∀ m n, edge m = (x, y) → D'.Adj (.inr m) (.inr n) → ω m n * ω n m = 1) →
    (∀ m n r, edge m = (x, y) → D'.Adj (.inr m) (.inr n) → D'.Adj (.inr n) (.inr r) →
      D'.Adj (.inr r) (.inr m) → ω m n * ω n r * ω r m = 1) →
    (∀ m n r t, edge m = (x, y) → m ≠ r → n ≠ t → D'.Adj (.inr m) (.inr n) →
      D'.Adj (.inr n) (.inr r) → D'.Adj (.inr r) (.inr t) → D'.Adj (.inr t) (.inr m) →
      ¬ D'.Adj (.inr m) (.inr r) → ¬ D'.Adj (.inr n) (.inr t) →
      ω m n * ω n r * ω r t * ω t m = 1) →
    ∃ f : N → H, ∀ m n, edge m = (x, y) → D'.Adj (.inr m) (.inr n) → ω m n = (f m)⁻¹ * f n
  /-- The group has no torsion. -/
  torsionFree : ∀ (g : G) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1
  /-- A new face is a disc or a disc with one puncture: its stabiliser is abelian. -/
  stabiliser_comm : ∀ (n : N) (g g' : G), g • n = n → g' • n = n → g * g' = g' * g
  /-- The sides of a new face form one chain, through vertices and ideal vertices. -/
  connected_link : ∀ n a b, D'.Adj (.inr n) a → D'.Adj (.inr n) b → Relation.ReflTransGen
    (fun c d => D'.Adj (.inr n) c ∧ D'.Adj (.inr n) d ∧
      (D'.Adj c d ∨ ∃ e, e ≠ .inr n ∧ D'.Adj c e ∧ D'.Adj d e)) a b
  /-- No side of a new face closes up: only the identity fixes a new face and a neighbour. -/
  free_adj : ∀ (n : N) a (g : G), D'.Adj (.inr n) a → g • n = n →
    Sum.map (g • ·) (g • ·) a = a → g = 1
  /-- Two punctures of one edge share no cusp group: only the identity fixes two new faces of an
  edge. -/
  free_pair : ∀ n m (g : G), edge n = edge m → n ≠ m → g • n = n → g • m = m → g = 1
  /-- Finitely many child faces up to the group. -/
  finite_faces : ∃ E : Finset (K ⊕ N), ∀ a, ∃ g : G, Sum.map (g • ·) (g • ·) a ∈ E
  /-- Finitely many pairs of adjacent child faces up to the group. -/
  finite_adj : ∃ E : Finset ((K ⊕ N) × (K ⊕ N)), ∀ a b, D'.Adj a b →
    ∃ g : G, (Sum.map (g • ·) (g • ·) a, Sum.map (g • ·) (g • ·) b) ∈ E
  /-- The child faces have an invariant colouring with finitely many colours. -/
  exists_colouring : ∃ (n : ℕ) (c : K ⊕ N → Fin n),
    (∀ a b, D'.Adj a b → c a ≠ c b) ∧ ∀ (g : G) a, c (Sum.map (g • ·) (g • ·) a) = c a
  /-- The parent faces have such a colouring. -/
  exists_colouring_old : ∃ (n : ℕ) (c : F → Fin n),
    (∀ u v, D.Adj u v → c u ≠ c v) ∧ ∀ (g : G) u, c (g • u) = c u

namespace TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N)

/-- The vertex of a child face. -/
def vertexOf : K ⊕ N → V := Sum.elim 𝒯.kv fun n => (𝒯.edge n).1

/-- The faces of the child at a vertex. -/
def Child (x : V) : Type := {a : K ⊕ N // 𝒯.vertexOf a = x}

/-- The stabiliser of a vertex moves the faces of its child. -/
instance (x : V) : MulAction (MulAction.stabilizer G x) (𝒯.Child x) where
  smul g a := ⟨Sum.map ((g : G) • ·) ((g : G) • ·) a.1, by
    obtain ⟨a, ha⟩ := a
    show 𝒯.vertexOf (Sum.map _ _ a) = x
    have hg : (g : G) • x = x := g.2
    rcases a with k | n
    · change 𝒯.kv k = x at ha
      simp [vertexOf, 𝒯.kv_smul, ha, hg]
    · change (𝒯.edge n).1 = x at ha
      simp [vertexOf, 𝒯.edge_smul, ha, hg]⟩
  one_smul a := Subtype.ext (by
    show Sum.map _ _ a.1 = a.1
    rcases a.1 with k | n <;> simp)
  mul_smul g h a := Subtype.ext (by
    show Sum.map _ _ a.1 = Sum.map _ _ (Sum.map _ _ a.1)
    rcases a.1 with k | n <;> simp [mul_smul])

/-- The graph of the child at a vertex. -/
def childGraph (x : V) : SimpleGraph (𝒯.Child x) := 𝒯.D'.comap Subtype.val

/-- The sign of the child at a vertex. -/
def childSign (x : V) : 𝒯.Child x → 𝒯.Child x → 𝒯.Child x → SignType :=
  fun a b c => 𝒯.sign a.1 b.1 c.1

/-- The graph of the child is invariant. -/
theorem isInvariant_childGraph (x : V) :
    CoxeterExtension.IsInvariant (MulAction.stabilizer G x) (𝒯.childGraph x) :=
  fun g _ _ h => 𝒯.adj'_smul (g : G) h

variable (hD : CoxeterExtension.IsInvariant G D)

/-- The reflection group of the kept faces at a vertex, inside that of the parent. -/
def vertexGroup (x : V) : Subgroup (CoxeterExtension.Ext hD) :=
  (MulAction.stabilizer G x).map (CoxeterExtension.incl hD) ⊔
    Subgroup.closure (CoxeterExtension.gen hD '' {u | ∃ k, 𝒯.kv k = x ∧ 𝒯.old k = u})

/-- The reflection group of the faces crossing an edge. -/
def edgeGroup (e : V × V) : Subgroup (CoxeterExtension.Ext hD) :=
  (MulAction.stabilizer G e.1 ⊓ MulAction.stabilizer G e.2).map (CoxeterExtension.incl hD) ⊔
    Subgroup.closure (CoxeterExtension.gen hD ''
      {u | ∃ k k', 𝒯.kv k = e.1 ∧ 𝒯.kv k' = e.2 ∧ 𝒯.old k = u ∧ 𝒯.old k' = u})

/-- The translate of the edge `d` by `g` is the edge `e`, both leaving one vertex: `g` is an
element of the group of `e` times an element of the vertex stabiliser that moves `d` to `e`. -/
def SameEdge (e d : V × V) (g : CoxeterExtension.Ext hD) : Prop :=
  ∃ γ : G, γ • e.1 = e.1 ∧ γ • d = e ∧ g * (CoxeterExtension.incl hD γ)⁻¹ ∈ 𝒯.edgeGroup hD e

/-- The inclusion of the kept faces at a vertex among the faces of its child. -/
def keptFace (x : V) (k : {k // 𝒯.kv k = x}) : 𝒯.Child x := ⟨.inl k.1, k.2⟩

/-- An element of the parent group comes from a cusp of the child at `x`: it is the image of an
element written in the vertex stabiliser and the kept faces, which in the child's reflection group
has a nonzero power in a free abelian subgroup of rank two. -/
def IsCuspidal (x : V) (h : CoxeterExtension.Ext hD) : Prop :=
  ∃ (l : List (MulAction.stabilizer G x ⊕ {k // 𝒯.kv k = x})),
    (l.map (Sum.elim (fun g : MulAction.stabilizer G x => CoxeterExtension.incl hD (g : G))
      fun k : {k // 𝒯.kv k = x} => CoxeterExtension.gen hD (𝒯.old k.1))).prod = h ∧
    ∃ (H : Subgroup (CoxeterExtension.Ext (𝒯.isInvariant_childGraph x))) (n : ℕ), n ≠ 0 ∧
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) ∧
      ((l.map (Sum.elim (fun g => CoxeterExtension.incl (𝒯.isInvariant_childGraph x) g)
        fun k => CoxeterExtension.gen (𝒯.isInvariant_childGraph x) (𝒯.keptFace x k))).prod) ^ n
          ∈ H

/-- The condition for gluing: the free abelian subgroups of rank two meet the groups of the
vertices in cusp elements only, every edge group has infinite index in the group of its vertex, so
that no piece is an interval bundle over a side, and each edge group is non-elementary with only
those cusp elements that its pattern shows. -/
structure IsAtoroidal : Prop where
  /-- Tori come from cusps of the children. -/
  cuspidal : ∀ f : Multiplicative (ℤ × ℤ) →* CoxeterExtension.Ext hD, Function.Injective f →
    ∀ (x : V) (h : CoxeterExtension.Ext hD), h ≠ 1 → h ∈ f.range → h ∈ 𝒯.vertexGroup hD x →
      𝒯.IsCuspidal hD x h
  /-- No interval bundles. -/
  relIndex_eq_zero : ∀ e : V × V, 𝒯.T.Adj e.1 e.2 →
    (𝒯.edgeGroup hD e).relIndex (𝒯.vertexGroup hD e.1) = 0
  /-- The surfaces are hyperbolic. -/
  edgeGroup_not_virtually_commutative : ∀ (e : V × V), 𝒯.T.Adj e.1 e.2 →
    ∀ A : Subgroup (CoxeterExtension.Ext hD), A ≤ 𝒯.edgeGroup hD e →
      A.relIndex (𝒯.edgeGroup hD e) ≠ 0 → ∃ a ∈ A, ∃ b ∈ A, a * b ≠ b * a
  /-- No accidental parabolic: a cusp element of an edge group is, up to powers and conjugation
  in that group, the stabiliser of a special new face or the product of the reflections in two
  crossing faces adjacent to one new face. -/
  noAccidental : ∀ (e : V × V) (h : CoxeterExtension.Ext hD), 𝒯.T.Adj e.1 e.2 →
    h ∈ 𝒯.edgeGroup hD e → ¬ IsOfFinOrder h → 𝒯.IsCuspidal hD e.1 h →
    ∃ (c r : CoxeterExtension.Ext hD) (a b : ℤ), c ∈ 𝒯.edgeGroup hD e ∧ a ≠ 0 ∧ b ≠ 0 ∧
      c * h ^ a * c⁻¹ = r ^ b ∧
      ((∃ (γ : G) (n : N), 𝒯.edge n = e ∧ γ • e.1 = e.1 ∧ γ • e.2 = e.2 ∧ γ • n = n ∧
          r = CoxeterExtension.incl hD γ) ∨
        ∃ (n : N) (k k' : K), 𝒯.edge n = e ∧ k ≠ k' ∧ 𝒯.D'.Adj (.inl k) (.inr n) ∧
          𝒯.D'.Adj (.inl k') (.inr n) ∧ ¬ 𝒯.D'.Adj (.inl k) (.inl k') ∧
          r = CoxeterExtension.gen hD (𝒯.old k) * CoxeterExtension.gen hD (𝒯.old k'))

end TreeOfPieces

end Manifold3.Pattern
