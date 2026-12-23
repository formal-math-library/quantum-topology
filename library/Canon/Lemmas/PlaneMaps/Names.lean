/-
Drawings of coloured graphs with names for the edges.
-/
import Canon.CategoryTheory.Monoidal.Spherical.GraphEvaluation

/-!
# Drawings with names for the edges

The edges of a drawing are given names, one name all along an edge. The drawing then shows a graph
by its vertices: each has its ends in cyclic order with the names of their edges, and a vector.

## Main definitions

* `CategoryTheory.PivotalCategoryB.NamedVertex`: a vertex with the names of its edges.
* `CategoryTheory.PivotalCategoryB.HasNames`: a drawing with names for its edges.
* `CategoryTheory.PivotalCategoryB.IsConnectedDrawing`: the graph of a drawing is connected.
* `CategoryTheory.PivotalCategoryB.SameVertices`: two families of vertices are the same up to
  their order and the choice of a first end at each.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w t v u z

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}

/-- A vertex whose edges have names in `E`: its ends in clockwise order, each with the name of its
edge, and the vector. -/
abbrev NamedVertex (obj : L → C) (E : Type z) : Type max t v z :=
  Σ n : List ((L × Bool) × E), (𝟙_ C ⟶ rowObj (endRow obj (n.map _root_.Prod.fst)))

variable {obj : L → C} {X : Type w} (K : X → SignedCoupon obj) {E : Type z}

/-- The drawing `d` with names for its edges: `r` are the named ends below, `s` those above, and
`T` lists the pieces from below to above, the vertices with their named ends and the turning
points with the name of the edge. -/
inductive HasNames : ∀ {a b : Drawings K}, (a ⟶ b) → List ((L × Bool) × E) →
    List ((L × Bool) × E) → List (NamedVertex obj E ⊕ E) → Prop
  /-- Vertical strands. -/
  | id (r : List ((L × Bool) × E)) : HasNames (𝟙 (drawingRow K (r.map _root_.Prod.fst))) r r []
  /-- A vertex above. -/
  | vertex {a b c : List (L × Bool)} {d : drawingRow K a ⟶ drawingRow K b}
      {r : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)}
      (p q : List ((L × Bool) × E)) (v : NamedVertex obj E) (ha hb) :
      HasNames d r (p ++ q) T →
      HasNames (d ≫ drawingLayer K (p.map _root_.Prod.fst) (.inl ⟨v.1.map _root_.Prod.fst, v.2⟩)
        (q.map _root_.Prod.fst) b c ha hb) r (p ++ (v.1 ++ q)) (T ++ [.inl v])
  /-- A lowest point above. -/
  | cup {a b c : List (L × Bool)} {d : drawingRow K a ⟶ drawingRow K b}
      {r : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)}
      (p q : List ((L × Bool) × E)) (x : L) (i : Bool) (e : E) (ha hb) :
      HasNames d r (p ++ q) T →
      HasNames (d ≫ drawingLayer K (p.map _root_.Prod.fst) (.inr (.inl (x, i, false)))
        (q.map _root_.Prod.fst) b c ha hb) r (p ++ ([((x, i), e), ((x, !i), e)] ++ q))
          (T ++ [.inr e])
  /-- A highest point above. -/
  | cap {a b c : List (L × Bool)} {d : drawingRow K a ⟶ drawingRow K b}
      {r : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)}
      (p q : List ((L × Bool) × E)) (x : L) (i : Bool) (e : E) (ha hb) :
      HasNames d r (p ++ ([((x, i), e), ((x, !i), e)] ++ q)) T →
      HasNames (d ≫ drawingLayer K (p.map _root_.Prod.fst) (.inr (.inl (x, i, true)))
        (q.map _root_.Prod.fst) b c ha hb) r (p ++ q) (T ++ [.inr e])

/-- The names at a piece. -/
def pieceNames : NamedVertex obj E ⊕ E → List E :=
  Sum.elim (fun v => v.1.map _root_.Prod.snd) fun e => [e]

/-- The vertices among the pieces. -/
def verticesOf (T : List (NamedVertex obj E ⊕ E)) : List (NamedVertex obj E) :=
  T.filterMap Sum.getLeft?

@[simp]
theorem verticesOf_append (T T' : List (NamedVertex obj E ⊕ E)) :
    verticesOf (T ++ T') = verticesOf T ++ verticesOf T' :=
  List.filterMap_append

@[simp]
theorem verticesOf_inl (v : NamedVertex obj E) : verticesOf [.inl v] = [v] := rfl

@[simp]
theorem verticesOf_inr (e : E) : verticesOf (obj := obj) [.inr e] = [] := rfl

theorem mem_verticesOf {v : NamedVertex obj E} {T : List (NamedVertex obj E ⊕ E)} :
    v ∈ verticesOf T ↔ .inl v ∈ T := by
  simp [verticesOf, List.mem_filterMap]

/-- The ends at the vertices with their directions and the names of their edges. -/
abbrev vertexEnds (T : List (NamedVertex obj E ⊕ E)) : List (Bool × E) :=
  (verticesOf T).flatMap fun v => v.1.map fun a => (a.1.2, a.2)

/-- A drawing shows a connected graph: names that are the same at all ends of every vertex are the
same everywhere, and a vertex without ends is alone. -/
def IsConnectedDrawing (D : drawingRow K [] ⟶ drawingRow K []) : Prop :=
  ∀ T : List (NamedVertex obj Bool ⊕ Bool), HasNames K D [] [] T →
    (∀ t ∈ T, ∀ i ∈ pieceNames t, ∀ j ∈ pieceNames t, i = j) →
      ∃ i, ∀ t ∈ T, (∀ j ∈ pieceNames t, j = i) ∧ (pieceNames t = [] → T = [t])

variable [PivotalCategoryB C]

/-- A vertex with its first end moved to the last place, its vector moved by the cyclic
isomorphism. -/
def NamedVertex.turn (v : NamedVertex obj E) : NamedVertex obj E :=
  match v with
  | ⟨[], φ⟩ => ⟨[], φ⟩
  | ⟨((x, i), e) :: n, φ⟩ => ⟨n ++ [((x, i), e)],
      (denote K).map (bendVertex K x i (n.map _root_.Prod.fst) φ) ≫
        eqToHom (congrArg (fun a => rowObj (endRow obj a)) (show n.map _root_.Prod.fst ++ [(x, i)] =
          (n ++ [((x, i), e)]).map _root_.Prod.fst by simp))⟩

/-- Two families of vertices are the same up to their order and the choice of the first end at each
vertex. -/
def SameVertices (V V' : List (NamedVertex obj E)) : Prop :=
  ∃ W, V.Perm W ∧ List.Forall₂ (Relation.EqvGen fun v v' => v' = NamedVertex.turn K v) W V'

end CategoryTheory.PivotalCategoryB
