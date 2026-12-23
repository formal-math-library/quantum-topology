/-
The graph dual to the boundary of a prism or tube, given by its vertices.
-/
import Canon.Lemmas.TuraevViro.Extended.CellGraph

/-!
# The vertices of the graph of a prism or tube

A graph with arcs on the sphere is given by its vertices when its edges and arcs have names: every
vertex has its vector and the names around it, clockwise.  The graph dual to the boundary of a prism
or tube has one vertex in every 2-cell, and the names around it are those of the edges of the
2-cell.

## Main definitions and results

* `TuraevViro.Cylinder.HasVertices`: a graph has the given vertices, with names around them.
* `TuraevViro.Cylinder.hasVertices_dualGraph`: the graph of a prism or tube.
* `TuraevViro.Cylinder.hasVertices_verticalGraph`, `TuraevViro.Cylinder.hasVertices_faceGraph`: the
  graphs of the pairings.
-/

universe w v u t

namespace TuraevViro.Cylinder

open CategoryTheory MonoidalCategory PivotalCategoryB StringDiagram Autonomous
open StringNet (walk)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {N : Type w}

/-- The names of the edges and arcs at a piece of a drawing: those at the ends below it, those at
the ends above it, and the vertex with the names around it, if the piece is one.  At a crossing the
names change places. -/
inductive PieceEdges : DrawingPiece (colorObj C) (Center C × (C × Bool) × Bool) → List N → List N →
    List ((Σ a : List (End C), VertexSpace a) × List N) → Prop
  /-- A vertex. -/
  | vertex (v : Σ a : List (End C), VertexSpace a) (n : List N) (h : n.length = v.1.length) :
      PieceEdges (.inl v) [] n [(v, n)]
  /-- A lowest point. -/
  | cup (x : C ⊕ Center C) (i : Bool) (e : N) : PieceEdges (.inr (.inl (x, i, false))) [] [e, e] []
  /-- A highest point. -/
  | cap (x : C ⊕ Center C) (i : Bool) (e : N) : PieceEdges (.inr (.inl (x, i, true))) [e, e] [] []
  /-- A crossing. -/
  | crossing (x : Center C × (C × Bool) × Bool) (e e' : N) :
      PieceEdges (.inr (.inr x)) [e, e'] [e', e] []

/-- A part of a drawing with names for its edges and arcs: `r` are the names at the ends below, `s`
those at the ends above, and `V` lists the vertices from below to above. -/
def HasEdges {a : Drawings (crossingCoupons C)} : ∀ {b : Drawings (crossingCoupons C)}, (a ⟶ b) →
    List N → List N → List ((Σ a : List (End C), VertexSpace a) × List N) → Prop
  | _, .nil, r, s, V => r = s ∧ V = []
  | _, .cons d l, r, s, V => ∃ p m n q U W, HasEdges d r (p ++ (m ++ q)) U ∧
      p.length = l.1.1.length ∧ PieceEdges l.1.2.1 m n W ∧ s = p ++ (n ++ q) ∧ V = U ++ W

/-- One part of a drawing above another. -/
theorem HasEdges.comp {a b : Drawings (crossingCoupons C)} {d : a ⟶ b} {r m : List N}
    {U : List ((Σ a : List (End C), VertexSpace a) × List N)} (h : HasEdges d r m U) :
    ∀ {c : Drawings (crossingCoupons C)} {e : b ⟶ c} {s : List N}
      {W : List ((Σ a : List (End C), VertexSpace a) × List N)}, HasEdges e m s W →
        HasEdges (d ≫ e) r s (U ++ W)
  | _, .nil, s, W, h' => by
    obtain ⟨rfl, rfl⟩ := h'
    rwa [List.append_nil]
  | _, .cons e l, s, W, h' => by
    obtain ⟨p, m', n, q, U', W', h₁, hp, hx, rfl, rfl⟩ := h'
    exact ⟨p, m', n, q, U ++ U', W', h.comp h₁, hp, hx, rfl, (List.append_assoc _ _ _).symm⟩

/-- A part of a drawing with strands on its left. -/
theorem HasEdges.left {a : Drawings (crossingCoupons C)} {p : List (End C)} {P r : List N}
    (hP : P.length = p.length) : ∀ {b : Drawings (crossingCoupons C)} {d : a ⟶ b} {s : List N}
      {U : List ((Σ a : List (End C), VertexSpace a) × List N)}, HasEdges d r s U →
        HasEdges ((leftStrands p).map d) (P ++ r) (P ++ s) U
  | _, .nil, s, U, h => ⟨congrArg (P ++ ·) h.1, h.2⟩
  | _, .cons d l, s, U, h => by
    obtain ⟨p', m, n, q, U', W', h₁, hp, hx, rfl, rfl⟩ := h
    have := h₁.left hP
    rw [← List.append_assoc] at this ⊢
    exact ⟨P ++ p', m, n, q, U', W', this, by
      change _ = (p ++ l.1.1).length
      rw [List.length_append, List.length_append, hP, hp], hx, rfl, rfl⟩

/-- A part of a drawing with strands on its right. -/
theorem HasEdges.right {a : Drawings (crossingCoupons C)} {q : List (End C)} {r : List N}
    (Q : List N) : ∀ {b : Drawings (crossingCoupons C)} {d : a ⟶ b} {s : List N}
      {U : List ((Σ a : List (End C), VertexSpace a) × List N)}, HasEdges d r s U →
        HasEdges ((rightStrands q).map d) (r ++ Q) (s ++ Q) U
  | _, .nil, s, U, h => ⟨congrArg (· ++ Q) h.1, h.2⟩
  | _, .cons d l, s, U, h => by
    obtain ⟨p', m, n, q', U', W', h₁, hp, hx, rfl, rfl⟩ := h
    have := h₁.right (q := q) Q
    rw [List.append_assoc, List.append_assoc] at this ⊢
    exact ⟨p', m, n, q' ++ Q, U', W', this, hp, hx, rfl, rfl⟩

/-- A piece between vertical strands. -/
theorem HasEdges.layer {x : DrawingPiece (colorObj C) (Center C × (C × Bool) × Bool)} {m n : List N}
    {W : List ((Σ a : List (End C), VertexSpace a) × List N)} (h : PieceEdges x m n W)
    {p q a b : List (End C)} (ha hb) {P : List N} (hP : P.length = p.length) (Q : List N) :
    HasEdges (drawingLayer (crossingCoupons C) p x q a b ha hb) (P ++ (m ++ Q)) (P ++ (n ++ Q)) W :=
  ⟨P, m, n, Q, [], W, ⟨rfl, rfl⟩, hP, h, rfl, rfl⟩

/-- A piece alone. -/
theorem HasEdges.piece {x : DrawingPiece (colorObj C) (Center C × (C × Bool) × Bool)} {m n : List N}
    {W : List ((Σ a : List (End C), VertexSpace a) × List N)} (h : PieceEdges x m n W)
    {a b : List (End C)} (ha hb) :
    HasEdges (drawingLayer (crossingCoupons C) [] x [] a b ha hb) m n W := by
  simpa using HasEdges.layer h ha hb (P := []) rfl []

theorem hasEdges_capRight (x : C ⊕ Center C) (i : Bool) (e : N) :
    HasEdges (capRight (crossingCoupons C) x i) [e, e] [] [] :=
  .piece (.cap x i e) rfl rfl

theorem hasEdges_vertexLayer (a : List (End C)) (φ : VertexSpace a) (n : List N)
    (h : n.length = a.length) :
    HasEdges (vertexLayer (crossingCoupons C) a φ) [] n [(⟨a, φ⟩, n)] :=
  .piece (.vertex ⟨a, φ⟩ n h) _ _

theorem hasEdges_eqToHom {a b : Drawings (crossingCoupons C)} (h : a = b) (r : List N) :
    HasEdges (eqToHom h) r r [] := by
  subst h
  exact ⟨rfl, rfl⟩

theorem hasEdges_nestedCaps : ∀ (a : List (End C)) (r : List N), r.length = a.length →
    HasEdges (nestedCaps a) (r ++ r.reverse) [] []
  | [], [], _ => ⟨rfl, rfl⟩
  | e :: a, x :: r, h => by
    have h₁ := hasEdges_nestedCaps a r (Nat.succ_injective h)
    have h₂ := (h₁.right (q := [(e.1, !e.2)]) [x]).left (p := [e]) (P := [x]) rfl
    have h₃ : x :: r ++ (x :: r).reverse = [x] ++ (r ++ r.reverse ++ [x]) := by simp
    rw [h₃]
    exact (hasEdges_eqToHom
      (congrArg (e :: ·) (List.append_assoc a (oppositeEnds a) _).symm) _).comp
        (h₂.comp (hasEdges_capRight e.1 e.2 x))

omit [RightRigidCategory C] in
theorem length_oppositeEnds : ∀ a : List (End C), (oppositeEnds a).length = a.length
  | [] => rfl
  | e :: a => by simp [oppositeEnds, length_oppositeEnds a]

/-- A part of a graph closed by a vertex. -/
theorem hasEdges_closeBy {a : List (End C)}
    {d : drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) a} {r : List N}
    {U : List ((Σ a : List (End C), VertexSpace a) × List N)} (h : HasEdges d [] r U)
    (hr : r.length = a.length) (ψ : VertexSpace (oppositeEnds a)) :
    HasEdges (closeBy a d ψ) [] [] ((⟨_, ψ⟩, r.reverse) :: U) := by
  have := (hasEdges_vertexLayer (oppositeEnds a) ψ r.reverse
    (by rw [List.length_reverse, length_oppositeEnds, hr])).comp
      ((h.right (q := oppositeEnds a) r.reverse).comp (hasEdges_nestedCaps a r hr))
  rwa [List.append_nil] at this

section Cell

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (o : StringNet.Orientation M) (X : E → C) (a : V → C) (X' : E → C)

theorem hasEdges_verticalVertex (d : D) (v : VertexSpace (verticalEnds M o X a X' d))
    (b u t u' : N) : HasEdges (verticalVertex M o X a X' d v) [u, b] [t, u']
      [(⟨_, v⟩, [b, u, t, u'])] := by
  have h₁ := (hasEdges_vertexLayer _ v [b, u, t, u'] rfl).left
    (p := [(.inl (a (M.vert d)), false), sideEnd M o X d]) (P := [u, b]) rfl
  have h₂ := ((hasEdges_capRight (.inl (X (M.edge d))) (o.1 d) b).right
    (q := [(.inl (a (M.vert d)), true), sideEnd M o X' d,
        (.inl (a (M.vert ((M.rot⁻¹ * M.flip) d))), false)]) [u, t, u']).left
      (p := [(.inl (a (M.vert d)), false)]) (P := [u]) rfl
  have h₃ := (hasEdges_capRight (.inl (a (M.vert d))) false u).right
    (q := [sideEnd M o X' d, (.inl (a (M.vert ((M.rot⁻¹ * M.flip) d))), false)]) [t, u']
  exact h₁.comp (h₂.comp h₃)

theorem hasEdges_verticalVertices (v : ∀ d, VertexSpace (verticalEnds M o X a X' d)) {x : C}
    (b u t : D → N) (c : N) :
    ∀ (n : ℕ) (d : D) (h : a (M.vert ((⇑(M.rot⁻¹ * M.flip))^[n] d)) = x)
      (_ : u ((⇑(M.rot⁻¹ * M.flip))^[n] d) = c), HasEdges (verticalVertices M o X a X' v n d h)
        (u d :: ((List.iterate (⇑(M.rot⁻¹ * M.flip)) d n).map b ++ [c]))
        ((List.iterate (⇑(M.rot⁻¹ * M.flip)) d n).map t)
        ((List.iterate (⇑(M.rot⁻¹ * M.flip)) d n).map fun x =>
          (⟨_, v x⟩, [b x, u x, t x, u ((M.rot⁻¹ * M.flip) x)]))
  | 0, _, _, rfl => .piece (.cap _ _ _) _ _
  | n + 1, d, h, hc => by
    have h₁ := hasEdges_verticalVertices v b u t c n ((M.rot⁻¹ * M.flip) d) h hc
    exact ((hasEdges_verticalVertex M o X a X' d (v d) (b d) (u d) (t d)
      (u ((M.rot⁻¹ * M.flip) d))).right _).comp (h₁.left (p := [sideEnd M o X' d]) (P := [t d]) rfl)

theorem hasEdges_arcCrossing (x : C) (l r : List (End C)) (u c : N) (n : List N) :
    ∀ y : Option (Center C), HasEdges (arcCrossing x l r y)
      (u :: ((arcEnds y).map (fun _ => c) ++ n)) ((arcEnds y).map (fun _ => c) ++ (u :: n)) []
  | none => ⟨rfl, rfl⟩
  | some y => (HasEdges.piece (.crossing (y, (x, false), false) u c) rfl rfl).right
      (q := l ++ r) n

theorem hasEdges_openDualGraph (y : Option (Center C)) (d : D)
    (φ : VertexSpace (arcEnds y ++ (walk M d).map (sideEnd M o X)))
    (v : ∀ d, VertexSpace (verticalEnds M o X a X' d)) (b u t : D → N) (c : N) :
    HasEdges (openDualGraph M o X a X' y d φ v) []
      ((arcEnds y).map (fun _ => c) ++ (walk M d).map t)
      ((⟨_, φ⟩, (arcEnds y).map (fun _ => c) ++ (walk M d).map b) ::
        (walk M d).map fun x => (⟨_, v x⟩, [b x, u x, t x, u ((M.rot⁻¹ * M.flip) x)])) := by
  have h₁ : HasEdges (cupRight (crossingCoupons C) (.inl (a (M.vert d))) false) [] [u d, u d] [] :=
    .piece (.cup _ _ _) _ _
  have h₂ := ((hasEdges_vertexLayer _ φ ((arcEnds y).map (fun _ => c) ++ (walk M d).map b)
    (by simp)).right (q := [(.inl (a (M.vert d)), true)]) [u d]).left
      (p := [(.inl (a (M.vert d)), false)]) (P := [u d]) rfl
  have h₃ := hasEdges_arcCrossing (a (M.vert d)) ((walk M d).map (sideEnd M o X))
    [(.inl (a (M.vert d)), true)] (u d) c ((walk M d).map b ++ [u d]) y
  have h₄ := (hasEdges_verticalVertices M o X a X' v b u t (u d) _ d
    (congrArg (fun d => a (M.vert d)) Function.iterate_minimalPeriod)
    (congrArg u Function.iterate_minimalPeriod)).left
      (p := arcEnds y) (P := (arcEnds y).map fun _ => c) (by simp)
  rw [← List.append_assoc] at h₃
  exact h₁.comp (h₂.comp (h₃.comp h₄))

end Cell

variable [PivotalCategoryB C]

/-- The graph `G` has the vertices `V`: its edges and arcs can be named so that `V` lists the
vertices with their ends, their vectors and the names around them, clockwise. -/
def HasVertices (G : ColoredSphereGraphWithArcs C)
    (V : List ((Σ a : List (End C), VertexSpace a) × List N)) : Prop :=
  ∃ D : drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) [],
    G = Quot.mk _ D ∧ HasEdges D [] [] V

/-- The graph that pairs the vectors of a 2-cell with those of the same 2-cell turned over has two
vertices, joined by parallel strands. -/
theorem hasVertices_faceGraph (a : List (End C)) (φ : VertexSpace a)
    (ψ : VertexSpace (oppositeEnds a)) (n : List N) (hn : n.length = a.length) :
    HasVertices (faceGraph a φ ψ) [(⟨_, ψ⟩, n.reverse), (⟨_, φ⟩, n)] :=
  ⟨_, rfl, hasEdges_closeBy (hasEdges_vertexLayer a φ n hn) hn ψ⟩

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (o : StringNet.Orientation M) (X : E → C) (a : V → C) (X' : E → C)

/-- The graph that pairs the vectors of the two sides of a vertical 2-cell has two vertices, joined
by four parallel strands. -/
theorem hasVertices_verticalGraph (d : D) (v : VertexSpace (verticalEnds M o X a X' d))
    (w : VertexSpace (verticalEnds M o X a X' (M.flip d))) (b u t u' : N) :
    HasVertices (verticalGraph M o X a X' d v w)
      [(⟨_, w⟩, [b, u', t, u]), (⟨_, v⟩, [b, u, t, u'])] := by
  refine ⟨_, rfl, (hasEdges_vertexLayer _ w [b, u', t, u] rfl).comp
    ((HasEdges.layer (.vertex ⟨_, v⟩ [b, u, t, u'] rfl) _ _ (P := [b]) rfl [u', t, u]).comp ?_)⟩
  exact ((hasEdges_capRight _ _ b).right [u, t, u', u', t, u]).comp
    ((((hasEdges_capRight _ _ u').right [t, u]).left (P := [u, t]) rfl).comp
      ((((hasEdges_capRight _ _ t).right [u]).left (P := [u]) rfl).comp (hasEdges_capRight _ _ u)))

/-- **The graph of a prism or tube is dual to its boundary.**  Let `bottom x` and `top x` be names
for the edges of the 3-cell under and over the side `x` of the 2-cell, `up x` for the one over the
start of `x` and `arc` for the longitude of a tube.  Then the graph has a vertex in every 2-cell of
the boundary, and the names around it are those of the edges of the 2-cell. -/
theorem hasVertices_dualGraph (y : Option (Center C)) (d : D)
    (φ : VertexSpace (arcEnds y ++ (walk M d).map (sideEnd M o X)))
    (v : ∀ d, VertexSpace (verticalEnds M o X a X' d))
    (ψ : VertexSpace (oppositeEnds (arcEnds y ++ (walk M d).map (sideEnd M o X'))))
    (bottom up top : D → N) (arc : N) :
    HasVertices (dualGraph M o X a X' y d φ v ψ)
      ((⟨_, ψ⟩, ((arcEnds y).map (fun _ => arc) ++ (walk M d).map top).reverse) ::
        (⟨_, φ⟩, (arcEnds y).map (fun _ => arc) ++ (walk M d).map bottom) ::
          (walk M d).map fun x =>
            (⟨_, v x⟩, [bottom x, up x, top x, up ((M.rot⁻¹ * M.flip) x)])) :=
  ⟨_, rfl, hasEdges_closeBy (hasEdges_openDualGraph M o X a X' y d φ v bottom up top arc)
    (by simp) ψ⟩

end TuraevViro.Cylinder
