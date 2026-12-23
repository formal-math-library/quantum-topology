/-
The split graph of a surface in a complex of cells and tracked maps between such graphs.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Shortcuts
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Curve
import Canon.Lemmas.NormalSurfaces.Knottedness.Normal

/-!
# The split graph of a surface

A two-sided surface in a complex of cells is given by its points on the edges and its arcs. Its
split graph has the vertices of the complex and two copies of every point, one for each side;
they are joined along the segments of the edges and, on either side, along the surface. Every
node has a vertex of the complex, and three vertices of one cell span a face for moves of walks.

A tracking of a surface `Q` by a surface `P` maps points to points, each with a track, so that
steps along `Q` have shortcuts along `P` and segments of the edges between nodes of `Q` have
shortcuts in the split graph of `P`. Sides are kept, and trackings compose.

## Main definitions

* `PatternedComplex.Vertex`, `PatternedComplex.CellFill`.
* `PatternedComplex.Pattern.SurfaceStep`, `PatternedComplex.Pattern.SplitStep`.
* `PatternedComplex.Pattern.IsTracking`, `PatternedComplex.Pattern.IsTrackedWithin`.

## Main results

* `PatternedComplex.Pattern.IsTrackedWithin.trans`: trackings compose.
* `PatternedComplex.Pattern.isShortcut_of_sameCurve`: along a curve in one cell.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv LowDimensionalTopology.Tower StateCircles

variable (C : PatternedComplex)

/-- The vertices of the complex. -/
abbrev Vertex : Type :=
  Quotient C.vertexSetoid

/-- The vertex at the tail of a dart. -/
def vertexOf (d : Fin C.size) : C.Vertex :=
  Quotient.mk _ d

/-- The vertices of the cell of a dart. -/
def cellVertices (d : Fin C.size) : Set C.Vertex :=
  C.vertexOf '' {x | C.cellSetoid d x}

/-- Three vertices of one cell, in any order and not always different. -/
def CellFill (a b c : C.Vertex) : Prop :=
  ∃ d, a ∈ C.cellVertices d ∧ b ∈ C.cellVertices d ∧ c ∈ C.cellVertices d

variable {C}

/-- The tail of a dart of a cell is a vertex of it. -/
theorem vertexOf_mem_cellVertices {d x : Fin C.size} (h : C.cellSetoid d x) :
    C.vertexOf x ∈ C.cellVertices d :=
  ⟨x, h, rfl⟩

/-- The head of a dart of a cell is a vertex of it. -/
theorem vertexOf_flip_mem_cellVertices {d x : Fin C.size} (h : C.cellSetoid d x) :
    C.vertexOf (C.flip x) ∈ C.cellVertices d :=
  vertexOf_mem_cellVertices (Setoid.trans' _ h (circleSetoid_right C.rot C.flip x))

/-- Any three vertices of a cell make a face. -/
theorem cellFill_of_mem (d : Fin C.size) :
    ∀ a ∈ C.cellVertices d, ∀ b ∈ C.cellVertices d, ∀ c ∈ C.cellVertices d, C.CellFill a b c :=
  fun _ ha _ hb _ hc => ⟨d, ha, hb, hc⟩

/-- A vertex taken three times is a face. -/
theorem cellFill_self (a : C.Vertex) : C.CellFill a a a := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep a
  have := vertexOf_mem_cellVertices (C := C) (Setoid.refl' C.cellSetoid d)
  exact ⟨d, this, this, this⟩

/-- A face may be read backwards. -/
theorem CellFill.symm {a b c : C.Vertex} (h : C.CellFill a b c) : C.CellFill c b a :=
  let ⟨d, ha, hb, hc⟩ := h
  ⟨d, hc, hb, ha⟩

/-- The glued dart starts at the head of the dart. -/
theorem vertexOf_glue {d : Fin C.size} (h : C.kind d = .glued) :
    C.vertexOf (C.glue d) = C.vertexOf (C.flip d) := by
  have hk : C.kind (C.glue d) = .glued := (C.kind_glue d).trans h
  refine Quotient.sound ?_
  refine Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩)) ?_
  rw [C.glue_glue, next_apply]
  exact Setoid.symm' _ (Relation.EqvGen.rel _ _ (Or.inl rfl))

namespace Pattern

variable (P : C.Pattern)

/-- A step along the surface: along an arc, to the other end of the edge or to the glued
region. -/
def SurfaceStep (p q : Point P.count) : Prop :=
  q = P.arc p ∨ q = P.flipPoint p ∨ q = P.gluePoint p

/-- The vertex at the tail of the dart of a point. -/
def pointVertex {count : Fin C.size → ℕ} (p : Point count) : C.Vertex :=
  C.vertexOf p.1

/-- The nodes of the split graph: two copies of every point, named by their sides, and the
vertices. -/
abbrev SplitNode : Type :=
  (Point P.count × Bool) ⊕ C.Vertex

/-- The vertex of a node. -/
def nodeVertex : P.SplitNode → C.Vertex :=
  Sum.elim (fun u => pointVertex u.1) id

variable {P} in
/-- The node at the start of the segment after a place: a corner, or the upper side of the point
before it. -/
def segTail (s : Point P.count → Bool) (x : Place P.count) : P.SplitNode :=
  if h : x.2.1 = 0 then .inr (C.vertexOf x.1)
  else
    let p : Point P.count := ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩
    .inl (p, s p)

variable {P} in
/-- The node at the end of the segment after a place: a corner, or the lower side of the next
point. -/
def segHead (s : Point P.count → Bool) (x : Place P.count) : P.SplitNode :=
  if h : x.2.1 < P.count x.1 then
    let p : Point P.count := ⟨x.1, ⟨x.2.1, h⟩⟩
    .inl (p, !s p)
  else .inr (C.vertexOf (C.flip x.1))

/-- A step in the split graph: along the surface on one side or along a segment. -/
def SplitStep (s : Point P.count → Bool) (u v : P.SplitNode) : Prop :=
  (∃ p q b, P.SurfaceStep p q ∧ u = .inl (p, b) ∧ v = .inl (q, b)) ∨
    ∃ x, (u = segTail s x ∧ v = segHead s x) ∨ (u = segHead s x ∧ v = segTail s x)

variable {P}

/-- Steps along the surface go both ways. -/
theorem SurfaceStep.symm {p q : Point P.count} (h : P.SurfaceStep p q) : P.SurfaceStep q p := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl (P.arc_arc p).symm
  · exact Or.inr (Or.inl (P.flipPoint_flipPoint p).symm)
  · exact Or.inr (Or.inr (P.gluePoint_gluePoint p).symm)

/-- Steps in the split graph go both ways. -/
theorem SplitStep.symm {s : Point P.count → Bool} {u v : P.SplitNode} (h : P.SplitStep s u v) :
    P.SplitStep s v u := by
  rcases h with ⟨p, q, b, h, rfl, rfl⟩ | ⟨x, h⟩
  · exact Or.inl ⟨q, p, b, h.symm, rfl, rfl⟩
  · exact Or.inr ⟨x, h.symm.imp And.symm And.symm⟩

/-- Both ends of a segment are vertices of the cell of its dart. -/
theorem nodeVertex_seg_mem (s : Point P.count → Bool) (x : Place P.count) :
    P.nodeVertex (segTail s x) ∈ C.cellVertices x.1 ∧
      P.nodeVertex (segHead s x) ∈ C.cellVertices x.1 := by
  have h₁ := vertexOf_mem_cellVertices (C := C) (Setoid.refl' C.cellSetoid x.1)
  have h₂ := vertexOf_flip_mem_cellVertices (C := C) (Setoid.refl' C.cellSetoid x.1)
  constructor
  · unfold segTail
    split_ifs <;> exact h₁
  · unfold segHead
    split_ifs
    exacts [h₁, h₂]

/-- A point seen from the glued region has its vertex in the cell of the point. -/
theorem pointVertex_gluePoint_mem {d : Fin C.size} {p : Point P.count} (h : C.cellSetoid d p.1) :
    pointVertex (P.gluePoint p) ∈ C.cellVertices d := by
  by_cases hk : C.kind p.1 = .glued
  · rw [pointVertex, fst_gluePoint, vertexOf_glue hk]
    exact vertexOf_flip_mem_cellVertices h
  · rw [P.gluePoint_eq_self hk]
    exact vertexOf_mem_cellVertices h

variable {Q : C.Pattern}

/-- The image of a node under a map of points. -/
def mapNode (r : Point Q.count → Point P.count) : Q.SplitNode → P.SplitNode :=
  Sum.map (Prod.map r id) id

/-- The track of a node: that of its point, or standing still at a vertex. -/
def nodeTrack (τ : Point Q.count → List C.Vertex) : Q.SplitNode → List C.Vertex :=
  Sum.elim (fun u => τ u.1) fun v => [v]

/-- `r` and the tracks `τ` follow the surface `Q` along the surface `P`, with the bound `B`. -/
structure IsTracking (B : ℕ) (s : Point P.count → Bool) (t : Point Q.count → Bool)
    (r : Point Q.count → Point P.count) (τ : Point Q.count → List C.Vertex) : Prop where
  /-- Every point has a short track from the vertex of its image to its own. -/
  track : ∀ q, IsTrack C.CellFill B (τ q) (pointVertex (r q)) (pointVertex q)
  /-- A step along `Q` is a short walk along `P`. -/
  surface : ∀ q q', Q.SurfaceStep q q' → IsShortcut C.CellFill P.SurfaceStep pointVertex B
    (τ q ++ (τ q').reverse) (r q) (r q')
  /-- A segment between nodes of `Q` is a short walk in the split graph of `P`. -/
  segment : ∀ x, IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex B
    (nodeTrack τ (segTail t x) ++ (nodeTrack τ (segHead t x)).reverse)
    (mapNode r (segTail t x)) (mapNode r (segHead t x))

variable (Q) in
/-- The surface `Q` has a tracking by `P` with the bound `B`. -/
def IsTrackedWithin (B : ℕ) (s : Point P.count → Bool) (t : Point Q.count → Bool) : Prop :=
  ∃ r τ, IsTracking (P := P) (Q := Q) B s t r τ

variable {B B' : ℕ} {s : Point P.count → Bool} {t : Point Q.count → Bool}
  {r : Point Q.count → Point P.count} {τ : Point Q.count → List C.Vertex}

/-- A walk along the surface is one in the split graph, on either side. -/
theorem isShortcut_inl {w : List C.Vertex} {p q : Point P.count} (b : Bool)
    (h : IsShortcut C.CellFill P.SurfaceStep pointVertex B w p q) :
    IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex B w (.inl (p, b)) (.inl (q, b)) :=
  h.map (fun x => Sum.inl (x, b)) (fun x y hxy => Or.inl ⟨x, y, b, hxy, rfl, rfl⟩) fun _ => rfl

namespace IsTracking

variable (h : IsTracking B s t r τ)
include h

/-- More is allowed with a larger bound. -/
theorem mono (hB : B ≤ B') : IsTracking B' s t r τ :=
  ⟨fun q => (h.track q).mono hB, fun q q' e => (h.surface q q' e).mono hB,
    fun x => (h.segment x).mono hB⟩

/-- The track of a node. -/
theorem isTrack_node (hB : 1 ≤ B) (u : Q.SplitNode) :
    IsTrack C.CellFill B (nodeTrack τ u) (P.nodeVertex (mapNode r u)) (Q.nodeVertex u) := by
  rcases u with ⟨q, b⟩ | v
  · exact h.track q
  · exact (IsTrack.refl v).mono hB

/-- Every step of the split graph has a shortcut. -/
theorem split {u v : Q.SplitNode} (e : Q.SplitStep t u v) :
    IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex B
      (nodeTrack τ u ++ (nodeTrack τ v).reverse) (mapNode r u) (mapNode r v) := by
  rcases e with ⟨p, q, b, e, rfl, rfl⟩ | ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact isShortcut_inl b (h.surface p q e)
  · exact h.segment x
  · simpa using (h.segment x).reverse (fun _ _ e => e.symm) fun _ _ _ e => e.symm

variable {S : C.Pattern} {u : Point S.count → Bool} {r' : Point S.count → Point Q.count}
  {τ' : Point S.count → List C.Vertex}

/-- **Trackings compose.** -/
theorem comp (h' : IsTracking B' t u r' τ') :
    IsTracking (6 * (B + 2) * (B' + 2) + 2) s u (r ∘ r') fun q => τ (r' q) ++ τ' q := by
  have hBB : B + B' ≤ 6 * (B + 2) * (B' + 2) + 2 := by nlinarith
  have hh := h.mono (show B ≤ B + 1 by omega)
  have hh' := h'.mono (show B' ≤ B' + 1 by omega)
  refine ⟨fun q => ((h.track (r' q)).append (h'.track q) (cellFill_self _)).mono hBB,
    fun q q' e => ?_, fun x => ?_⟩
  · have := IsShortcut.bind (R := P.SurfaceStep) (π := pointVertex) hh.track hh.surface
      (hh'.surface q q' e)
    exact (by simpa [List.append_assoc] using this :
      IsShortcut C.CellFill P.SurfaceStep pointVertex _
        ((τ (r' q) ++ τ' q) ++ (τ (r' q') ++ τ' q').reverse) (r (r' q)) (r (r' q'))).mono
      (Nat.le_add_right _ 2)
  · have hnode : ∀ y, MovesWithin C.CellFill 1 (nodeTrack τ (mapNode r' y) ++ nodeTrack τ' y)
        (nodeTrack (fun q => τ (r' q) ++ τ' q) y) := by
      rintro (⟨q, b⟩ | v)
      · exact .refl _ _
      · exact MovesWithin.of_move (show PathMove C.CellFill [v, v] [v] from .repeated [] [] v)
    have hb := IsShortcut.bind (hh.isTrack_node (by omega)) (fun _ _ => hh.split)
      (hh'.segment x)
    have hmap : ∀ y : S.SplitNode, mapNode r (mapNode r' y) = mapNode (r ∘ r') y := by
      rintro (⟨q, b⟩ | v) <;> rfl
    rw [hmap, hmap] at hb
    have h₁ := hnode (segTail u x)
    have h₂ := (hnode (segHead u x)).reverse fun _ _ _ e => e.symm
    exact (hb.moves (B' := 2)
      (by simpa [List.append_assoc] using (h₁.append_right _).trans (h₂.append_left _))).mono le_rfl

end IsTracking

/-- Tracked surfaces compose. -/
theorem IsTrackedWithin.trans {S : C.Pattern} {u : Point S.count → Bool}
    (h : IsTrackedWithin Q B s t) (h' : IsTrackedWithin S B' t u) :
    IsTrackedWithin S (6 * (B + 2) * (B' + 2) + 2) s u :=
  let ⟨_, _, hr⟩ := h
  let ⟨_, _, hr'⟩ := h'
  ⟨_, _, hr.comp hr'⟩

/-- A surface tracks itself. -/
theorem IsTrackedWithin.refl (s : Point P.count → Bool) : IsTrackedWithin P 2 s s := by
  refine ⟨id, fun p => [pointVertex p], fun p => (IsTrack.refl _).mono (by norm_num),
    fun p q e => ?_, fun x => ?_⟩
  · exact ⟨[p, q], rfl, rfl, by simpa using e, le_rfl, .refl _ _⟩
  · refine ⟨[segTail s x, segHead s x], ?_, ?_, ?_, le_rfl, ?_⟩
    · simp [mapNode]
    · simp [mapNode]
    · exact List.isChain_pair.2 (Or.inr ⟨x, Or.inl ⟨rfl, rfl⟩⟩)
    · have : ∀ y : P.SplitNode, nodeTrack (fun p => [pointVertex p]) y = [P.nodeVertex y] := by
        rintro (⟨p, b⟩ | v) <;> rfl
      rw [this, this]
      exact .refl _ _

/-- More is allowed with a larger bound. -/
theorem IsTrackedWithin.mono (h : IsTrackedWithin Q B s t) (hB : B ≤ B') :
    IsTrackedWithin Q B' s t :=
  let ⟨r, τ, hr⟩ := h
  ⟨r, τ, hr.mono hB⟩

/-- **Along a curve**: two points of a curve, or their copies in glued regions, are joined by a
short walk along the surface that stays at one cell. -/
theorem isShortcut_of_sameCurve {p q x y : Point P.count} (h : P.SameCurve p q)
    (hx : x = p ∨ x = P.gluePoint p) (hy : y = q ∨ y = P.gluePoint q) :
    IsShortcut C.CellFill P.SurfaceStep pointVertex (Fintype.card (Point P.count) + 2)
      [pointVertex x, pointVertex y] x y := by
  let R : Point P.count → Point P.count → Prop := fun a b => b = P.arc a ∨ b = P.flipPoint a
  have hR : ∀ a b, R a b → R b a := by
    rintro a b (rfl | rfl)
    · exact Or.inl (P.arc_arc a).symm
    · exact Or.inr (P.flipPoint_flipPoint a).symm
  obtain ⟨l, hl₀, hl₁, hl, hlen⟩ :=
    exists_chain_length_le_card hR (h : Relation.EqvGen R p q)
  have key : ∀ (l : List (Point P.count)), l.IsChain R → ∀ c, l.head? = some c → ∀ a ∈ l,
      C.cellSetoid c.1 a.1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      intro c hc b hb
      obtain rfl : a = c := by simpa using hc
      rcases List.mem_cons.1 hb with rfl | hb
      · exact Setoid.refl' _ _
      cases l with
      | nil => simp at hb
      | cons a' l =>
        obtain ⟨haa, hl'⟩ := List.isChain_cons_cons.1 hl
        refine Setoid.trans' _ ?_ (ih hl' a' rfl b hb)
        rcases haa with rfl | rfl
        · exact cellSetoid_of_sameRegion (P.sameRegion_arc a)
        · rw [fst_flipPoint]
          exact circleSetoid_right C.rot C.flip a.1
  have hcell : ∀ a ∈ l, C.cellSetoid p.1 a.1 := key l hl p hl₀
  have hin : ∀ a ∈ l, pointVertex a ∈ C.cellVertices p.1 := fun a ha =>
    vertexOf_mem_cellVertices (hcell a ha)
  have hstep : l.IsChain P.SurfaceStep := hl.imp fun a b e => e.imp_right Or.inl
  -- the copies at the two ends
  obtain ⟨m, hm₀, hm₁, hm, hmlen, hmmem⟩ : ∃ m : List (Point P.count),
      m.head? = some x ∧ m.getLast? = some q ∧ m.IsChain P.SurfaceStep ∧
        m.length ≤ l.length + 1 ∧ ∀ a ∈ m, pointVertex a ∈ C.cellVertices p.1 := by
    rcases hx with rfl | rfl
    · exact ⟨l, hl₀, hl₁, hstep, Nat.le_succ _, hin⟩
    · refine ⟨P.gluePoint p :: l, rfl, by rw [List.getLast?_cons, hl₁]; rfl,
        List.isChain_cons.2 ⟨fun b hb => ?_, hstep⟩, le_rfl, List.forall_mem_cons.2
          ⟨pointVertex_gluePoint_mem (Setoid.refl' _ _), hin⟩⟩
      rw [hl₀, Option.mem_def, Option.some.injEq] at hb
      exact hb ▸ Or.inr (Or.inr (P.gluePoint_gluePoint p).symm)
  rcases hy with rfl | rfl
  · exact IsShortcut.of_filled (cellFill_of_mem p.1) hm₀ hm₁ hm (by omega) hmmem
  refine IsShortcut.of_filled (cellFill_of_mem p.1) (l := m ++ [P.gluePoint q])
    (by rw [List.head?_append, hm₀]; rfl) (by simp)
    (hm.append (List.isChain_singleton _) fun a ha b hb => ?_)
    (by simp only [List.length_append, List.length_singleton]; omega)
    fun a ha => (List.mem_append.1 ha).elim (hmmem a) fun e => ?_
  · rw [hm₁, Option.mem_def, Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    exact ha ▸ hb ▸ Or.inr (Or.inr rfl)
  · rw [List.mem_singleton.1 e]
    exact pointVertex_gluePoint_mem (hcell q (List.mem_of_getLast? hl₁))

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
