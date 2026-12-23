/-
The blocks of a triangulated surface exist and are glued along their outlets.
-/
import Canon.Published3.Surface.TriangleBlocks
import Mathlib.Data.Fintype.Pi

/-!
# The block decomposition of a triangulated surface

Every triangle `f` of an ideal triangulation `T` contributes blocks, in the sense of
`Published3.IsTriangleBlocks`, and the blocks of all triangles are glued along a partial matching of
their outlets.

The arcs that count as a side of `f`, in the matrix of `f`, are none for a side on the boundary, two
for the loop around a folded edge, and one for any other side.  With these numbers the existence of
the blocks is a finite check.  For the gluing an outlet of a block counts as one half of an arc and
any other vertex as a whole arc.  The blocks of `f` have as many edges as the matrix of `f`, so no
edges cancel, and the number of edges at an arc determines how much of it they take.  Over all
triangles this is at most one arc.

## Main results

In the namespace `Published3.TriangleBlocks`:

* `exists_isTriangleBlocks`: every triangle contributes blocks.
* `isGluing`: the blocks of all triangles are glued along a partial matching of their outlets.
* `arrowMatrix_gluedGraph`: the matrix of the blocks of all triangles is the sum over the triangles.
-/

namespace Published3.TriangleBlocks

open Cluster Surface

/-! ### The pieces in coordinates -/

/-- The arcs of a puzzle piece in which `s k` arcs count as the side `k` of the triangle. -/
abbrev Piece (s : Fin 3 → Fin 3) : Type :=
  {x : Fin 3 × Fin 2 // (x.2 : ℕ) < s x.1}

/-- The matrix of a triangle, for an arc that counts as the side `x.1` and one that counts as the
side `y.1`. -/
def pieceMatrix (x y : Fin 3 × Fin 2) : ℤ :=
  if x.1 = y.1 + 1 then 1 else if y.1 = x.1 + 1 then -1 else 0

/-- The block of type `t` with the vertices in the list `l`, if the list is a list of different arcs
of the right length. -/
def pieceBlock (s : Fin 3 → Fin 3) (t : BlockType) (l : List (Fin 3 × Fin 2)) :
    List (Block (Piece s)) :=
  if h : l.length = t.card ∧ l.Nodup ∧ ∀ x ∈ l, (x.2 : ℕ) < s x.1 then
    [⟨t, fun i => ⟨l[i.cast h.1.symm], h.2.2 _ (List.getElem_mem _)⟩, fun i j e =>
      Fin.ext ((h.2.1.getElem_inj_iff).1 (congrArg Subtype.val e))⟩]
  else []

/-- The number of sides as which `c` arcs count. -/
def count (s : Fin 3 → Fin 3) (c : Fin 3) : ℕ :=
  (Finset.univ.filter fun k => s k = c).card

/-- The blocks of a puzzle piece. -/
def pieceBlocks (s : Fin 3 → Fin 3) : List (Block (Piece s)) :=
  let sides (c : Fin 3) : List (Fin 3) := (List.finRange 3).filter fun k => s k = c
  match count s 2, count s 0 with
  | 0, 0 => pieceBlock s .II [(0, 0), (2, 0), (1, 0)]
  | 0, 1 => (sides 0).flatMap fun k => pieceBlock s .I [(k + 2, 0), (k + 1, 0)]
  | 1, 0 => (sides 2).flatMap fun k =>
    pieceBlock s .IV [(k + 1, 0), (k + 2, 0), (k, 0), (k, 1)]
  | 1, 1 => (sides 0).flatMap fun k =>
    if s (k + 1) = 1 then pieceBlock s .IIIa [(k + 1, 0), (k + 2, 0), (k + 2, 1)]
    else pieceBlock s .IIIb [(k + 2, 0), (k + 1, 0), (k + 1, 1)]
  | 2, 0 => (sides 1).flatMap fun k =>
    pieceBlock s .V [(k, 0), (k + 2, 0), (k + 2, 1), (k + 1, 0), (k + 1, 1)]
  | 2, 1 => (sides 0).flatMap fun k =>
    pieceBlock s .I [(k + 2, 0), (k + 1, 0)] ++ pieceBlock s .I [(k + 2, 0), (k + 1, 1)] ++
      pieceBlock s .I [(k + 2, 1), (k + 1, 0)] ++ pieceBlock s .I [(k + 2, 1), (k + 1, 1)]
  | 3, 0 =>
    pieceBlock s .II [(0, 0), (2, 0), (1, 0)] ++ pieceBlock s .II [(0, 0), (2, 1), (1, 1)] ++
      pieceBlock s .II [(0, 1), (2, 0), (1, 1)] ++ pieceBlock s .II [(0, 1), (2, 1), (1, 0)]
  | _, _ => []

/-- The blocks of a puzzle piece have the right types, and their edges are those of its matrix. -/
theorem pieceBlocks_spec : ∀ s : Fin 3 → Fin 3,
    (pieceBlocks s).map (·.type) ∈ pieceTypes (count s 2) (count s 0) ∧
    ∀ p : Piece s × Piece s, arrowMatrix (gluedGraph (pieceBlocks s).get) p.1 p.2 =
      pieceMatrix p.1.1 p.2.1 := by
  decide +kernel

section Lists

variable {X Y : Type*}

/-- A block carried along an injective map of the vertices. -/
def mapBlock (φ : X ↪ Y) (b : Block X) : Block Y :=
  ⟨b.type, b.vertex.trans φ⟩

variable [DecidableEq Y] (φ : X ↪ Y)

/-- The edges between two vertices are carried along. -/
theorem arrows_mapBlock [DecidableEq X] (b : Block X) (x y : X) :
    (mapBlock φ b).arrows (φ x) (φ y) = b.arrows x y :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    if_congr (and_congr φ.injective.eq_iff φ.injective.eq_iff) rfl rfl

/-- There are no edges at other vertices. -/
theorem arrows_mapBlock_eq_zero (b : Block X) {u v : Y}
    (h : u ∉ Set.range φ ∨ v ∉ Set.range φ) : (mapBlock φ b).arrows u v = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg ?_
  rintro ⟨rfl, rfl⟩
  exact h.elim (fun h => h ⟨_, rfl⟩) fun h => h ⟨_, rfl⟩

/-- The edges of the blocks in a list. -/
theorem gluedGraph_get (L : List (Block Y)) (u v : Y) :
    gluedGraph L.get u v = (L.map fun b => b.arrows u v).sum :=
  Fin.sum_univ_fun_getElem L fun b => b.arrows u v

/-- The edges of the blocks in a list are carried along. -/
theorem gluedGraph_map [DecidableEq X] (L : List (Block X)) (x y : X) :
    gluedGraph (L.map (mapBlock φ)).get (φ x) (φ y) = gluedGraph L.get x y := by
  rw [gluedGraph_get, gluedGraph_get, List.map_map]
  exact congrArg _ (List.map_congr_left fun b _ => arrows_mapBlock φ b x y)

/-- The blocks in a list have no edges at other vertices. -/
theorem gluedGraph_map_eq_zero (L : List (Block X)) {u v : Y}
    (h : u ∉ Set.range φ ∨ v ∉ Set.range φ) : gluedGraph (L.map (mapBlock φ)).get u v = 0 := by
  rw [gluedGraph_get, List.map_map]
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hn
  exact arrows_mapBlock_eq_zero φ b h

end Lists

/-! ### The arcs of a triangle -/

section Triangulation

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] [DecidableEq E]
  {T : IdealTriangulation S F E}

omit [Fintype F] [DecidableEq E] in
/-- A side of a triangle with three different sides is no folded edge. -/
theorem side_ne_of_injective {f g : F} (hf : Function.Injective (T.side f)) {m : Fin 3}
    (h : T.side g m = T.side g (m + 1)) (k : Fin 3) : T.side g m ≠ T.side f k := by
  have h3 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have hfg : f ≠ g := by
    rintro rfl
    exact h3 m (hf h)
  intro h1
  rcases T.side_le_two (f, k) (g, m) (g, m + 1) h1.symm h with h4 | h4 | h4
  · exact hfg (congrArg Prod.fst h4)
  · exact h3 m (congrArg Prod.snd h4)
  · exact hfg (congrArg Prod.fst h4)

/-- An edge is sent to the loop around it if a triangle is folded along it, and to itself if not. -/
theorem enclosingLoop_cases (T : IdealTriangulation S F E) (i : E) :
    (∃ g m, T.side g m = i ∧ T.side g (m + 1) = i ∧ T.side g (m + 2) = enclosingLoop T i) ∨
      ((∀ f k, T.side f k = i → T.side f (k + 1) ≠ i) ∧ enclosingLoop T i = i) :=
  mem_enclosingEdges.1 (Finset.choose_mem _ _ _)

/-- The edge along which a triangle is folded is sent to the loop around it. -/
theorem enclosingLoop_folded {g : F} {m : Fin 3} (h : T.side g m = T.side g (m + 1)) :
    enclosingLoop T (T.side g m) = T.side g (m + 2) :=
  Finset.mem_singleton.1 (T.enclosingEdges_of_side_eq h ▸ Finset.choose_mem _ _ _)

/-- A side of a triangle with three different sides is sent to itself. -/
theorem enclosingLoop_side {f : F} (hf : Function.Injective (T.side f)) (k : Fin 3) :
    enclosingLoop T (T.side f k) = T.side f k := by
  rcases enclosingLoop_cases T (T.side f k) with ⟨g, m, h1, h2, -⟩ | ⟨-, h⟩
  · exact absurd h1 (side_ne_of_injective hf (h1.trans h2.symm) k)
  · exact h

/-- The edge `e` is the loop around a folded edge. -/
def IsLoop (T : IdealTriangulation S F E) (e : E) : Prop :=
  ∃ g m, T.side g m = T.side g (m + 1) ∧ T.side g (m + 2) = e

/-- Coordinates on the arcs that count as sides of the triangle `f`: no arc for a side on the
boundary, two arcs for a loop around a folded edge, and one arc for any other side. -/
structure Coordinates (T : IdealTriangulation S F E) (f : F) where
  /-- The number of arcs that count as the side `k`. -/
  size : Fin 3 → Fin 3
  /-- The arcs. -/
  arc : Piece size ↪ {e : E // ¬ T.IsBoundaryEdge e}
  size_eq_two_iff : ∀ k, size k = 2 ↔ IsLoop T (T.side f k)
  size_eq_zero_iff : ∀ k, size k = 0 ↔ T.IsBoundaryEdge (T.side f k)
  enclosingLoop_arc : ∀ x, enclosingLoop T (arc x) = T.side f x.1.1
  mem_range : ∀ (i : {e : E // ¬ T.IsBoundaryEdge e}) k, enclosingLoop T i = T.side f k →
    i ∈ Set.range arc

/-- The arcs of a puzzle piece have coordinates. -/
theorem nonempty_coordinates {f : F} (hf : Function.Injective (T.side f)) :
    Nonempty (Coordinates T f) := by
  classical
  have h3 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  let s : Fin 3 → Fin 3 := fun k =>
    if T.IsBoundaryEdge (T.side f k) then 0 else if IsLoop T (T.side f k) then 2 else 1
  -- a loop is a side of two triangles
  have hloop : ∀ k, IsLoop T (T.side f k) → ¬ T.IsBoundaryEdge (T.side f k) := by
    rintro k ⟨g, m, h1, h2⟩ h
    obtain rfl : g = f := congrArg Prod.fst (h.unique (y₁ := (g, m + 2)) (y₂ := (f, k)) h2 rfl)
    exact h3 m (hf h1)
  have hs : ∀ k, (s k = 2 ↔ IsLoop T (T.side f k)) ∧
      (s k = 0 ↔ T.IsBoundaryEdge (T.side f k)) := by
    intro k
    have := hloop k
    by_cases h1 : T.IsBoundaryEdge (T.side f k) <;> by_cases h2 : IsLoop T (T.side f k) <;>
      simp_all [s]
  have hex : ∀ x : Piece s, ∃ i : {e : E // ¬ T.IsBoundaryEdge e},
      enclosingLoop T i = T.side f x.1.1 ∧ ((i : E) = T.side f x.1.1 ↔ x.1.2 = 0) := by
    rintro ⟨⟨k, a⟩, hx⟩
    by_cases ha : a = 0
    · refine ⟨⟨T.side f k, fun h => ?_⟩, enclosingLoop_side hf k, iff_of_true rfl ha⟩
      have := (hs k).2.2 h
      simp [this] at hx
    · have h2 : ∀ (a : Fin 2) (c : Fin 3), (a : ℕ) < c → a ≠ 0 → c = 2 := by decide
      replace h2 : s k = 2 := h2 a (s k) hx ha
      obtain ⟨g, m, h4, h5⟩ := (hs k).1.1 h2
      refine ⟨⟨T.side g m, fun h => h3 m (congrArg Prod.snd
        (h.unique (y₁ := (g, m)) (y₂ := (g, m + 1)) rfl h4.symm))⟩,
        (enclosingLoop_folded h4).trans h5, iff_of_false (side_ne_of_injective hf h4 k) ha⟩
  choose φ hφ hφ' using hex
  refine ⟨⟨s, ⟨φ, fun x y h => ?_⟩, fun k => (hs k).1, fun k => (hs k).2, hφ, fun i k hi => ?_⟩⟩
  · have h1 : x.1.1 = y.1.1 := hf ((hφ x).symm.trans ((congrArg _ (congrArg _ h)).trans (hφ y)))
    have h2 : x.1.2 = 0 ↔ y.1.2 = 0 := by rw [← hφ', ← hφ', h, h1]
    have h4 : ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b := by decide
    exact Subtype.ext (Prod.ext h1 (h4 _ _ h2))
  · rcases enclosingLoop_cases T i with ⟨g, m, h1, h2, h4⟩ | ⟨-, h⟩
    · have h5 : s k = 2 := (hs k).1.2 ⟨g, m, h1.trans h2.symm, h4.trans hi⟩
      refine ⟨⟨(k, 1), by simp [h5]⟩, Subtype.ext ?_⟩
      have h6 : ∀ g m, T.side g m = T.side g (m + 1) → g ≠ f := by
        rintro g m h rfl
        exact h3 m (hf h)
      rcases enclosingLoop_cases T (φ ⟨(k, 1), by simp [h5]⟩) with
        ⟨g', m', h1', h2', h4'⟩ | ⟨-, h⟩
      · rw [hφ] at h4'
        rcases T.side_le_two (g, m + 2) (g', m' + 2) (f, k) ((h4.trans hi).trans h4'.symm) h4' with
          h7 | h7 | h7
        · obtain rfl : g = g' := congrArg Prod.fst h7
          obtain rfl : m = m' := add_right_cancel (congrArg Prod.snd h7)
          exact h1'.symm.trans h1
        · exact absurd (congrArg Prod.fst h7) (h6 g' m' (h1'.trans h2'.symm))
        · exact absurd (congrArg Prod.fst h7) (h6 g m (h1.trans h2.symm))
      · exact absurd ((hφ' _).1 (h.symm.trans (hφ _))) one_ne_zero
    · have h5 : (i : E) = T.side f k := h.symm.trans hi
      have h6 : s k ≠ 0 := fun h0 => i.2 (h5 ▸ (hs k).2.1 h0)
      exact ⟨⟨(k, 0), Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 h6)⟩,
        Subtype.ext (((hφ' _).2 rfl).trans h5.symm)⟩

/-- The matrix of a triangle at two arcs that count as the sides `k` and `l`. -/
theorem triangleAdjacency_apply {f : F} (hf : Function.Injective (T.side f)) {i j : E} {k l : Fin 3}
    (hi : enclosingLoop T i = T.side f k) (hj : enclosingLoop T j = T.side f l) (a b : Fin 2) :
    triangleAdjacency T f i j = pieceMatrix (k, a) (l, b) := by
  have h1 : (∃ m, T.side f (m + 1) = enclosingLoop T i ∧ T.side f m = enclosingLoop T j) ↔
      k = l + 1 := by
    rw [hi, hj]
    exact ⟨fun ⟨m, h, h'⟩ => hf h' ▸ (hf h).symm, fun h => ⟨l, by rw [h], rfl⟩⟩
  have h2 : (∃ m, T.side f m = enclosingLoop T i ∧ T.side f (m + 1) = enclosingLoop T j) ↔
      l = k + 1 := by
    rw [hi, hj]
    exact ⟨fun ⟨m, h, h'⟩ => hf h ▸ (hf h').symm, fun h => ⟨k, rfl, by rw [h]⟩⟩
  exact if_congr h1 rfl (if_congr h2 rfl rfl)

/-- The matrix of a triangle vanishes at arcs that do not count as its sides. -/
theorem triangleAdjacency_eq_zero {f : F} {i j : E}
    (h : (∀ k, enclosingLoop T i ≠ T.side f k) ∨ ∀ k, enclosingLoop T j ≠ T.side f k) :
    triangleAdjacency T f i j = 0 := by
  refine (if_neg ?_).trans (if_neg ?_) <;> rintro ⟨m, h1, h2⟩ <;>
    exact h.elim (fun h => h _ h1.symm) fun h => h _ h2.symm

/-- No edge is sent to a folded edge. -/
theorem enclosingLoop_ne {g : F} {m : Fin 3} (h : T.side g m = T.side g (m + 1)) (i : E) :
    enclosingLoop T i ≠ T.side g m := by
  intro hi
  rcases enclosingLoop_cases T i with ⟨g', m', h1, h2, h4⟩ | ⟨h1, h2⟩
  · have h5 := T.enclosingEdges_side_add_two (h1.trans h2.symm)
    rw [h4, hi, T.enclosingEdges_of_side_eq h, Finset.singleton_inj] at h5
    exact T.side_add_two_ne_of_side_eq h h5
  · exact h1 g m (hi.symm.trans h2) (h.symm.trans (hi.symm.trans h2))

/-- The matrix of a self-folded triangle is zero. -/
theorem triangleAdjacency_of_not_injective {f : F} (hf : ¬ Function.Injective (T.side f))
    (i j : E) : triangleAdjacency T f i j = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, T.side f k = T.side f (k + 1) := by
    by_contra h
    exact hf (injective_of_forall_ne_add_one fun k hk => h ⟨k, hk⟩)
  have key : ∀ m i j, T.side f m = enclosingLoop T i → T.side f (m + 1) ≠ enclosingLoop T j := by
    intro m i j hi hj
    have h3 : ∀ m k : Fin 3, m = k ∨ m = k + 1 ∨ m + 1 = k := by decide
    rcases h3 m k with rfl | rfl | rfl
    · exact enclosingLoop_ne hk i hi.symm
    · exact enclosingLoop_ne hk i (hi.symm.trans hk.symm)
    · exact enclosingLoop_ne hk j hj.symm
  refine (if_neg ?_).trans (if_neg ?_)
  · rintro ⟨m, h1, h2⟩
    exact key m j i h2 h1
  · rintro ⟨m, h1, h2⟩
    exact key m i j h1 h2

/-- An edge is a side once exactly when it lies on the boundary. -/
theorem card_sides_eq_one_iff (e : E) :
    (Finset.univ.filter fun p : F × Fin 3 => T.side p.1 p.2 = e).card = 1 ↔
      T.IsBoundaryEdge e := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨p, hp⟩
    simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hp
    exact ⟨p, (hp p).2 rfl, fun q => (hp q).1⟩
  · rintro ⟨p, hp, h⟩
    refine ⟨p, Finset.ext fun q => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨h q, fun hq => hq ▸ hp⟩

namespace Coordinates

variable {f : F} (K : Coordinates T f)

/-- The number of loops among the sides. -/
theorem count_two : count K.size 2 = loopSides T f := by
  rw [count, loopSides]
  congr 1
  ext k
  simp [K.size_eq_two_iff, IsLoop]

/-- The number of sides on the boundary. -/
theorem count_zero : count K.size 0 = boundarySides T f := by
  rw [count, boundarySides]
  congr 1
  ext k
  simp [K.size_eq_zero_iff, card_sides_eq_one_iff]

/-- The matrix of the triangle in coordinates. -/
theorem triangleAdjacency_arc (hf : Function.Injective (T.side f)) (x y : Piece K.size) :
    triangleAdjacency T f (K.arc x) (K.arc y) = pieceMatrix x.1 y.1 :=
  triangleAdjacency_apply hf (K.enclosingLoop_arc x) (K.enclosingLoop_arc y) x.1.2 y.1.2

/-- The matrix of the triangle vanishes at the other arcs. -/
theorem triangleAdjacency_of_notMem {i j : {e : E // ¬ T.IsBoundaryEdge e}}
    (h : i ∉ Set.range K.arc ∨ j ∉ Set.range K.arc) : triangleAdjacency T f i j = 0 :=
  triangleAdjacency_eq_zero (h.imp (fun h k hk => h (K.mem_range _ k hk))
    fun h k hk => h (K.mem_range _ k hk))

end Coordinates

/-- **Every triangle contributes blocks.** -/
theorem exists_isTriangleBlocks (T : IdealTriangulation S F E) (f : F) :
    ∃ L, IsTriangleBlocks T f L := by
  by_cases hf : Function.Injective (T.side f)
  · obtain ⟨K⟩ := nonempty_coordinates hf
    obtain ⟨h3, h4⟩ := pieceBlocks_spec K.size
    refine ⟨(pieceBlocks K.size).map (mapBlock K.arc), ?_, fun i j => ?_⟩
    · rw [if_pos hf, ← K.count_two, ← K.count_zero, List.map_map]
      exact h3
    · by_cases hij : i ∈ Set.range K.arc ∧ j ∈ Set.range K.arc
      · obtain ⟨⟨x, rfl⟩, y, rfl⟩ := hij
        rw [K.triangleAdjacency_arc hf, ← h4 (x, y)]
        exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) (gluedGraph_map _ _ x y)
          (gluedGraph_map _ _ y x)
      · rw [not_and_or] at hij
        rw [K.triangleAdjacency_of_notMem hij]
        exact sub_eq_zero.2 (congrArg _ ((gluedGraph_map_eq_zero _ _ hij).trans
          (gluedGraph_map_eq_zero _ _ hij.symm).symm))
  · exact ⟨[], by rw [if_neg hf]; exact List.mem_singleton.2 rfl, fun i j => by
      rw [triangleAdjacency_of_not_injective hf]; rfl⟩

end Triangulation

/-! ### Gluing -/

/-- The number of edges at a vertex of a block. -/
def typeDegree (t : BlockType) (a : Fin t.card) : ℕ :=
  ∑ c, (t.arrows a c + t.arrows c a)

/-- The number of halves of an arc that a block takes at a vertex: one at an outlet and two at any
other vertex. -/
def typeShare (t : BlockType) (a : Fin t.card) : ℕ :=
  if a ∈ t.outlets then 1 else 2

/-- The number of edges at an arc of a piece. -/
def pieceDegree (s : Fin 3 → Fin 3) (x : Piece s) : ℕ :=
  ∑ y : Piece s, (pieceMatrix x.1 y.1).natAbs

/-- Every vertex of a block has an edge. -/
theorem typeDegree_pos (t : BlockType) (a : Fin t.card) : 0 < typeDegree t a := by
  revert a
  cases t <;> decide

/-- The blocks of a piece have as many edges as its matrix. -/
theorem sum_typeDegree : ∀ s : Fin 3 → Fin 3, ∀ τ ∈ pieceTypes (count s 2) (count s 0),
    (τ.map fun t => ∑ a, typeDegree t a).sum = ∑ x, pieceDegree s x := by
  decide +kernel

/-- A piece has at most one block, or all its blocks are of type I, or all are of type II. -/
theorem pieceTypes_cases : ∀ s : Fin 3 → Fin 3, ∀ τ ∈ pieceTypes (count s 2) (count s 0),
    τ.length ≤ 1 ∨ (∀ t ∈ τ, t = .I) ∧ (∀ x, pieceDegree s x ≤ s x.1.1) ∨
      (∀ t ∈ τ, t = .II) ∧ ∀ x, pieceDegree s x ≤ 2 * s x.1.1 := by
  decide +kernel

/-- If a piece has a single block, then the number of edges at a vertex shows if it is an outlet. -/
theorem typeShare_le (t : BlockType) : ∀ s : Fin 3 → Fin 3,
    [t] ∈ pieceTypes (count s 2) (count s 0) → ∀ (x : Piece s) (a : Fin t.card),
      typeDegree t a = pieceDegree s x → typeShare t a ≤ s x.1.1 := by
  cases t <;> decide +kernel

section Gluing

variable {Y : Type*} [DecidableEq Y]

/-- The value of a function on the vertices of the blocks, at a vertex of the block `b` in `Y`. -/
def valueAt (w : ∀ t : BlockType, Fin t.card → ℕ) (b : Block Y) (v : Y) : ℕ :=
  ∑ a, if b.vertex a = v then w b.type a else 0

variable (w : ∀ t : BlockType, Fin t.card → ℕ) (b : Block Y)

/-- The value at a vertex of the block. -/
theorem valueAt_vertex (a : Fin b.type.card) : valueAt w b (b.vertex a) = w b.type a := by
  simp [valueAt]

/-- The value at an element that is no vertex of the block. -/
theorem valueAt_eq_zero {v : Y} (h : ∀ a, b.vertex a ≠ v) : valueAt w b v = 0 :=
  Finset.sum_eq_zero fun a _ => if_neg (h a)

/-- The sum of the values. -/
theorem sum_valueAt [Fintype Y] : ∑ v, valueAt w b v = ∑ a, w b.type a := by
  simp only [valueAt]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

/-- The number of edges at a vertex. -/
theorem sum_arrows [Fintype Y] (v : Y) :
    ∑ u, (b.arrows v u + b.arrows u v) = valueAt typeDegree b v := by
  simp only [valueAt, Finset.sum_add_distrib, Block.arrows, typeDegree]
  have h1 : ∑ u, ∑ i, ∑ j, (if b.vertex i = v ∧ b.vertex j = u then b.type.arrows i j else 0) =
      ∑ i, if b.vertex i = v then ∑ j, b.type.arrows i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    split_ifs with h
    · exact Finset.sum_congr rfl fun j _ => by simp [h]
    · exact Finset.sum_eq_zero fun j _ => by simp [h]
  have h2 : ∑ u, ∑ i, ∑ j, (if b.vertex i = u ∧ b.vertex j = v then b.type.arrows i j else 0) =
      ∑ i, if b.vertex i = v then ∑ j, b.type.arrows j i else 0 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset Y))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact Finset.sum_congr rfl fun j _ => by simp [h]
    · exact Finset.sum_eq_zero fun j _ => by simp [h]
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl

variable {ι : Type*} [Fintype ι] {B : ι → Block Y}

/-- Blocks are glued along a partial matching of outlets if they take at most two halves of every
vertex. -/
theorem isGluing_of_sum_le (h : ∀ v, ∑ i, valueAt typeShare (B i) v ≤ 2) : IsGluing B := by
  classical
  have hpos : ∀ i v, v ∈ (B i).vertices → 1 ≤ valueAt typeShare (B i) v := by
    intro i v hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv
    rw [valueAt_vertex, typeShare]
    split_ifs <;> omega
  constructor
  · intro i j hij v hv
    rw [Finset.mem_inter] at hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv.1
    refine Finset.mem_map_of_mem _ ?_
    by_contra ha
    have h1 : valueAt typeShare (B i) ((B i).vertex a) = 2 := by
      rw [valueAt_vertex, typeShare, if_neg ha]
    have h2 := Finset.sum_le_sum_of_subset
      (f := fun i' => valueAt typeShare (B i') ((B i).vertex a)) (Finset.subset_univ {i, j})
    rw [Finset.sum_pair hij, h1] at h2
    have := h ((B i).vertex a)
    have := hpos j _ hv.2
    omega
  · intro i j k hij hjk hki
    refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
    simp only [Finset.mem_inter] at hv
    have h2 := Finset.sum_le_sum_of_subset (f := fun i' => valueAt typeShare (B i') v)
      (Finset.subset_univ {i, j, k})
    rw [Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_pair hjk] at h2
    have := h v
    have := hpos i v hv.1.1
    have := hpos j v hv.1.2
    have := hpos k v hv.2
    omega

omit [DecidableEq Y] in
/-- A sum over the types of the blocks in a list. -/
theorem sum_get_type (L : List (Block Y)) (g : BlockType → ℕ) :
    ∑ i : Fin L.length, g (L.get i).type = ((L.map (·.type)).map g).sum := by
  rw [List.map_map]
  exact Fin.sum_univ_fun_getElem L fun b => g b.type

/-- If the edges of blocks of the right types add up to the matrix of a piece, then no edges cancel:
the blocks have as many edges at every arc as the matrix. -/
theorem sum_degree_eq [Fintype Y] {s : Fin 3 → Fin 3} {φ : Piece s ↪ Y} {L : List (Block Y)}
    (hL : L.map (·.type) ∈ pieceTypes (count s 2) (count s 0))
    (hM : ∀ x y, arrowMatrix (gluedGraph L.get) (φ x) (φ y) = pieceMatrix x.1 y.1)
    (hM0 : ∀ i j, i ∉ Set.range φ ∨ j ∉ Set.range φ → arrowMatrix (gluedGraph L.get) i j = 0) :
    (∀ x, ∑ i, valueAt typeDegree (L.get i) (φ x) = pieceDegree s x) ∧
      ∀ v ∉ Set.range φ, ∑ i, valueAt typeDegree (L.get i) v = 0 := by
  let D (v : Y) : ℕ := ∑ u, (arrowMatrix (gluedGraph L.get) v u).natAbs
  have hD (x : Piece s) : D (φ x) = pieceDegree s x :=
    (Fintype.sum_of_injective φ φ.injective _ _
      (fun u hu => by rw [hM0 _ _ (Or.inr hu)]; rfl) fun y => by rw [hM]).symm
  have hD0 (v : Y) (hv : v ∉ Set.range φ) : D v = 0 :=
    Finset.sum_eq_zero fun u _ => by rw [hM0 _ _ (Or.inl hv)]; rfl
  have h1 (v : Y) : ∑ i, valueAt typeDegree (L.get i) v =
      ∑ u, (gluedGraph L.get v u + gluedGraph L.get u v) := by
    simp only [← sum_arrows, gluedGraph, ← Finset.sum_add_distrib]
    exact Finset.sum_comm
  have h2 (v : Y) (_ : v ∈ Finset.univ) : D v ≤ ∑ i, valueAt typeDegree (L.get i) v := by
    rw [h1]
    refine Finset.sum_le_sum fun u _ => ?_
    change ((gluedGraph L.get v u : ℤ) - gluedGraph L.get u v).natAbs ≤ _
    omega
  have h3 : ∑ v, D v = ∑ v, ∑ i, valueAt typeDegree (L.get i) v := by
    refine Eq.trans ?_ Finset.sum_comm
    simp only [sum_valueAt]
    rw [sum_get_type L fun t => ∑ a, typeDegree t a, sum_typeDegree s _ hL]
    exact (Fintype.sum_of_injective φ φ.injective _ _ hD0 fun x => (hD x).symm).symm
  have h4 := (Finset.sum_eq_sum_iff_of_le h2).1 h3
  exact ⟨fun x => (h4 _ (Finset.mem_univ _)).symm.trans (hD x), fun v hv =>
    (h4 _ (Finset.mem_univ _)).symm.trans (hD0 v hv)⟩

/-- If the edges of blocks of the right types add up to the matrix of a piece, then the blocks take
at most as many halves of an arc as there are arcs that count as the same side. -/
theorem sum_share_le [Fintype Y] {s : Fin 3 → Fin 3} {φ : Piece s ↪ Y} {L : List (Block Y)}
    (hL : L.map (·.type) ∈ pieceTypes (count s 2) (count s 0))
    (hM : ∀ x y, arrowMatrix (gluedGraph L.get) (φ x) (φ y) = pieceMatrix x.1 y.1)
    (hM0 : ∀ i j, i ∉ Set.range φ ∨ j ∉ Set.range φ → arrowMatrix (gluedGraph L.get) i j = 0) :
    (∀ x, ∑ i, valueAt typeShare (L.get i) (φ x) ≤ s x.1.1) ∧
      ∀ v ∉ Set.range φ, ∑ i, valueAt typeShare (L.get i) v = 0 := by
  obtain ⟨h1, h2⟩ := sum_degree_eq hL hM hM0
  constructor
  · intro x
    have key (c : ℕ) (hc : 0 < c) (t : BlockType) (ht : ∀ t' ∈ L.map (·.type), t' = t)
        (hw : ∀ a, c * typeShare t a ≤ typeDegree t a) (hd : pieceDegree s x ≤ c * s x.1.1) :
        ∑ i, valueAt typeShare (L.get i) (φ x) ≤ s x.1.1 := by
      refine Nat.le_of_mul_le_mul_left (le_trans ?_ ((h1 x).trans_le hd)) hc
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := ht _ (List.mem_map_of_mem (L.get_mem i))
      generalize L.get i = b at hi
      obtain ⟨t', e⟩ := b
      obtain rfl : t' = t := hi
      simp only [valueAt, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      split_ifs
      exacts [hw a, le_rfl]
    rcases pieceTypes_cases s _ hL with h | ⟨h, hd⟩ | ⟨h, hd⟩
    · rw [List.length_map] at h
      rcases L with _ | ⟨b, _ | ⟨b', L⟩⟩
      · exact Nat.zero_le _
      · have e (w) : ∑ i, valueAt w ([b].get i) (φ x) = valueAt w b (φ x) := Fin.sum_univ_one _
        rw [e]
        by_cases hb : ∃ a, b.vertex a = φ x
        · obtain ⟨a, ha⟩ := hb
          have h3 := (e typeDegree).symm.trans (h1 x)
          rw [← ha, valueAt_vertex] at h3 ⊢
          exact typeShare_le _ s hL x a h3
        · rw [valueAt_eq_zero _ _ fun a ha => hb ⟨a, ha⟩]
          exact Nat.zero_le _
      · exact absurd h (by simp)
    · exact key 1 one_pos .I h (by decide) ((hd x).trans_eq (one_mul _).symm)
    · exact key 2 two_pos .II h (by decide) (hd x)
  · intro v hv
    refine Finset.sum_eq_zero fun i _ => valueAt_eq_zero _ _ fun a ha => ?_
    have h3 := (Finset.sum_eq_zero_iff.1 (h2 v hv)) i (Finset.mem_univ _)
    rw [← ha, valueAt_vertex] at h3
    exact (typeDegree_pos _ a).ne' h3

end Gluing

section Surface

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] [DecidableEq E]
  {T : IdealTriangulation S F E}

open scoped Classical in
/-- The blocks of a triangle take at most one half of an arc that counts as a side of the triangle,
or two halves if this side is the loop around a folded edge. -/
theorem sum_share_triangle_le {f : F} {L : List (Block {e : E // ¬ T.IsBoundaryEdge e})}
    (hL : IsTriangleBlocks T f L) (v : {e : E // ¬ T.IsBoundaryEdge e}) :
    ∑ i, valueAt typeShare (L.get i) v ≤
      if Function.Injective (T.side f) ∧ ∃ k, T.side f k = enclosingLoop T v then
        if IsLoop T (enclosingLoop T v) then 2 else 1
      else 0 := by
  have : Finite E := Finite.of_surjective (fun p : F × Fin 3 => T.side p.1 p.2) fun e =>
    let ⟨f, k, h⟩ := T.side_surjective e
    ⟨(f, k), h⟩
  let := Fintype.ofFinite {e : E // ¬ T.IsBoundaryEdge e}
  by_cases hf : Function.Injective (T.side f)
  · obtain ⟨K⟩ := nonempty_coordinates hf
    have hL1 := hL.1
    rw [if_pos hf, ← K.count_two, ← K.count_zero] at hL1
    obtain ⟨h1, h2⟩ := sum_share_le hL1
      (fun x y => (hL.2 _ _).trans (K.triangleAdjacency_arc hf x y))
      fun i j hij => (hL.2 _ _).trans (K.triangleAdjacency_of_notMem hij)
    by_cases hv : v ∈ Set.range K.arc
    · obtain ⟨x, rfl⟩ := hv
      rw [if_pos ⟨hf, _, (K.enclosingLoop_arc x).symm⟩, K.enclosingLoop_arc,
        ← propext (K.size_eq_two_iff x.1.1)]
      refine (h1 x).trans ?_
      have h3 := (K.size x.1.1).2
      split_ifs with h4
      · exact Nat.le_of_lt_succ h3
      · exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h3) fun h => h4 (Fin.ext h))
    · rw [h2 v hv]
      exact Nat.zero_le _
  · have h := hL.1
    rw [if_neg hf, List.mem_singleton, List.map_eq_nil_iff] at h
    subst h
    exact Nat.zero_le _

/-- **The blocks of the triangles are glued along a partial matching of their outlets.** -/
theorem isGluing {L : F → List (Block {e : E // ¬ T.IsBoundaryEdge e})}
    (hL : ∀ f, IsTriangleBlocks T f (L f)) :
    IsGluing fun p : (f : F) × Fin (L f).length => (L p.1).get p.2 := by
  classical
  refine isGluing_of_sum_le fun v => ?_
  rw [Fintype.sum_sigma]
  refine (Finset.sum_le_sum fun f _ => sum_share_triangle_le (hL f) v).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  split_ifs with hl
  · obtain ⟨g, m, h1, h2⟩ := hl
    refine Nat.mul_le_mul_right 2 (Finset.card_le_one.2 fun f₁ hf₁ f₂ hf₂ => ?_)
    obtain ⟨-, h₁, k₁, hk₁⟩ := Finset.mem_filter.1 hf₁
    obtain ⟨-, h₂, k₂, hk₂⟩ := Finset.mem_filter.1 hf₂
    have h0 : ∀ m : Fin 3, m ≠ m + 1 := by decide
    have h3 : ∀ f, Function.Injective (T.side f) → f ≠ g := by
      rintro f hf rfl
      exact h0 m (hf h1)
    rcases T.side_le_two (f₁, k₁) (f₂, k₂) (g, m + 2) (hk₁.trans hk₂.symm) (hk₂.trans h2.symm) with
      h | h | h
    · exact congrArg Prod.fst h
    · exact absurd (congrArg Prod.fst h) (h3 _ h₂)
    · exact absurd (congrArg Prod.fst h) (h3 _ h₁)
  · rw [mul_one]
    refine not_lt.1 fun h => ?_
    obtain ⟨f₁, f₂, f₃, h₁, h₂, h₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.1 h
    obtain ⟨-, -, k₁, hk₁⟩ := Finset.mem_filter.1 h₁
    obtain ⟨-, -, k₂, hk₂⟩ := Finset.mem_filter.1 h₂
    obtain ⟨-, -, k₃, hk₃⟩ := Finset.mem_filter.1 h₃
    rcases T.side_le_two (f₁, k₁) (f₂, k₂) (f₃, k₃) (hk₁.trans hk₂.symm) (hk₂.trans hk₃.symm) with
      h | h | h
    · exact h12 (congrArg Prod.fst h)
    · exact h23 (congrArg Prod.fst h)
    · exact h13 (congrArg Prod.fst h)

omit [DecidableEq E] in
/-- The matrix of the blocks in all lists together is the sum over the lists. -/
theorem arrowMatrix_gluedGraph {V : Type*} [DecidableEq V] (L : F → List (Block V)) (i j : V) :
    arrowMatrix (gluedGraph fun p : (f : F) × Fin (L f).length => (L p.1).get p.2) i j =
      ∑ f, arrowMatrix (gluedGraph (L f).get) i j := by
  simp only [arrowMatrix, Matrix.of_apply, gluedGraph, Fintype.sum_sigma, Nat.cast_sum,
    Finset.sum_sub_distrib]

end Surface

end Published3.TriangleBlocks
