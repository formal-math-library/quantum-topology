import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.GraphEnds
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Sides
import Canon.Other.Proofs.Lemmas.Knot.Flyping.ExcessBound

/-!
# A surface in position against a frame

A position records, combinatorially, a surface of triangles in general position against the two
checkerboard surfaces of a frame and without bands: the part of its graph of intersection that
hangs on the link, cut into the parts in the white and in the black faces, the points of the
marks on it, and the side, upper or lower, of every triangle. The parts in the faces pair the
points.

## Main definitions

* `Canon.Flyping.Marks.Position`

## Main results

* `Canon.Flyping.Marks.Position.exists_faceMate`, `exists_holeMate`: the chords.
-/

namespace Canon.Flyping

open TriangleSurface Finset

variable {C : Type*} {F : Frame C} {α : Type*} [DecidableEq α]

namespace Marks

/-- A surface in position against a frame, with marks on its graph of intersection. The side of a
triangle is `true` above. A fan field says that two triangles on one side at an event, at its
white leg and at the black leg that continues it there, lie in one fan. -/
structure Position (M : Marks F) (α : Type*) [DecidableEq α] where
  /-- The triangles. -/
  triangles : Finset (Finset α)
  /-- All edges across which the side changes, and the boundary. -/
  graph : Finset (Finset α)
  /-- Whether a triangle is above. -/
  side : Finset α → Bool
  /-- The part of the graph in the white face of a corner. -/
  white : C × Bool → Finset (Finset α)
  /-- The part of the graph in the black face of a corner. -/
  black : C × Bool → Finset (Finset α)
  /-- The boundary and the parts in the faces. -/
  part : Finset (Finset α)
  /-- The vertex of each point; the two sides of an event share theirs. -/
  node : M.TopPoint → α
  band_eq : ∀ c, M.band c = false
  sided : Sided triangles graph side
  connected : IsConnected triangles
  boundary_nonempty : (boundary triangles).Nonempty
  mem_part : ∀ e, e ∈ part ↔ e ∈ boundary triangles ∨ (∃ k, e ∈ white k) ∨ ∃ k, e ∈ black k
  white_subset : ∀ k, white k ⊆ graph \ boundary triangles
  black_subset : ∀ k, black k ⊆ graph \ boundary triangles
  white_next : ∀ k, white (F.whiteNext k) = white k
  black_next : ∀ k, black (F.under k) = black k
  white_le : ∀ k v, ((white k).filter (v ∈ ·)).card ≤ 2
  black_le : ∀ k v, ((black k).filter (v ∈ ·)).card ≤ 2
  white_ends : ∀ k v, ((white k).filter (v ∈ ·)).card = 1 ↔
    ∃ p, Relation.EqvGen (fun a b => F.whiteNext a = b) (M.faceCorner p) k ∧ node (.inl p) = v
  black_ends : ∀ k v, ((black k).filter (v ∈ ·)).card = 1 ↔
    ∃ p, Relation.EqvGen (fun a b => F.under a = b) (M.holeCorner p) k ∧
      node (M.holeTop p) = v
  node_flip : ∀ v, node (.inl (.inr (M.eventFlip v))) = node (.inl (.inr v))
  eq_or_flip_of_node_eq : ∀ a b, node a = node b →
    a = b ∨ ∃ v, a = .inl (.inr v) ∧ b = .inl (.inr (M.eventFlip v))
  closed : ∀ v ∈ vertices part, ∀ e ∈ graph, v ∈ e → e ∈ part
  card_at_endpoint : ∀ p, (graph.filter (node (.inl (.inl p)) ∈ ·)).card = 3
  card_at_letter : ∀ l, (graph.filter (node (.inr l) ∈ ·)).card = 3
  card_at_event : ∀ v, (graph.filter (node (.inl (.inr v)) ∈ ·)).card = 4
  card_at_other : ∀ v ∈ vertices part, (∀ p, node p ≠ v) → (graph.filter (v ∈ ·)).card = 2
  fan_top : ∀ v : M.Event, ∃ e ∈ white v.1, ∃ f ∈ black v.1, node (.inl (.inr v)) ∈ e ∧
    node (.inl (.inr v)) ∈ f ∧ ∃ s ∈ triangles, ∃ t ∈ triangles, e ⊆ s ∧ f ⊆ t ∧
      side s = true ∧ side t = true ∧
      Relation.ReflTransGen (Adj triangles (· ∉ graph)) s t
  fan_bottom : ∀ v : M.Event, ∃ e ∈ white v.1, ∃ f ∈ black (Frame.flip v.1),
    node (.inl (.inr v)) ∈ e ∧
    node (.inl (.inr v)) ∈ f ∧ ∃ s ∈ triangles, ∃ t ∈ triangles, e ⊆ s ∧ f ⊆ t ∧
      side s = false ∧ side t = false ∧
      Relation.ReflTransGen (Adj triangles (· ∉ graph)) s t
  top_run : ∀ a b, M.TopLink (.inl a) (.inl b) → ∃ e f, node a ∈ e ∧ node b ∈ f ∧
    Run graph e f ∧ e ∈ graph ∧ (∃ s ∈ triangles, e ⊆ s ∧ side s = true)
  bottom_run : ∀ a b, M.BottomLink (.inl a) (.inl b) → ∃ e f, node a ∈ e ∧ node b ∈ f ∧
    Run graph e f ∧ e ∈ graph ∧ (∃ s ∈ triangles, e ⊆ s ∧ side s = false)
  event_notMem_boundary : ∀ v, node (.inl (.inr v)) ∉ vertices (boundary triangles)
  two_valent : ∀ k x, ((white k).filter (x ∈ ·)).card = 2 ∨ ((black k).filter (x ∈ ·)).card = 2 →
    (graph.filter (x ∈ ·)).card ≤ 2
  boundary_run : ∀ f ∈ boundary triangles, ∃ a e, node a ∈ e ∧ (∀ v, a ≠ .inl (.inr v)) ∧
    e ∈ boundary triangles ∧ Run graph e f
  hangs : ∀ v ∈ vertices part, ∃ b ∈ vertices (boundary triangles),
    Relation.ReflTransGen (EdgeLinked part) v b

/-- Paths in parts indexed by classes of corners pair the points at their ends. -/
private theorem exists_mate {ι κ : Type*} {r : κ → κ → Prop} (corner : ι → κ) (pos : ι → α)
    (part : κ → Finset (Finset α)) (hpart : ∀ k l, Relation.EqvGen r k l → part k = part l)
    (h2 : ∀ k, ∀ e ∈ part k, e.card = 2) (hle : ∀ k v, ((part k).filter (v ∈ ·)).card ≤ 2)
    (hends : ∀ k v, ((part k).filter (v ∈ ·)).card = 1 ↔
      ∃ i, Relation.EqvGen r (corner i) k ∧ pos i = v)
    (hinj : ∀ i j, Relation.EqvGen r (corner i) (corner j) → pos i = pos j → i = j) :
    ∃ m : Equiv.Perm ι, (∀ i, m (m i) = i) ∧ (∀ i, m i ≠ i) ∧ ∀ i,
      Relation.EqvGen r (corner i) (corner (m i)) ∧
      Relation.ReflTransGen (EdgeLinked (part (corner i))) (pos i) (pos (m i)) := by
  have key : ∀ i, ∃ j, j ≠ i ∧ (Relation.EqvGen r (corner i) (corner j) ∧
      Relation.ReflTransGen (EdgeLinked (part (corner i))) (pos i) (pos j)) ∧
      ∀ k, k ≠ i → Relation.EqvGen r (corner i) (corner k) →
        Relation.ReflTransGen (EdgeLinked (part (corner i))) (pos i) (pos k) → k = j := by
    intro i
    obtain ⟨w, ⟨hwv, hw1, hw⟩, huniq⟩ := existsUnique_other_end (h2 (corner i)) (hle _)
      ((hends _ _).2 ⟨i, .refl _, rfl⟩)
    obtain ⟨j, hj, rfl⟩ := (hends _ _).1 hw1
    refine ⟨j, fun h => hwv (h ▸ rfl), ⟨.symm _ _ hj, hw⟩, fun k hk hik hk' => ?_⟩
    refine hinj k j (.trans _ _ _ (.symm _ _ hik) (.symm _ _ hj)) (huniq _ ⟨fun h => hk ?_,
      (hends _ _).2 ⟨k, .symm _ _ hik, rfl⟩, hk'⟩)
    exact hinj k i (.symm _ _ hik) h
  choose f hne hjoin huniq using key
  have hinv : ∀ i, f (f i) = i := fun i => by
    refine (huniq (f i) i (hne i).symm (.symm _ _ (hjoin i).1) ?_).symm
    rw [hpart _ _ (.symm _ _ (hjoin i).1)]
    exact reflTransGen_edgeLinked_symm (hjoin i).2
  exact ⟨Function.Involutive.toPerm f hinv, hinv, hne, hjoin⟩

/-- A hole item is met from above at one point. -/
theorem holeTop_injective (M : Marks F) : Function.Injective M.holeTop := by
  rintro (p | p) (q | q) h <;> simp_all [holeTop]

/-- The hole items met from above at an event are that event. -/
theorem eq_of_holeTop_eq {M : Marks F} {q : M.HoleItem} {v : M.Event}
    (h : M.holeTop q = .inl (.inr v)) : q = .inr v := by
  rcases q with q | q <;> simp_all [holeTop]

namespace Position

variable {M : Marks F} (P : Position M α)

include P in
/-- The part in a white face is that of each of its corners. -/
theorem white_eq {k l : C × Bool} (h : Relation.EqvGen (fun a b => F.whiteNext a = b) k l) :
    P.white k = P.white l := by
  induction h with
  | rel a b hab => subst hab; exact (P.white_next a).symm
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

include P in
/-- The part in a black face is that of each of its corners. -/
theorem black_eq {k l : C × Bool} (h : Relation.EqvGen (fun a b => F.under a = b) k l) :
    P.black k = P.black l := by
  induction h with
  | rel a b hab => subst hab; exact (P.black_next a).symm
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

include P in
/-- The edges of the graph are pairs. -/
theorem card_eq_two {e : Finset α} (he : e ∈ P.graph) : e.card = 2 :=
  (mem_edges.1 (P.sided.subset_edges he)).1

include P in
/-- The chords of the white faces: the ends of the paths in each face in pairs. -/
theorem exists_faceMate (hF : F.IsReduced) :
    ∃ m : Equiv.Perm M.FaceItem, (∀ p, m (m p) = p) ∧ (∀ p, m p ≠ p) ∧ ∀ p,
      Relation.EqvGen (fun a b => F.whiteNext a = b) (M.faceCorner p) (M.faceCorner (m p)) ∧
      Relation.ReflTransGen (EdgeLinked (P.white (M.faceCorner p)))
        (P.node (.inl p)) (P.node (.inl (m p))) := by
  refine exists_mate M.faceCorner (fun p => P.node (.inl p)) P.white (fun k l h => P.white_eq h)
    (fun k e he => P.card_eq_two (mem_sdiff.1 (P.white_subset k he)).1) P.white_le P.white_ends
    fun q r hqr h => ?_
  rcases P.eq_or_flip_of_node_eq _ _ h with h | ⟨v, hq, hr⟩
  · exact Sum.inl_injective h
  · cases Sum.inl_injective hq
    cases Sum.inl_injective hr
    exact absurd hqr (hF v.1).2

include P in
/-- The chords of the black faces: the ends of the paths in each face in pairs. -/
theorem exists_holeMate (hF : F.IsReduced) :
    ∃ m : Equiv.Perm M.HoleItem, (∀ p, m (m p) = p) ∧ (∀ p, m p ≠ p) ∧ ∀ p,
      Relation.EqvGen (fun a b => F.under a = b) (M.holeCorner p) (M.holeCorner (m p)) ∧
      Relation.ReflTransGen (EdgeLinked (P.black (M.holeCorner p)))
        (P.node (M.holeTop p)) (P.node (M.holeTop (m p))) := by
  refine exists_mate M.holeCorner (fun p => P.node (M.holeTop p)) P.black
    (fun k l h => P.black_eq h)
    (fun k e he => P.card_eq_two (mem_sdiff.1 (P.black_subset k he)).1) P.black_le P.black_ends
    fun q r hqr h => ?_
  rcases P.eq_or_flip_of_node_eq _ _ h with h | ⟨v, hq, hr⟩
  · exact M.holeTop_injective h
  · rw [eq_of_holeTop_eq hq, eq_of_holeTop_eq hr] at hqr
    exact absurd hqr (hF v.1).1

end Position

end Marks

end Canon.Flyping
