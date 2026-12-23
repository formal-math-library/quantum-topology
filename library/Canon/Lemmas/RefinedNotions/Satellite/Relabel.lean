/-
Framed link diagrams with other names and directions of their components.
-/
import Canon.FoamCategories.Kirby.TangleWord
import Mathlib.Data.List.Chain

/-!
# Other names and directions

The components of a framed link diagram may get other names, and some of them may be run the other
way.

## Main definitions

* `RefinedNotions.relabelLayer`: a layer with other names and directions.

## Main results

* `RefinedNotions.exists_relabel`: **the diagram with other names and directions**.
-/

open FoamCat Diagram.Layered

namespace RefinedNotions

variable {n r : ℕ} (σ : Fin n ≃ Fin r) (ε : Fin n → Bool)

/-- A strand with the name of its component changed by `σ`, run the other way on the components in
`ε`. -/
def relabelStrand (x : TangleStrand n) : TangleStrand r := (x.1.map σ, x.2 ^^ x.1.elim false ε)

/-- A layer with the names of the components changed by `σ`, the components in `ε` being run the
other way. -/
def relabelLayer (l : TangleLayer n) : TangleLayer r :=
  (l.1.map (relabelStrand σ ε),
    match l.2.1 with
    | .inl f => f.elim
    | .inr (.inl x) => .cap (relabelStrand σ ε x)
    | .inr (.inr (.inl x)) => .cup (relabelStrand σ ε x)
    | .inr (.inr (.inr (x, y, o))) => .cross (relabelStrand σ ε x) (relabelStrand σ ε y) o,
    l.2.2.map (relabelStrand σ ε))

/-- A segment of such a layer. -/
def relabelSegment (s : Segment n) : Segment r :=
  if s.strand.1.elim false ε then (relabelStrand σ ε s.strand, s.head, s.tail)
  else (relabelStrand σ ε s.strand, s.tail, s.head)

theorem relabelStrand_reverse (x : TangleStrand n) :
    relabelStrand σ ε x.reverse = (relabelStrand σ ε x).reverse :=
  Prod.ext rfl (Bool.not_xor _ _)

/-- The ends of a layer with other names. -/
theorem ends_relabelLayer (l : TangleLayer n) :
    (relabelLayer σ ε l).dom TangleStrand.reverse PEmpty.elim =
        (l.dom TangleStrand.reverse PEmpty.elim).map (relabelStrand σ ε) ∧
      (relabelLayer σ ε l).cod TangleStrand.reverse PEmpty.elim =
        (l.cod TangleStrand.reverse PEmpty.elim).map (relabelStrand σ ε) := by
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals
    simp [relabelLayer, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cap, Piece.cup,
      Piece.cross, relabelStrand_reverse]

/-- A diagram with other names is one. -/
theorem isPath_relabelLayer : ∀ {ls : List (TangleLayer n)} {a b : List (TangleStrand n)},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim a ls b →
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (a.map (relabelStrand σ ε))
        (ls.map (relabelLayer σ ε)) (b.map (relabelStrand σ ε))
  | [], _, _, h => congrArg (List.map _) h
  | l :: ls, a, b, h => by
    refine ⟨?_, ?_⟩
    · rw [h.1, (ends_relabelLayer σ ε l).1]
    · rw [(ends_relabelLayer σ ε l).2]
      exact isPath_relabelLayer h.2

theorem ofUpward_relabelStrand (x : TangleStrand n) (a b : ℕ × ℕ) :
    Segment.ofUpward (relabelStrand σ ε x) a b = relabelSegment σ ε (Segment.ofUpward x a b) := by
  obtain ⟨c, d⟩ := x
  cases d <;> cases h : c.elim false ε <;>
    simp [Segment.ofUpward, relabelSegment, relabelStrand, Segment.strand, h]

theorem mapIdx_ofUpward (a b : ℕ → ℕ × ℕ) (L : List (TangleStrand n)) :
    (L.map (relabelStrand σ ε)).mapIdx (fun i x => Segment.ofUpward x (a i) (b i)) =
      (L.mapIdx fun i x => Segment.ofUpward x (a i) (b i)).map (relabelSegment σ ε) :=
  List.ext_getElem (by simp) fun i _ _ => by simp [ofUpward_relabelStrand]

/-- The segments of a layer with other names. -/
theorem layerSegments_relabelLayer (l : TangleLayer n) (j : ℕ) :
    layerSegments (relabelLayer σ ε l) j = (layerSegments l j).map (relabelSegment σ ε) := by
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals
    simp [relabelLayer, layerSegments, Piece.cap, Piece.cup, Piece.cross, Piece.dom, Piece.cod,
      ofUpward_relabelStrand, mapIdx_ofUpward]

variable {ls : List (TangleLayer n)}

theorem segmentAt_relabelLayer (s : ℕ × ℕ) : segmentAt (ls.map (relabelLayer σ ε)) s =
    (segmentAt ls s).map (relabelSegment σ ε) := by
  rw [segmentAt, segmentAt, List.getElem?_map]
  cases ls[s.1]? with
  | none => rfl
  | some l => simp [layerSegments_relabelLayer]

/-- One segment follows another when it begins where that one ends. -/
theorem follows_iff {s t : ℕ × ℕ} {a b : Segment n} (ha : segmentAt ls s = some a)
    (hb : segmentAt ls t = some b) : Follows ls s t ↔ a.head = b.tail := by
  constructor
  · rintro ⟨a', b', ha', hb', h⟩
    obtain rfl := Option.some.inj (ha.symm.trans ha')
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    exact h
  · exact fun h => ⟨a, b, ha, hb, h⟩

variable {σ ε} {c : Option (Fin n)}

/-- The segments with a name. -/
theorem exists_segmentAt_relabelLayer {s : ℕ × ℕ} :
    (∃ a, segmentAt (ls.map (relabelLayer σ ε)) s = some a ∧ a.strand.1 = c.map σ) ↔
      ∃ a, segmentAt ls s = some a ∧ a.strand.1 = c := by
  have h : ∀ a : Segment n, (relabelSegment σ ε a).strand.1 = a.strand.1.map σ := fun a => by
    unfold relabelSegment
    split_ifs <;> rfl
  rw [segmentAt_relabelLayer]
  constructor
  · rintro ⟨_, ha, hc⟩
    obtain ⟨a, ha', rfl⟩ := Option.map_eq_some_iff.1 ha
    exact ⟨a, ha', Option.map_injective σ.injective ((h a).symm.trans hc)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, by rw [ha, Option.map_some], h a⟩

/-- The order of the segments of a component stays the same or is turned round. -/
theorem follows_relabelLayer {s t : ℕ × ℕ} (hs : ∃ a, segmentAt ls s = some a ∧ a.strand.1 = c)
    (ht : ∃ a, segmentAt ls t = some a ∧ a.strand.1 = c) :
    Follows (ls.map (relabelLayer σ ε)) s t ↔
      if c.elim false ε then Follows ls t s else Follows ls s t := by
  obtain ⟨a, ha, ha'⟩ := hs
  obtain ⟨b, hb, hb'⟩ := ht
  have hρ : ∀ {s : ℕ × ℕ} {a : Segment n}, segmentAt ls s = some a →
      segmentAt (ls.map (relabelLayer σ ε)) s = some (relabelSegment σ ε a) := fun h => by
    rw [segmentAt_relabelLayer, h, Option.map_some]
  rw [follows_iff (hρ ha) (hρ hb), follows_iff hb ha, follows_iff ha hb]
  cases h : c.elim false ε
  · simp [relabelSegment, ha', hb', h]
  · simp [relabelSegment, ha', hb', h, eq_comm]

/-- Closed curves that keep their direction. -/
theorem isCycle_relabelLayer (hc : c.elim false ε = false) {path : List (ℕ × ℕ)} :
    IsCycle (ls.map (relabelLayer σ ε)) (c.map σ) path ↔ IsCycle ls c path := by
  have hm : ∀ {s}, s ∈ path ++ path.take 1 → s ∈ path := fun h =>
    (List.mem_append.1 h).elim id List.mem_of_mem_take
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h3' := fun s hs => exists_segmentAt_relabelLayer.1 (h3 s hs)
    refine ⟨h1, h2, h3', h4.imp_of_mem_imp fun s t hs ht h => ?_⟩
    simpa [hc] using (follows_relabelLayer (h3' s (hm hs)) (h3' t (hm ht))).1 h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun s hs => exists_segmentAt_relabelLayer.2 (h3 s hs),
      h4.imp_of_mem_imp fun s t hs ht h => ?_⟩
    exact (follows_relabelLayer (h3 s (hm hs)) (h3 t (hm ht))).2 (by simpa [hc] using h)

/-- Closed curves that are turned round. -/
theorem isCycle_relabelLayer_reverse (hc : c.elim false ε = true) {a : ℕ × ℕ}
    {q : List (ℕ × ℕ)} (h : IsCycle ls c (a :: q)) :
    IsCycle (ls.map (relabelLayer σ ε)) (c.map σ) (a :: q.reverse) := by
  obtain ⟨-, h2, h3, h4⟩ := h
  have h3' : ∀ s ∈ a :: q.reverse, ∃ a, segmentAt ls s = some a ∧ a.strand.1 = c := fun s hs =>
    h3 s (by simpa using hs)
  refine ⟨List.cons_ne_nil _ _, by simpa using h2,
    fun s hs => exists_segmentAt_relabelLayer.2 (h3' s hs), ?_⟩
  have e : a :: q.reverse ++ (a :: q.reverse).take 1 = ((a :: q) ++ (a :: q).take 1).reverse := by
    simp
  rw [e, List.isChain_reverse]
  refine h4.imp_of_mem_imp fun s t hs ht h => ?_
  have hm : ∀ {s}, s ∈ a :: q ++ (a :: q).take 1 → s ∈ a :: q := fun h =>
    (List.mem_append.1 h).elim id List.mem_of_mem_take
  exact (follows_relabelLayer (h3 t (hm ht)) (h3 s (hm hs))).2 (by simpa [hc] using h)

variable (σ ε)

/-- **The diagram with other names and directions**: the component `i` gets the name `σ i` and is
run the other way if `ε i` holds. -/
theorem exists_relabel (T : FramedTangle n [] []) :
    ∃ T' : FramedTangle r [] [], T'.layers = T.layers.map (relabelLayer σ ε) := by
  refine ⟨⟨T.layers.map (relabelLayer σ ε), isPath_relabelLayer σ ε T.isPath, fun i => ?_,
    fun path h => ?_⟩, rfl⟩
  · obtain ⟨path, h1, h2⟩ := T.exists_circuit (σ.symm i)
    have hi : (some (σ.symm i)).map σ = some i := by simp
    have hall : ∀ s a, segmentAt (T.layers.map (relabelLayer σ ε)) s = some a →
        a.strand.1 = some i → s ∈ path := fun s a ha hs => by
      obtain ⟨b, hb, hb'⟩ := exists_segmentAt_relabelLayer.1 ⟨a, ha, hs.trans hi.symm⟩
      exact h2 s b hb hb'
    rcases hε : ε (σ.symm i)
    · exact ⟨path, hi ▸ (isCycle_relabelLayer (c := some (σ.symm i)) hε).2 h1, hall⟩
    · obtain - | ⟨a, q⟩ := path
      · exact absurd rfl h1.1
      · exact ⟨a :: q.reverse, hi ▸ isCycle_relabelLayer_reverse (c := some (σ.symm i)) hε h1,
          fun s b hb hs => by simpa using hall s b hb hs⟩
  · exact T.not_isCycle_none path ((isCycle_relabelLayer (c := none) rfl).1 h)

end RefinedNotions
