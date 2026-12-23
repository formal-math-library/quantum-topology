import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Basic
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DrawnDiagram
import Canon.Lemmas.WFoam.SKTG.Plane.Corner
import Canon.Published3.Tangle.SlicedTangleOperations

/-!
# Words that draw a planar Gauss diagram

A planar Gauss diagram is drawn by a sliced diagram, from the bottom to the top. The strands that
meet a horizontal line are named by the places of the Gauss diagram to which they lead: the places
at the crossings, vertices and tangle ends above the line that they meet next.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.Draws`: a word draws some crossings and vertices of a Gauss diagram.

## Main results

* `RefinedNotions.TrivalentIsotopy.Draws.exists_node`: a word that leads to all the places around a
  crossing or a vertex is continued by it.
* `RefinedNotions.TrivalentIsotopy.exists_draws_of_isDiagram`: a planar Gauss diagram is drawn by a
  word.
* `RefinedNotions.TrivalentIsotopy.Draws.isPath`: the word is a sliced diagram.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

/-- The colour and the direction of a strand that leads to a place of a Gauss diagram from below. -/
def placeEnd (d : Diagram Bool) : Port → TangleEnd Label
  | Sum.inl (x, i) => ((d.loops.findIdx? (x ∈ ·)).elim .edge .loop, !i)
  | Sum.inr e => (.edge, d.isOut e)

/-- The vertex number `v` of a Gauss diagram as a coupon. -/
def coupon (d : Diagram Bool) (v : ℕ) : Vertex where
  number := v
  sign := d.vertices.getD v true
  away l := !d.isOut (End.leg v l)

/-- The numbers of the closed components without crossings. -/
def bareLoops (d : Diagram Bool) : List ℕ :=
  (List.range d.loops.length).filter fun k => d.loops[k]? = some []

/-- The closed components without crossings, as circles in an empty row. -/
def circles (d : Diagram Bool) : List (SimpleTangle Label Vertex) :=
  (bareLoops d).flatMap fun k =>
    [([], Piece.cup (.loop k, true), []), ([], Piece.cap (.loop k, false), [])]

variable {d : Diagram Bool}

theorem mem_bareLoops {k : ℕ} : k ∈ bareLoops d ↔ d.loops[k]? = some [] := by
  rw [bareLoops, List.mem_filter, List.mem_range, decide_eq_true_iff, and_iff_right_iff_imp]
  exact fun h => (List.getElem?_eq_some_iff.1 h).1

/-- Colours and directions run along a word of marks of one colour. -/
theorem runs_flip {F : Mark → Bool → TangleEnd Label} {c : Label} {w : List Mark}
    (h : ∀ x ∈ w, ∀ i, F x i = (c, !i)) : Runs TangleEnd.flip F (c, false) w (c, true) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    refine ⟨h x (by simp) false, ?_⟩
    rw [h x (by simp) true]
    exact ih fun y hy => h y (by simp [hy])

/-- The colour of a mark on a closed component is its number. -/
theorem findIdx_loops (hn : d.marks.Nodup) {k : ℕ} {w : List Mark} (hk : d.loops[k]? = some w)
    {x : Mark} (hx : x ∈ w) : d.loops.findIdx? (x ∈ ·) = some k := by
  rw [marks, words, List.flatten_append, List.nodup_append] at hn
  have hp := (List.nodup_flatten.1 hn.2.1).2
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  refine List.findIdx?_eq_some_iff_getElem.2 ⟨h, decide_eq_true hx, fun j hj hxj => ?_⟩
  exact List.pairwise_iff_getElem.1 hp j k (hj.trans h) h hj (of_decide_eq_true hxj) hx

/-- A mark on an edge has the colour of the edges. -/
theorem findIdx_strands (hn : d.marks.Nodup) {s : Strand} (hs : s ∈ d.strands) {x : Mark}
    (hx : x ∈ s.2.1) : d.loops.findIdx? (x ∈ ·) = none := by
  rw [marks, words, List.flatten_append, List.nodup_append] at hn
  refine List.findIdx?_eq_none_iff.2 fun w hw => decide_eq_false fun hxw => ?_
  exact hn.2.2 x (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hs, hx⟩) x
    (List.mem_flatten.2 ⟨w, hw, hxw⟩) rfl

/-- A piece has one colour and leads away from one place and towards the other. -/
theorem placeEnd_across (hd : d.Valid) (hwen : Mark.wen ∉ d.marks) {p : Port} (hp : p ∈ ports d) :
    placeEnd d (across d p) = (placeEnd d p).flip := by
  have hn : d.marks.Nodup := (marks_perm_passages hd hwen).nodup_iff.2
    (nodup_flatMap_passages List.nodup_range)
  have hflip : Function.Involutive (TangleEnd.flip (I := Label)) := fun e => by
    simp [TangleEnd.flip]
  have key : ∀ l ∈ links d, placeEnd d l.2 = (placeEnd d l.1).flip := by
    rw [forall_mem_links_iff hflip]
    refine ⟨fun s hs => ?_, fun w hw => ?_⟩
    · have h0 : d.isOut s.1 = false := by
        refine Bool.eq_false_iff.2 fun h => ?_
        have h1 := count_starts_add_stops hd.1 s.1
        have h2 := List.nodup_iff_count_le_one.1 (nodup_skeletonEnds d) s.1
        have h3 := List.one_le_count_iff.2 (isOut_iff.1 h)
        have h4 := List.one_le_count_iff.2 (List.mem_map_of_mem (f := Prod.fst) hs)
        change 1 ≤ d.starts.count s.1 at h4
        omega
      have h1 : d.isOut s.2.2 = true := isOut_iff.2 (List.mem_map_of_mem hs)
      simp only [placeEnd, h0, h1]
      exact runs_flip fun x hx i => by rw [findIdx_strands hn hs hx]; rfl
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hw
      exact ⟨(.loop k, false), runs_flip fun x hx i => by
        simp only [placeEnd]
        rw [findIdx_loops hn hk hx]; rfl⟩
  obtain ⟨l, hl, rfl | rfl⟩ := exists_mem_links hd hwen hp <;>
    obtain ⟨h1, h2, -⟩ := across_of_mem_links hd hwen hl
  · rw [h1, key l hl]
  · rw [h2, key l hl, hflip]

/-- The colours and directions of the strands that lead to the places `A`. -/
abbrev rowEnds (d : Diagram Bool) (A : List (Port × Bool)) : List (TangleEnd Label) :=
  A.map fun p => placeEnd d p.1

/-- The word `w` draws the crossings and vertices `s` of the Gauss diagram `d`, one after the other
from the bottom to the top. Its upper ends lead to the places in `row`, and the strand at an end has
met a crossing or a vertex when `true` stands beside the place. A maximum joins two strands of which
one has, so it closes no circle without crossings. -/
inductive Draws (d : Diagram Bool) :
    List (SimpleTangle Label Vertex) → List (ℕ ⊕ ℕ) → List (Port × Bool) → Prop
  | circles : Draws d (circles d) [] []
  | cup {w s A B} (p : Port) (hp : p ∈ ports d) (h : Draws d w s (A ++ B)) :
      Draws d (w ++ [(rowEnds d A, Piece.cup (placeEnd d p), rowEnds d B)]) s
        (A ++ (p, false) :: (across d p, false) :: B)
  | cap {w s A B} (p : Port) {a b : Bool} (hab : (a || b) = true)
      (h : Draws d w s (A ++ (across d p, a) :: (p, b) :: B)) :
      Draws d (w ++ [(rowEnds d A, Piece.cap (placeEnd d p), rowEnds d B)]) s (A ++ B)
  | crossing {w s A B} (c : ℕ) (hc : c < d.chords.length) {o i j a b : Bool}
      (hs : ((i == j) == o) = sgn d c)
      (h : Draws d w s
        (A ++ (Sum.inl (pieceMark o c, i), a) :: (Sum.inl (legMark o c, j), b) :: B)) :
      Draws d (w ++ [(rowEnds d A, Piece.cross (placeEnd d (Sum.inl (pieceMark o c, i)))
        (placeEnd d (Sum.inl (legMark o c, j))) o, rowEnds d B)])
        (s ++ [.inl c]) (A ++ (across d (Sum.inl (legMark o c, !j)), true) ::
          (across d (Sum.inl (pieceMark o c, !i)), true) :: B)
  | vertex {w s A B} (v : ℕ) (hv : v < d.vertices.length) {a : Bool}
      (h : Draws d w s (A ++ (Sum.inr (End.leg v 0), a) :: B)) :
      Draws d (w ++ [(rowEnds d A, Piece.node (coupon d v), rowEnds d B)])
        (s ++ [.inr v]) (A ++ (across d (Sum.inr (End.leg v 2)), true) ::
          (across d (Sum.inr (End.leg v 1)), true) :: B)

/-- The places around a crossing from any place on. -/
theorem exists_around_rotate {c : ℕ} {U V : List Port} (e : around d (.inl c) = U ++ V) :
    ∃ o i j, ((i == j) == o) = sgn d c ∧ V ++ U = [Sum.inl (legMark o c, !j),
      Sum.inl (pieceMark o c, i), Sum.inl (legMark o c, j), Sum.inl (pieceMark o c, !i)] := by
  have key : ∀ s : Bool, ([Sum.inl (Mark.over c, true), Sum.inl (Mark.under c, s),
      Sum.inl (Mark.over c, false), Sum.inl (Mark.under c, !s)] : List Port) = U ++ V →
    ∃ o i j, ((i == j) == o) = s ∧ V ++ U = [Sum.inl (legMark o c, !j),
      Sum.inl (pieceMark o c, i), Sum.inl (legMark o c, j), Sum.inl (pieceMark o c, !i)] := by
    intro s e
    rcases U with - | ⟨_, - | ⟨_, - | ⟨_, - | ⟨_, U⟩⟩⟩⟩ <;>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
    · exact ⟨false, s, false, by cases s <;> rfl, by simp [← e, pieceMark, legMark]⟩
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨true, false, !s, by cases s <;> rfl, by simp [pieceMark, legMark]⟩
    · obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨false, !s, true, by cases s <;> rfl, by simp [pieceMark, legMark]⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      exact ⟨true, true, s, by cases s <;> rfl, by simp [pieceMark, legMark]⟩
    · obtain ⟨rfl, rfl, rfl, rfl, h⟩ := e
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
      exact ⟨false, s, false, by cases s <;> rfl, by simp [pieceMark, legMark]⟩
  refine key _ ?_
  rw [← e]
  cases hs : sgn d c <;> simp [around, List.iterate, turn, hs]

variable {w : List (SimpleTangle Label Vertex)} {l : List (ℕ ⊕ ℕ)} {row : List (Port × Bool)}

/-- A word that leads to all the places around a crossing or a vertex is continued by it. -/
theorem Draws.exists_node (hτ : Function.Involutive (across d)) {v : ℕ ⊕ ℕ} (hv : v ∈ nodes d)
    {U V : List Port} (e : around d v = U ++ V) {A M B : List (Port × Bool)}
    (hM : M.map Prod.fst = V ++ U) (h : Draws d w l (A ++ (M ++ B))) :
    ∃ w', Draws d (w ++ w') (l ++ [v]) (A ++ B) := by
  have h1 : ∀ {l A B} p {a}, (∃ w', Draws d (w ++ w') l (A ++ (across d p, true) :: (p, a) :: B)) →
      ∃ w', Draws d (w ++ w') l (A ++ B) :=
    fun p _ ⟨_, h⟩ => ⟨_, List.append_assoc w _ _ ▸ h.cap p (Bool.true_or _)⟩
  have h2 : ∀ {l A B} p {a}, (∃ w', Draws d (w ++ w') l (A ++ (p, a) :: (across d p, true) :: B)) →
      ∃ w', Draws d (w ++ w') l (A ++ B) := fun {l A B} p {a} ⟨w', h⟩ => ⟨_, by
    rw [← hτ p] at h
    rw [hτ (across d p)] at h
    exact List.append_assoc w _ _ ▸ h.cap (across d p) (Bool.or_true _)⟩
  rcases v with c | v
  · have hc : c < d.chords.length := by simpa [nodes] using hv
    obtain ⟨o, i, j, hs, e2⟩ := exists_around_rotate e
    rw [e2] at hM
    obtain - | ⟨⟨q0, f0⟩, - | ⟨⟨q1, f1⟩, - | ⟨⟨q2, f2⟩, - | ⟨⟨q3, f3⟩, - | ⟨_, M⟩⟩⟩⟩⟩ := M <;>
      simp at hM
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hM
    have h3 := Draws.crossing (A := A ++ [(Sum.inl (legMark o c, !j), f0)])
      (B := (Sum.inl (pieceMark o c, !i), f3) :: B) c hc hs (by simpa using h)
    exact h1 _ (h2 (Sum.inl (legMark o c, !j)) ⟨_, by simpa using h3⟩)
  · have hv : v < d.vertices.length := by simpa [nodes] using hv
    let a : Leg → Port := fun l => Sum.inr (End.leg v l)
    have h3 : ∀ A b B, Draws d w l (A ++ (a 0, b) :: B) → ∃ w', Draws d (w ++ w') (l ++ [.inr v])
        (A ++ (across d (a 2), true) :: (across d (a 1), true) :: B) :=
      fun A b B h => ⟨_, .vertex v hv h⟩
    change [a 0, a 1, a 2] = U ++ V at e
    obtain ⟨x, y, z, rfl | rfl | rfl⟩ : ∃ x y z, M = [(a 0, x), (a 1, y), (a 2, z)] ∨
        M = [(a 1, y), (a 2, z), (a 0, x)] ∨ M = [(a 2, z), (a 0, x), (a 1, y)] := by
      rcases U with - | ⟨_, - | ⟨_, - | ⟨_, U⟩⟩⟩ <;>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      · subst e
        obtain - | ⟨⟨q0, x⟩, - | ⟨⟨q1, y⟩, - | ⟨⟨q2, z⟩, - | ⟨_, M⟩⟩⟩⟩ := M <;> simp at hM
        exact ⟨x, y, z, .inl (by simp [hM])⟩
      · obtain ⟨rfl, rfl⟩ := e
        obtain - | ⟨⟨q0, x⟩, - | ⟨⟨q1, y⟩, - | ⟨⟨q2, z⟩, - | ⟨_, M⟩⟩⟩⟩ := M <;> simp at hM
        exact ⟨z, x, y, .inr (.inl (by simp [hM]))⟩
      · obtain ⟨rfl, rfl, rfl⟩ := e
        obtain - | ⟨⟨q0, x⟩, - | ⟨⟨q1, y⟩, - | ⟨⟨q2, z⟩, - | ⟨_, M⟩⟩⟩⟩ := M <;> simp at hM
        exact ⟨y, z, x, .inr (.inr (by simp [hM]))⟩
      · obtain ⟨rfl, rfl, rfl, h4⟩ := e
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h4.symm
        obtain - | ⟨⟨q0, x⟩, - | ⟨⟨q1, y⟩, - | ⟨⟨q2, z⟩, - | ⟨_, M⟩⟩⟩⟩ := M <;> simp at hM
        exact ⟨x, y, z, .inl (by simp [hM])⟩
    · have h4 := h1 (A := A ++ [(across d (a 2), true)]) (B := (a 2, z) :: B) (a 1)
        (by simpa using h3 A x _ (by simpa using h))
      exact h1 (a 2) (by simpa using h4)
    · have h4 := h2 (A := A ++ [(a 1, y)]) (B := (across d (a 1), true) :: B) (a 2)
        (by simpa using h3 (A ++ [(a 1, y), (a 2, z)]) x B (by simpa using h))
      exact h2 (a 1) (by simpa using h4)
    · exact h1 (a 1) (h2 (a 2) (by
        simpa using h3 (A ++ [(a 2, z)]) x ((a 1, y) :: B) (by simpa using h)))

/-- What is drawn from below is drawn by a word. -/
theorem exists_draws (hd : d.Valid) (hcap : d.caps = 0) (hwen : Mark.wen ∉ d.marks)
    {s : Multiset (ℕ ⊕ ℕ)} {m : List Port} (h : Drawn (across d) (fun v M => around d v ~r M) s m)
    (hs : ∀ v ∈ s, v ∈ nodes d) (hm : ∀ p ∈ m, p ∈ ports d) :
    ∃ l : List (ℕ ⊕ ℕ), (l : Multiset (ℕ ⊕ ℕ)) = s ∧
      ∃ w row, row.map Prod.fst = m ∧ Draws d w l row := by
  induction h with
  | nil => exact ⟨_, rfl, _, _, rfl, .circles⟩
  | @edge s A B x _ ih =>
    obtain ⟨l, e, w, row, hr, h⟩ := ih hs fun p hp => hm p (by simp at hp ⊢; tauto)
    obtain ⟨A, B, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hr
    exact ⟨_, e, _, _, by simp, h.cup x (hm x (by simp))⟩
  | @node s A B M v hM _ ih =>
    obtain ⟨U, V, e, rfl⟩ : ∃ U V, around d v = U ++ V ∧ M = V ++ U := by
      obtain ⟨n, rfl⟩ := hM
      exact ⟨_, _, (List.take_append_drop (n % (around d v).length) _).symm,
        List.rotate_eq_drop_append_take_mod⟩
    have hv := hs v (by simp)
    obtain ⟨l, e', w, row, hr, h⟩ := ih (fun u hu => hs u (by simp [hu])) fun p hp => by
      by_cases hp' : p ∈ around d v
      · rw [← Multiset.mem_coe, ← ends_around hcap]
        exact mem_ends.2 ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hv), hp'⟩
      · rw [e] at hp'
        exact hm p (by simp at hp hp' ⊢; tauto)
    obtain ⟨A, N, rfl, rfl, hN⟩ := List.map_eq_append_iff.1 hr
    obtain ⟨M, B, rfl, hM, rfl⟩ := List.map_eq_append_iff.1 hN
    obtain ⟨w', h⟩ := h.exists_node (involutive_across hd hwen) hv e hM
    exact ⟨l ++ [v], by simp [← e', Multiset.cons_coe], _, _, by simp, h⟩

/-- The crossings and vertices of a planar Gauss diagram are drawn by a word. -/
theorem exists_draws_of_isDiagram (h : IsDiagram d) :
    ∃ l : List (ℕ ⊕ ℕ), (l : Multiset (ℕ ⊕ ℕ)) = nodes d ∧
      ∃ w row, row.map Prod.fst = outer d ∧ Draws d w l row :=
  exists_draws h.1 h.2.1 h.2.2.1 (drawn_of_isDiagram h) (fun _ => id) fun p hp => by
    rw [← Multiset.mem_coe, ← ends_around h.2.1]
    exact mem_ends.2 ⟨_, Multiset.mem_cons_self _ _, hp⟩

/-- The places of a crossing are places of the diagram. -/
theorem mark_mem_ports (hcap : d.caps = 0) {c : ℕ} (hc : c < d.chords.length) (o i : Bool) :
    (Sum.inl (pieceMark o c, i) : Port) ∈ ports d ∧ (Sum.inl (legMark o c, i) : Port) ∈ ports d :=
  ⟨(mem_ports_iff_exists hcap).2 (.inl ⟨c, hc, i, by cases o <;> simp [pieceMark]⟩),
    (mem_ports_iff_exists hcap).2 (.inl ⟨c, hc, i, by cases o <;> simp [legMark]⟩)⟩

/-- The legs of a vertex are places of the diagram. -/
theorem leg_mem_ports (hcap : d.caps = 0) {v : ℕ} (hv : v < d.vertices.length) (l : Leg) :
    (Sum.inr (End.leg v l) : Port) ∈ ports d :=
  (mem_ports_iff_exists hcap).2 (.inr (.inl ⟨v, hv, l, rfl⟩))

/-- The other end of a piece is a place of the diagram. -/
theorem across_mem_ports (hd : d.Valid) (hwen : Mark.wen ∉ d.marks) {p : Port} (hp : p ∈ ports d) :
    across d p ∈ ports d := by
  obtain ⟨m, hm, rfl | rfl⟩ := exists_mem_links hd hwen hp <;>
    obtain ⟨h1, h2, -⟩ := across_of_mem_links hd hwen hm
  · exact h1 ▸ (mem_ports_of_mem_links hd hwen hm).2
  · exact h2 ▸ (mem_ports_of_mem_links hd hwen hm).1

/-- The word leads to places of the diagram. -/
theorem Draws.mem_ports (hd : d.Valid) (hcap : d.caps = 0) (hwen : Mark.wen ∉ d.marks)
    (h : Draws d w l row) : ∀ p ∈ row, p.1 ∈ ports d := by
  induction h with
  | circles => simp
  | cup p hp h ih =>
    simp only [List.mem_append, List.mem_cons] at ih ⊢
    rintro q (hq | rfl | rfl | hq)
    exacts [ih q (.inl hq), hp, across_mem_ports hd hwen hp, ih q (.inr hq)]
  | cap p hab h ih =>
    simp only [List.mem_append, List.mem_cons] at ih ⊢
    exact fun q hq => ih q (hq.imp_right fun h => .inr (.inr h))
  | crossing c hc hs h ih =>
    simp only [List.mem_append, List.mem_cons] at ih ⊢
    rintro q (hq | rfl | rfl | hq)
    exacts [ih q (.inl hq), across_mem_ports hd hwen (mark_mem_ports hcap hc _ _).2,
      across_mem_ports hd hwen (mark_mem_ports hcap hc _ _).1, ih q (.inr (.inr (.inr hq)))]
  | vertex v hv h ih =>
    simp only [List.mem_append, List.mem_cons] at ih ⊢
    rintro q (hq | rfl | rfl | hq)
    exacts [ih q (.inl hq), across_mem_ports hd hwen (leg_mem_ports hcap hv _),
      across_mem_ports hd hwen (leg_mem_ports hcap hv _), ih q (.inr (.inr hq))]

/-- The word that draws a Gauss diagram is a sliced diagram. -/
theorem Draws.isPath (hd : d.Valid) (hcap : d.caps = 0) (hwen : Mark.wen ∉ d.marks)
    (h : Draws d w l row) :
    IsPath TangleEnd.flip Vertex.bot Vertex.top [] w (rowEnds d row) := by
  induction h with
  | circles =>
    rw [TrivalentIsotopy.circles]
    induction bareLoops d with
    | nil => rfl
    | cons k L ih => exact SlicedTangle.isPath_append (t := []) ⟨rfl, rfl, rfl⟩ ih
  | cup p hp h ih =>
    refine SlicedTangle.isPath_append ih ⟨by simp [Layer.dom, Piece.dom, Piece.cup], ?_⟩
    simp [Layer.cod, Piece.cod, Piece.cup, IsPath, placeEnd_across hd hwen hp]
  | @cap w s A B p a b hab h ih =>
    refine SlicedTangle.isPath_append ih ⟨?_, by simp [Layer.cod, Piece.cod, Piece.cap, IsPath]⟩
    simp [Layer.dom, Piece.dom, Piece.cap,
      placeEnd_across hd hwen (h.mem_ports hd hcap hwen (p, b) (by simp))]
  | @crossing w s A B c hc o i j a b hs h ih =>
    refine SlicedTangle.isPath_append ih ⟨by simp [Layer.dom, Piece.dom, Piece.cross], ?_⟩
    simp only [Layer.cod, Piece.cod, Piece.cross, IsPath, rowEnds, List.map_append, List.map_cons,
      placeEnd_across hd hwen (mark_mem_ports hcap hc o _).1,
      placeEnd_across hd hwen (mark_mem_ports hcap hc o _).2, List.append_assoc]
    simp [placeEnd, TangleEnd.flip]
  | vertex v hv h ih =>
    refine SlicedTangle.isPath_append ih ⟨?_, ?_⟩
    · simp only [Layer.dom, Piece.dom, Piece.node, Vertex.bot, coupon, rowEnds, List.map_append,
        List.map_cons, Bool.not_not, List.append_assoc]
      rfl
    · simp only [Layer.cod, Piece.cod, Piece.node, Vertex.top, coupon, IsPath, rowEnds,
        List.map_append, List.map_cons, placeEnd_across hd hwen (leg_mem_ports hcap hv _),
        List.append_assoc]
      rfl

end RefinedNotions.TrivalentIsotopy
