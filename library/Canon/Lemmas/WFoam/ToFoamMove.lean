import Canon.WFoam.SignedKTG
import Canon.Lemmas.WFoam.Diagram
import Canon.Lemmas.WFoam.Renumber
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Reidemeister moves of knotted graphs read on foam diagrams

A diagram of a signed knotted trivalent graph becomes a diagram of an orientable w-foam when
some of its vertices have their legs `1` and `2` exchanged and every vertex gets a foam type.
For any choice of the types this carries every Reidemeister move of knotted graphs to a chain of
relations of orientable foams. The fourth move across the distinguished edge is one R4; across
one of the two other edges it is an R4 followed by an R2, with OC where the piece passes over.

## Main results

* `WFoamB.SKTG.cong_relabel_of_move`: a move gives congruent foam diagrams.
* `WFoamB.SKTG.Move.starts_eq`: a move keeps the vertices and the directions of the edges.
-/

namespace WFoamB

namespace Diagram

variable {σ τ : Type}

/-! ### Dressing the words of a diagram -/

/-- Substitute `F` into every word and put the marks `g ε` nearest to every end `ε`, the first
of them outermost; the chords get the attributes `cs`. -/
def dress (F : Mark → List Mark) (g : End → List Mark) (cs : List τ) (d : Diagram σ) : Diagram τ :=
  mk d.ends d.vertices d.caps
    (d.strands.map fun s => (s.1, g s.1 ++ s.2.1.flatMap F ++ (g s.2.2).reverse, s.2.2))
    (d.loops.map fun w => w.flatMap F) cs

theorem strands_dress (F : Mark → List Mark) (g : End → List Mark) (cs : List τ) (d : Diagram σ) :
    (d.dress F g cs).strands =
      d.strands.map fun s => (s.1, g s.1 ++ s.2.1.flatMap F ++ (g s.2.2).reverse, s.2.2) :=
  rfl

theorem chords_dress (F : Mark → List Mark) (g : End → List Mark) (cs : List τ) (d : Diagram σ) :
    (d.dress F g cs).chords = cs :=
  rfl

theorem dress_congr {F F' : Mark → List Mark} {g g' : End → List Mark} (cs : List τ)
    {d : Diagram σ} (hF : ∀ z ∈ d.marks, F z = F' z) (hg : ∀ ε, g ε = g' ε) :
    d.dress F g cs = d.dress F' g' cs := by
  obtain rfl : g = g' := funext hg
  have hw : ∀ w ∈ d.words, w.flatMap F = w.flatMap F' := fun w hw =>
    List.flatMap_congr fun z hz => hF z (List.mem_flatten.2 ⟨w, hw, hz⟩)
  unfold dress
  congr 1
  · exact List.map_congr_left fun s hs => by
      rw [hw _ (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
  · exact List.map_congr_left fun w h => hw _ (List.mem_append_right _ h)

theorem setChords_dress (F : Mark → List Mark) (g : End → List Mark) (cs cs' : List τ)
    (d : Diagram σ) : (d.dress F g cs).setChords cs' = d.dress F g cs' :=
  rfl

theorem bindMarks_dress {h : Mark → List Mark} (F : Mark → List Mark) {g : End → List Mark}
    (hg : ∀ ε, ∀ z ∈ g ε, (h z).length ≤ 1) (cs : List τ) (d : Diagram σ) :
    (d.dress F g cs).bindMarks h =
      d.dress (fun z => (F z).flatMap h) (fun ε => (g ε).flatMap h) cs := by
  have hr : ∀ l : List Mark, (∀ z ∈ l, (h z).length ≤ 1) →
      l.reverse.flatMap h = (l.flatMap h).reverse := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha : (h a).reverse = h a := by
        have h1 := hl a List.mem_cons_self
        match hha : h a with
        | [] => rfl
        | [_] => rfl
        | _ :: _ :: _ => rw [hha] at h1; simp at h1
      rw [List.reverse_cons, List.flatMap_append, ih fun z hz => hl z (List.mem_cons_of_mem _ hz),
        List.flatMap_singleton, List.flatMap_cons, List.reverse_append, ha]
  simp only [bindMarks, dress, setStrands, setLoops, mk, strands, loops, ends, vertices, caps,
    chords, List.map_map, Function.comp_def, List.flatMap_append, List.flatMap_assoc]
  congr 4
  · exact List.map_congr_left fun s _ => by rw [hr _ (hg _)]

theorem mapMarks_dress (ρ : Mark → Mark) (F : Mark → List Mark) (g : End → List Mark)
    (cs : List τ) (d : Diagram σ) :
    (d.dress F g cs).mapMarks ρ =
      d.dress (fun z => (F z).map ρ) (fun ε => (g ε).map ρ) cs := by
  simp only [mapMarks, dress, setStrands, setLoops, mk, strands, loops, ends, vertices, caps,
    chords, List.map_map, Function.comp_def, List.map_append, List.map_flatMap, List.map_reverse]
  rfl

theorem insertAt_dress (F : Mark → List Mark) (g : End → List Mark) (cs : List τ) {d : Diagram σ}
    (hd : ∀ s ∈ d.strands, s.1 ≠ s.2.2) (ε : End) (x : Mark) :
    (d.dress F g cs).insertAt ε x =
      d.dress F (fun e => if e = ε then x :: g e else g e) cs := by
  simp only [insertAt, dress, setStrands, mk, strands, loops, ends, vertices, caps, chords,
    List.map_map, Function.comp_def]
  congr 4
  refine List.map_congr_left fun s hs => ?_
  by_cases h1 : s.1 = ε
  · subst h1
    simp
    exact fun h => absurd h.symm (hd s hs)
  · by_cases h2 : s.2.2 = ε
    · subst h2
      simp [h1]
    · simp [h1, h2]

theorem isSome_strandFrom_dress (F : Mark → List Mark) (g : End → List Mark) (cs : List τ)
    (d : Diagram σ) (ε : End) :
    ((d.dress F g cs).strandFrom ε).isSome = (d.strandFrom ε).isSome := by
  unfold strandFrom
  rw [strands_dress, List.find?_map, Option.isSome_map]
  rfl

theorem strandEnds_dress (F : Mark → List Mark) (g : End → List Mark) (cs : List τ)
    (d : Diagram σ) : (d.dress F g cs).strandEnds = d.strandEnds := by
  unfold strandEnds
  rw [strands_dress, List.flatMap_map]

theorem marks_dress_perm (F : Mark → List Mark) (g : End → List Mark) (cs : List τ)
    (d : Diagram σ) :
    (d.dress F g cs).marks.Perm (d.marks.flatMap F ++ d.strandEnds.flatMap g) := by
  have e1 : ∀ S : List Strand,
      ((S.map fun s => g s.1 ++ s.2.1.flatMap F ++ (g s.2.2).reverse).flatten).Perm
        ((S.map fun s => s.2.1).flatten.flatMap F ++
          (S.flatMap fun s => [s.1, s.2.2]).flatMap g) := by
    intro S
    induction S with
    | nil => exact List.Perm.refl _
    | cons s S ih =>
      rw [List.perm_iff_count] at ih
      rw [List.perm_iff_count]
      intro a
      have := ih a
      simp only [List.map_cons, List.flatten_cons, List.flatMap_append, List.flatMap_cons,
        List.cons_append, List.nil_append, List.count_append,
        List.count_reverse] at this ⊢
      omega
  have e2 : ∀ L : List (List Mark),
      (L.map fun w => w.flatMap F).flatten = L.flatten.flatMap F := by
    intro L
    induction L with
    | nil => rfl
    | cons w L ih => simp [ih]
  unfold marks words strandEnds
  rw [strands_dress, List.map_map, List.flatten_append, List.flatten_append, List.flatMap_append]
  refine (((e1 d.strands).append (List.Perm.of_eq (e2 d.loops)))).trans ?_
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem nextTo_dress (F : Mark → List Mark) {g : End → List Mark} (cs : List τ) {d : Diagram σ}
    {ε : End} (hε : ε ∈ d.strandEnds) {x : Mark} {t : List Mark} (hg : g ε = x :: t) :
    NextTo x ε (d.dress F g cs) := by
  obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 hε
  refine ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;> subst h
  · exact Or.inl ⟨rfl, by simp [hg]⟩
  · exact Or.inr ⟨rfl, by simp [hg]⟩

theorem Adjacent.symm {x y : Mark} {d : Diagram σ} (h : Adjacent x y d) : Adjacent y x d :=
  Or.symm h

theorem adjacent_dress_end (F : Mark → List Mark) {g : End → List Mark} (cs : List τ)
    {d : Diagram σ} {ε : End} (hε : ε ∈ d.strandEnds) {x y : Mark} {t : List Mark}
    (hg : g ε = x :: y :: t) : Adjacent x y (d.dress F g cs) := by
  obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 hε
  have hw : g s.1 ++ s.2.1.flatMap F ++ (g s.2.2).reverse ∈ (d.dress F g cs).words :=
    List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, rfl⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;> subst h
  · refine Or.inl ⟨_, hw, [], t ++ s.2.1.flatMap F ++ (g s.2.2).reverse, ?_⟩
    simp [hg]
  · refine Or.inr ⟨_, hw, g s.1 ++ s.2.1.flatMap F ++ t.reverse, [], ?_⟩
    simp [hg]

theorem before_dress_mark (g : End → List Mark) {F : Mark → List Mark} (cs : List τ)
    {d : Diagram σ} {z : Mark} (hz : z ∈ d.marks) {x y : Mark} {u v : List Mark}
    (hF : F z = u ++ x :: y :: v) : Before x y (d.dress F g cs) := by
  obtain ⟨w, hw, hzw⟩ := List.mem_flatten.1 hz
  have hin : [x, y] <:+: w.flatMap F := by
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hzw
    refine ⟨l₁.flatMap F ++ u, v ++ l₂.flatMap F, ?_⟩
    simp [hF]
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
    obtain ⟨a, b, hab⟩ := hin
    refine ⟨g s.1 ++ s.2.1.flatMap F ++ (g s.2.2).reverse,
      List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩, rfl⟩),
      g s.1 ++ a, b ++ (g s.2.2).reverse, ?_⟩
    rw [← hab]
    simp
  · exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨w, hw, rfl⟩), hin⟩

end Diagram

open Diagram

namespace SKTG

/-! ### The relabelling -/

/-- Exchange the legs `1` and `2` of the vertices `v` with `T v`. -/
def flipEnd (T : ℕ → Bool) : End → End
  | End.leg v l => End.leg v (if T v then -l else l)
  | ε => ε

/-- A diagram with the legs `1` and `2` of the vertices of type `true` exchanged and the types
`T` at its vertices. -/
def relabel {σ : Type} (T : ℕ → Bool) (d : Diagram σ) : Diagram σ :=
  (d.mapEnds (flipEnd T)).setVertices ((List.range d.vertices.length).map T)

theorem flipEnd_leg (T : ℕ → Bool) (v : ℕ) (l : Leg) :
    flipEnd T (End.leg v l) = End.leg v (if T v then -l else l) :=
  rfl

theorem flipEnd_flipEnd (T : ℕ → Bool) (e : End) : flipEnd T (flipEnd T e) = e := by
  rcases e with i | ⟨v, l⟩ | c
  · rfl
  · change End.leg v (if T v then -(if T v then -l else l) else if T v then -l else l) = _
    cases T v <;> simp <;> rfl
  · rfl

theorem flipEnd_injective (T : ℕ → Bool) : Function.Injective (flipEnd T) :=
  Function.LeftInverse.injective (flipEnd_flipEnd T)

theorem valid_relabel {σ : Type} (T : ℕ → Bool) {d : Diagram σ} (h : d.Valid) :
    (relabel T d).Valid := by
  have h1 : (d.mapEnds (flipEnd T)).Valid := by
    refine h.mapEnds ?_
    unfold skeletonEnds
    rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_flatMap]
    refine List.Perm.append (List.Perm.append (List.Perm.of_eq rfl) ?_) (List.Perm.of_eq rfl)
    refine List.Perm.flatMap_left _ fun v _ => ?_
    simp only [List.map_cons, List.map_nil, flipEnd_leg]
    cases T v
    · exact List.Perm.refl _
    · exact List.Perm.cons _ (List.Perm.swap _ _ _)
  refine ⟨h1.1.trans (List.Perm.of_eq ?_), h1.2⟩
  unfold skeletonEnds
  change _ = _ ++ (List.range ((List.range d.vertices.length).map T).length).flatMap _ ++ _
  rw [List.length_map, List.length_range]
  rfl

/-! ### The marks at a crossing next to a vertex -/

/-- The numbers of equal over passages are equal. -/
theorem over_inj {a b : ℕ} (h : Mark.over a = Mark.over b) : a = b :=
  Sum.inl.inj (Sum.inl.inj (h : (Sum.inl (Sum.inl a) : (ℕ ⊕ ℕ) ⊕ Unit) = Sum.inl (Sum.inl b)))

/-- The numbers of equal under passages are equal. -/
theorem under_inj {a b : ℕ} (h : Mark.under a = Mark.under b) : a = b :=
  Sum.inr.inj (Sum.inl.inj (h : (Sum.inl (Sum.inr a) : (ℕ ⊕ ℕ) ⊕ Unit) = Sum.inl (Sum.inr b)))

/-- An over passage is not an under passage. -/
theorem over_ne (a b : ℕ) : Mark.over a ≠ Mark.under b := fun h => by cases h

/-- The passage through the crossing `k` on a leg that is crossed, `up` saying whether the
crossing piece passes over. -/
def legMark (up : Bool) (k : ℕ) : Mark := if up then Mark.under k else Mark.over k

/-- The passage through the crossing `k` on the crossing piece. -/
def pieceMark (up : Bool) (k : ℕ) : Mark := if up then Mark.over k else Mark.under k

theorem legMark_def (up : Bool) (k : ℕ) :
    legMark up k = if up then Mark.under k else Mark.over k :=
  rfl

theorem pieceMark_def (up : Bool) (k : ℕ) :
    pieceMark up k = if up then Mark.over k else Mark.under k :=
  rfl

/-- Two consecutive passages of the crossing piece, the first of `a` and `b` first when `q`. -/
def pair (up q : Bool) (a b : ℕ) : List Mark :=
  if q then [pieceMark up a, pieceMark up b] else [pieceMark up b, pieceMark up a]

theorem legMark_inj {up : Bool} {a b : ℕ} : legMark up a = legMark up b ↔ a = b := by
  constructor
  · intro h
    cases up
    · exact over_inj h
    · exact under_inj h
  · exact fun h => h ▸ rfl

theorem pieceMark_inj {up : Bool} {a b : ℕ} : pieceMark up a = pieceMark up b ↔ a = b := by
  constructor
  · intro h
    cases up
    · exact under_inj h
    · exact over_inj h
  · exact fun h => h ▸ rfl

theorem legMark_ne_pieceMark (up : Bool) (a b : ℕ) : legMark up a ≠ pieceMark up b := by
  intro h
  cases up
  · exact over_ne a b h
  · exact over_ne b a h.symm

theorem map_legMark (ρ : ℕ → ℕ) (up : Bool) (k : ℕ) :
    (legMark up k).map ρ = legMark up (ρ k) := by
  cases up <;> rfl

theorem map_pieceMark (ρ : ℕ → ℕ) (up : Bool) (k : ℕ) :
    (pieceMark up k).map ρ = pieceMark up (ρ k) := by
  cases up <;> rfl

theorem map_pair (ρ : ℕ → ℕ) (up q : Bool) (a b : ℕ) :
    (pair up q a b).map (Mark.map ρ) = pair up q (ρ a) (ρ b) := by
  cases q <;> simp [pair, map_pieceMark]

theorem pair_comm (up q : Bool) (a b : ℕ) : pair up (!q) b a = pair up q a b := by
  cases q <;> rfl

/-! ### The diagram around the vertex -/

/-- Two different legs of a vertex are different ends. -/
theorem leg_ne (v : ℕ) (l l' : Leg) : (End.leg v l = End.leg v l') ↔ l = l' :=
  ⟨fun he => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj he))).2, fun he => he ▸ rfl⟩

/-- The passages of the chords `0, …, n - 1`. -/
def allMarks (n : ℕ) : List Mark :=
  (List.range n).flatMap fun c => [Mark.over c, Mark.under c]

theorem allMarks_succ (n : ℕ) : allMarks (n + 1) = allMarks n ++ [Mark.over n, Mark.under n] := by
  simp [allMarks, List.range_succ]

/-- What the diagram `e`, from which the passage of the crossing `c` on a leg of the vertex `v`
was taken out, must satisfy; the crossings are numbered below `n`, and it has no wens. -/
structure Around (up : Bool) (v c n : ℕ) (e : Diagram Bool) : Prop where
  /-- The vertex is one of the diagram. -/
  vertex_lt : v < e.vertices.length
  /-- The crossing is one of the diagram. -/
  chord_lt : c < n
  /-- The edges join the ends of the skeleton. -/
  ends_perm : e.strandEnds.Perm e.skeletonEnds
  /-- The marks are all passages but one. -/
  marks_perm : (legMark up c :: e.marks).Perm (allMarks n)

variable {up : Bool} {v c n : ℕ} {e : Diagram Bool}

theorem mem_allMarks {z : Mark} {m : ℕ} (h : z ∈ allMarks m) :
    ∃ k < m, z = Mark.over k ∨ z = Mark.under k := by
  obtain ⟨k, hk, hz⟩ := List.mem_flatMap.1 h
  exact ⟨k, List.mem_range.1 hk, by simpa using hz⟩

theorem nodup_allMarks (m : ℕ) : (allMarks m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    rw [allMarks_succ, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
      intro h
      exact over_ne m m (List.mem_singleton.1 h)
    · intro a ha b hb hab
      subst hab
      obtain ⟨k, hk, h | h⟩ := mem_allMarks ha <;> subst h <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;>
        rcases hb with hb | hb
      · exact hk.ne (over_inj hb)
      · exact over_ne _ _ hb
      · exact over_ne _ _ hb.symm
      · exact hk.ne (under_inj hb)

theorem pieceMark_mem_allMarks (up : Bool) {k m : ℕ} (h : k < m) :
    pieceMark up k ∈ allMarks m :=
  List.mem_flatMap.2 ⟨k, List.mem_range.2 h, by cases up <;> simp [pieceMark]⟩

theorem Around.pieceMark_mem (h : Around up v c n e) : pieceMark up c ∈ e.marks :=
  (List.mem_cons.1 (h.marks_perm.mem_iff.2 (pieceMark_mem_allMarks up h.chord_lt))).resolve_left
    (Ne.symm (legMark_ne_pieceMark up c c))

theorem Around.nodup_marks (h : Around up v c n e) : e.marks.Nodup :=
  (List.nodup_cons.1 (h.marks_perm.nodup_iff.2 (nodup_allMarks n))).2

theorem Around.mark_lt (h : Around up v c n e) {z : Mark} (hz : z ∈ e.marks) :
    (∃ k < n, z = Mark.over k ∨ z = Mark.under k) ∧ z ≠ legMark up c :=
  ⟨mem_allMarks (h.marks_perm.mem_iff.1 (List.mem_cons_of_mem _ hz)),
    fun e' => (List.nodup_cons.1 (h.marks_perm.nodup_iff.2 (nodup_allMarks n))).1 (e' ▸ hz)⟩

theorem Around.strand_ne (h : Around up v c n e) : ∀ s ∈ e.strands, s.1 ≠ s.2.2 := by
  intro s hs
  have hnd : e.strandEnds.Nodup := h.ends_perm.nodup_iff.2 e.nodup_skeletonEnds
  have hnd' := (List.nodup_flatMap.1 hnd).1 s hs
  simpa using hnd'

theorem Around.leg_mem (h : Around up v c n e) (l : Leg) : End.leg v l ∈ e.strandEnds := by
  refine h.ends_perm.mem_iff.2 (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨v, List.mem_range.2 h.vertex_lt, ?_⟩)))
  fin_cases l <;> simp

/-- The dressing with the words `a`, `b`, `b'` at the legs of `v` and the word `L` in place of
the passage of `c` on the crossing piece. -/
def at3 (up : Bool) (v c : ℕ) (L a b b' : List Mark) (cs : List Bool) (e : Diagram Bool) :
    Diagram Bool :=
  e.dress (fun z => if z = pieceMark up c then L else [z])
    (fun ε => if ε = End.leg v 0 then a else if ε = End.leg v 1 then b
      else if ε = End.leg v 2 then b' else []) cs

theorem Around.valid_at3 (h : Around up v c n e) {L a b b' new : List Mark} {cs : List Bool}
    (hL : (L ++ a ++ b ++ b').Perm (legMark up c :: pieceMark up c :: new))
    (hcs : allMarks cs.length = allMarks n ++ new) :
    (at3 up v c L a b b' cs e).Valid := by
  refine ⟨?_, ?_⟩
  · rw [at3, strandEnds_dress]
    exact h.ends_perm
  · have hm := marks_dress_perm (fun z => if z = pieceMark up c then L else [z])
      (fun ε => if ε = End.leg v 0 then a else if ε = End.leg v 1 then b
        else if ε = End.leg v 2 then b' else []) cs e
    have hmk : (e.marks.flatMap fun z => if z = pieceMark up c then L else [z]).Perm
        (L ++ e.marks.erase (pieceMark up c)) := by
      refine ((List.perm_cons_erase h.pieceMark_mem).flatMap_right _).trans ?_
      rw [List.flatMap_cons, if_pos rfl]
      refine List.Perm.append_left _ (List.Perm.of_eq ?_)
      rw [List.flatMap_congr (g := fun z => [z]), List.flatMap_singleton']
      intro z hz
      exact if_neg ((h.nodup_marks.mem_erase_iff.1 hz).1)
    have hend : (e.strandEnds.flatMap fun ε => if ε = End.leg v 0 then a
        else if ε = End.leg v 1 then b else if ε = End.leg v 2 then b' else []).Perm
          (a ++ b ++ b') := by
      have hne : ∀ {l l' : Leg}, l ≠ l' → End.leg v l ≠ End.leg v l' := fun hl he =>
        hl (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj he))).2
      have hnd : e.strandEnds.Nodup := h.ends_perm.nodup_iff.2 e.nodup_skeletonEnds
      have hp : e.strandEnds.Perm (End.leg v 0 :: End.leg v 1 :: End.leg v 2 ::
          ((e.strandEnds.erase (End.leg v 0)).erase (End.leg v 1)).erase (End.leg v 2)) := by
        refine (List.perm_cons_erase (h.leg_mem 0)).trans (List.Perm.cons _ ?_)
        refine (List.perm_cons_erase ((List.mem_erase_of_ne (hne (by decide))).2
          (h.leg_mem 1))).trans (List.Perm.cons _ ?_)
        exact List.perm_cons_erase ((List.mem_erase_of_ne (hne (by decide))).2
          ((List.mem_erase_of_ne (hne (by decide))).2 (h.leg_mem 2)))
      refine (hp.flatMap_right _).trans (List.Perm.of_eq ?_)
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, if_pos rfl,
        if_neg (hne (by decide)), if_pos rfl, if_neg (hne (by decide)),
        if_neg (hne (by decide)), if_pos rfl, ← List.append_assoc, ← List.append_assoc]
      rw [List.flatMap_eq_nil_iff.2, List.append_nil]
      intro ε hε
      have h2 := ((hnd.erase _).erase _).mem_erase_iff.1 hε
      have h1 := (hnd.erase _).mem_erase_iff.1 h2.2
      have h0 := hnd.mem_erase_iff.1 h1.2
      rw [if_neg h0.1, if_neg h1.1, if_neg h2.1]
    have hperm : (at3 up v c L a b b' cs e).marks.Perm (allMarks n ++ new) := by
      refine (hm.trans (hmk.append hend)).trans ?_
      have hb := (h.marks_perm.symm.trans
        ((List.perm_cons_erase h.pieceMark_mem).cons _)).append_right new
      refine List.Perm.trans ?_ hb.symm
      rw [List.perm_iff_count] at hL ⊢
      intro x
      have := hL x
      simp only [List.count_append, List.count_cons] at this ⊢
      omega
    rw [show (at3 up v c L a b b' cs e).chords = cs from rfl]
    refine List.Perm.trans (List.Perm.of_eq (List.filter_eq_self.2 fun z hz => ?_))
      (hperm.trans (List.Perm.of_eq hcs.symm))
    obtain ⟨k, -, hk | hk⟩ := mem_allMarks (hcs.symm ▸ hperm.mem_iff.1 hz) <;>
      subst hk <;> exact decide_eq_true (fun h' => by cases h')

theorem chords_at3 (L a b b' : List Mark) (cs : List Bool) :
    (at3 up v c L a b b' cs e).chords = cs :=
  rfl

theorem isSome_strandFrom_at3 (L a b b' : List Mark) (cs : List Bool) (ε : End) :
    ((at3 up v c L a b b' cs e).strandFrom ε).isSome = (e.strandFrom ε).isSome :=
  isSome_strandFrom_dress _ _ _ _ _

/-- The list of attributes after two chords have exchanged their numbers. -/
theorem swap_list {cs cs' : List Bool} {a b : ℕ} (ha : a < cs.length) (hb : b < cs.length)
    (hlen : cs'.length = cs.length)
    (h : ∀ i < cs.length, cs'.getD i true =
      cs.getD (if i = a then b else if i = b then a else i) true) :
    ((List.range cs.length).filterMap fun i =>
      cs[if i = a then b else if i = b then a else i]?) = cs' := by
  have e1 : ∀ i ∈ List.range cs.length,
      cs[if i = a then b else if i = b then a else i]? =
        some (cs.getD (if i = a then b else if i = b then a else i) true) := by
    intro i hi
    have hi' : (if i = a then b else if i = b then a else i) < cs.length := by
      have := List.mem_range.1 hi
      split_ifs <;> assumption
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  rw [List.filterMap_congr e1, List.filterMap_eq_map']
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, ← h i (hlen ▸ h2), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

/-- Renumbering two crossings that both lie at the vertex. -/
theorem Around.swapChords_at3 (h : Around up v c n e) {L L' a a₁ b b₁ b' b₁' : List Mark}
    {cs cs' : List Bool} {k : ℕ} (hk : n ≤ k) (hkl : k < cs.length)
    (hL : L.map (Mark.map fun i => if i = c then k else if i = k then c else i) = L')
    (ha : a.map (Mark.map fun i => if i = c then k else if i = k then c else i) = a₁)
    (hb : b.map (Mark.map fun i => if i = c then k else if i = k then c else i) = b₁)
    (hb' : b'.map (Mark.map fun i => if i = c then k else if i = k then c else i) = b₁')
    (hlen : cs'.length = cs.length)
    (hcs : ∀ i < cs.length, cs'.getD i true =
      cs.getD (if i = c then k else if i = k then c else i) true) :
    (at3 up v c L a b b' cs e).swapChords c k = at3 up v c L' a₁ b₁ b₁' cs' e := by
  unfold swapChords
  rw [chords_at3, swap_list (lt_of_lt_of_le h.chord_lt (hk.trans hkl.le)) hkl hlen hcs,
    at3, mapMarks_dress, setChords_dress]
  refine dress_congr _ (fun z hz => ?_) fun ε => ?_
  · try dsimp only
    by_cases hzc : z = pieceMark up c
    · rw [if_pos hzc, if_pos hzc, hL]
    · rw [if_neg hzc, if_neg hzc, List.map_singleton]
      obtain ⟨⟨i, hi, hiz⟩, hne⟩ := h.mark_lt hz
      have hic : i ≠ c := by
        rintro rfl
        cases up <;> rcases hiz with rfl | rfl <;>
          first
            | exact hzc rfl
            | exact hne rfl
      have hik : i ≠ k := by omega
      rcases hiz with rfl | rfl <;> simp [Mark.map, hic, hik]
  · try dsimp only
    split_ifs <;> first | exact ha | exact hb | exact hb' | rfl

/-- Renumbering gives congruent diagrams. -/
theorem cong_swapChords {d d' : Diagram Bool} (hd : d.Valid) (hd' : d'.Valid) {a b : ℕ}
    (ha : a < d.chords.length) (hb : b < d.chords.length) (he : d.swapChords a b = d') :
    WFoamB.Cong ORel ofoamAux d d' :=
  WFoamB.Cong.of _ _ ⟨hd, hd', Or.inr (Or.inl
    ⟨a, List.mem_range.2 ha, b, List.mem_range.2 hb, he.symm⟩)⟩

/-! ### R4, with OC for a piece that passes over -/

/-- The fourth move of foams at the crossing `c` on the stem, with other passages left on the
inner and the outer edge: `m` is the number of the new crossing, and `i` says whether the piece
meets the inner edge first; for a piece that passes over both orders are congruent. -/
theorem Around.cong_moveR4 (h : Around up v c n e) {L₁ L₂ b b' : List Mark} {new : List Mark}
    {cs : List Bool} (i : Bool) (s : Bool) (hs : cs.getD c true = s)
    (hi : up = true ∨ i = ((s == (e.strandFrom (End.leg v 0)).isSome) == e.vertices.getD v true))
    (hnew : (L₁ ++ L₂ ++ b ++ b').Perm new)
    (hcs : allMarks cs.length = allMarks n ++ new)
    (hb : ∀ z ∈ L₁ ++ L₂ ++ b ++ b', z ≠ legMark up c ∧ z ≠ pieceMark up c) :
    WFoamB.Cong ORel ofoamAux
      (at3 up v c (L₁ ++ pieceMark up c :: L₂) [legMark up c] b b' cs e)
      (at3 up v c (L₁ ++ pair up i c cs.length ++ L₂) [] (legMark up c :: b)
        (legMark up cs.length :: b')
        (cs.set c (if (e.strandFrom (End.leg v 0)).isSome != (e.strandFrom (End.leg v 1)).isSome
            then s else !s) ++
          [if (e.strandFrom (End.leg v 0)).isSome != (e.strandFrom (End.leg v 2)).isSome
            then s else !s]) e) := by
  set m := cs.length with hm
  set cs' := cs.set c (if (e.strandFrom (End.leg v 0)).isSome != (e.strandFrom (End.leg v 1)).isSome
            then s else !s) ++
          [if (e.strandFrom (End.leg v 0)).isSome != (e.strandFrom (End.leg v 2)).isSome
            then s else !s] with hcs'
  set A := at3 up v c (L₁ ++ pieceMark up c :: L₂) [legMark up c] b b' cs e with hA
  set B : Bool → Diagram Bool := fun q => at3 up v c (L₁ ++ pair up q c m ++ L₂) []
    (legMark up c :: b) (legMark up m :: b') cs' e with hB
  have hcm : c < m := by
    have h1 : pieceMark up c ∈ allMarks cs.length :=
      hcs ▸ List.mem_append_left _ (pieceMark_mem_allMarks up h.chord_lt)
    obtain ⟨k, hk, hk'⟩ := mem_allMarks h1
    cases up <;> rcases hk' with hk' | hk'
    · exact absurd hk'.symm (over_ne _ _)
    · exact (under_inj hk') ▸ hk
    · exact (over_inj hk') ▸ hk
    · exact absurd hk' (over_ne _ _)
  have hVA : A.Valid := by
    refine h.valid_at3 (new := new) ?_ hcs
    rw [List.perm_iff_count] at hnew ⊢
    intro x
    have := hnew x
    simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
    omega
  have hVB : ∀ q, (B q).Valid := by
    intro q
    refine h.valid_at3 (new := new ++ [Mark.over m, Mark.under m]) ?_ ?_
    · rw [List.perm_iff_count] at hnew ⊢
      intro x
      have := hnew x
      cases up <;> cases q <;>
        simp only [pair, pieceMark, legMark, List.count_append, List.count_cons, List.count_nil,
          Bool.false_eq_true, if_true, if_false] at this ⊢ <;>
        omega
    · rw [hcs', List.length_append, List.length_set, List.length_singleton, allMarks_succ, hcs,
        List.append_assoc]
  set i₀ : Bool := up || ((s == (e.strandFrom (End.leg v 0)).isSome) == e.vertices.getD v true)
    with hi₀
  have hmv : moveR4 up v c A = B i₀ := by
    have hs0 : sgn A c = s := hs
    have hst : ∀ l, (A.strandFrom (End.leg v l)).isSome = (e.strandFrom (End.leg v l)).isSome :=
      fun l => isSome_strandFrom_at3 _ _ _ _ _ _
    have hvs : A.vertices = e.vertices := rfl
    unfold moveR4
    simp only [hst, hs0, hvs, ← hi₀, ← legMark_def, ← pieceMark_def]
    rw [hA, at3, chords_dress, bindMarks_dress, insertAt_dress _ _ _ h.strand_ne,
      insertAt_dress _ _ _ h.strand_ne, setChords_dress, hB]
    · refine dress_congr _ (fun z hz => ?_) fun ε => ?_
      · try dsimp only
        have hfix : ∀ l : List Mark, (∀ w ∈ l, w ≠ legMark up c ∧ w ≠ pieceMark up c) →
            (l.flatMap fun z => if z = legMark up c then []
              else if z = pieceMark up c then
                if i₀ then [pieceMark up c, pieceMark up cs.length]
                else [pieceMark up cs.length, pieceMark up c]
              else [z]) = l := by
          intro l hl
          refine (List.flatMap_congr (g := fun z => [z]) fun w hw => ?_).trans
            (List.flatMap_singleton' l)
          rw [if_neg (hl w hw).1]
          exact if_neg (hl w hw).2
        by_cases hzc : z = pieceMark up c
        · rw [if_pos hzc, if_pos hzc, List.flatMap_append, List.flatMap_cons,
            hfix L₁ fun w hw => hb w (by simp [hw]), hfix L₂ fun w hw => hb w (by simp [hw]),
            if_neg (Ne.symm (legMark_ne_pieceMark up c c)), if_pos rfl, ← List.append_assoc]
          rfl
        · rw [if_neg hzc, if_neg hzc, List.flatMap_singleton, if_neg (h.mark_lt hz).2]
          exact if_neg hzc
      · have hne : ∀ {l l' : Leg}, l ≠ l' → End.leg v l ≠ End.leg v l' := fun hl he =>
          hl (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj he))).2
        have hfix : ∀ l : List Mark, (∀ w ∈ l, w ≠ legMark up c ∧ w ≠ pieceMark up c) →
            (l.flatMap fun z => if z = legMark up c then []
              else if z = pieceMark up c then
                if i₀ then [pieceMark up c, pieceMark up cs.length]
                else [pieceMark up cs.length, pieceMark up c]
              else [z]) = l := by
          intro l hl
          refine (List.flatMap_congr (g := fun z => [z]) fun w hw => ?_).trans
            (List.flatMap_singleton' l)
          rw [if_neg (hl w hw).1]
          exact if_neg (hl w hw).2
        try dsimp only
        by_cases h0 : ε = End.leg v 0
        · subst h0
          simp [hne (show (0 : Leg) ≠ 2 by decide), hne (show (0 : Leg) ≠ 1 by decide), legMark]
        · by_cases h1 : ε = End.leg v 1
          · subst h1
            rw [if_neg h0, if_neg h0, if_pos rfl, if_pos rfl, if_pos rfl,
              if_neg (hne (show (1 : Leg) ≠ 2 by decide)), hfix b fun w hw => hb w (by simp [hw])]
          · by_cases h2 : ε = End.leg v 2
            · subst h2
              simp only [h0, h1, if_false, if_true]
              rw [hfix b' fun w hw => hb w (by simp [hw])]
            · simp [h0, h1, h2]
    · intro ε z hz
      split_ifs at hz with h0 h1 h2
      · rw [List.mem_singleton] at hz
        rw [hz, if_pos rfl]
        simp
      · rw [if_neg (hb z (by simp [hz])).1, if_neg]
        · simp
        · exact (hb z (by simp [hz])).2
      · rw [if_neg (hb z (by simp [hz])).1, if_neg]
        · simp
        · exact (hb z (by simp [hz])).2
      · simp at hz
  have hc0 : WFoamB.Cong ORel ofoamAux A (B i₀) := by
    rw [← hmv]
    refine WFoamB.Cong.of _ _ ⟨hVA, hmv ▸ hVB _, ?_⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨up, v, List.mem_range.2 h.vertex_lt,
      c, List.mem_range.2 hcm, nextTo_dress _ _ (h.leg_mem 0) (t := []) (if_pos rfl), rfl⟩)))))
  by_cases hq : i = i₀
  · exact hq ▸ hc0
  · obtain rfl : up = true := by
      cases hup : up
      · refine absurd ?_ hq
        rw [hi.resolve_left (by simp [hup]), hi₀, hup, Bool.false_or]
      · rfl
    have hi1 : i₀ = true := by rw [hi₀, Bool.true_or]
    obtain rfl : i = false := by
      cases i
      · rfl
      · exact absurd hi1.symm hq
    rw [hi1] at hc0
    refine hc0.trans _ _ (WFoamB.Cong.of _ _ ⟨hVB _, hVB _, ?_⟩)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, List.mem_range.2 ?_,
      m, List.mem_range.2 ?_, ?_, ?_⟩))))))
    · rw [hB, chords_at3, hcs', List.length_append, List.length_set, List.length_singleton]
      omega
    · rw [hB, chords_at3, hcs', List.length_append, List.length_set, List.length_singleton]
      omega
    · exact Or.inl (before_dress_mark _ _ h.pieceMark_mem (u := L₁) (v := L₂)
        ((if_pos rfl).trans (by simp [pair, pieceMark])))
    · rw [hB]
      unfold swapMarks at3
      rw [mapMarks_dress]
      have hfix : ∀ l : List Mark, (∀ w ∈ l, w ≠ Mark.over c ∧ w ≠ Mark.over m) →
          (l.map fun z => if z = Mark.over c then Mark.over m
            else if z = Mark.over m then Mark.over c else z) = l := fun l hl => by
        refine (List.map_congr_left (g := id) fun w hw => ?_).trans (List.map_id l)
        rw [if_neg (hl w hw).1, if_neg (hl w hw).2]
        rfl
      have hfar : ∀ w ∈ L₁ ++ L₂ ++ b ++ b', w ≠ Mark.over c ∧ w ≠ Mark.over m := by
        intro w hw
        refine ⟨(hb w hw).2, fun e' => ?_⟩
        have h1 : w ∈ allMarks cs.length :=
          hcs ▸ List.mem_append_right _ (hnew.mem_iff.1 hw)
        obtain ⟨k, hk, hk'⟩ := mem_allMarks h1
        rcases hk' with hk' | hk'
        · have := over_inj (e'.symm.trans hk')
          omega
        · exact over_ne _ _ (e'.symm.trans hk')
      have hou : ∀ p q : ℕ, Mark.under p ≠ Mark.over q :=
        fun p q he => over_ne q p he.symm
      refine dress_congr _ (fun z hz => ?_) fun ε => ?_
      · try dsimp only
        by_cases hzc : z = pieceMark true c
        · rw [if_pos hzc, if_pos hzc, List.map_append, List.map_append,
            hfix L₁ fun w hw => hfar w (by simp [hw]), hfix L₂ fun w hw => hfar w (by simp [hw])]
          have hmc : Mark.over m ≠ Mark.over c := fun he =>
            absurd (over_inj he) hcm.ne'
          simp [pair, pieceMark, hmc]
        · rw [if_neg hzc, if_neg hzc, List.map_singleton]
          rw [if_neg (show z ≠ Mark.over c from hzc), if_neg]
          intro hzm
          obtain ⟨⟨k, hk, hk'⟩, -⟩ := h.mark_lt hz
          have hnm : n ≤ m := by
            by_contra hlt
            have h1 : pieceMark true m ∈ allMarks n := pieceMark_mem_allMarks _ (not_le.1 hlt)
            obtain ⟨j, hj, hj'⟩ := mem_allMarks
              (show pieceMark true m ∈ allMarks cs.length from hcs ▸ List.mem_append_left _ h1)
            rcases hj' with hj' | hj'
            · exact hj.ne (over_inj hj').symm
            · exact over_ne _ _ hj'
          rcases hk' with hk' | hk'
          · have := over_inj (hzm.symm.trans hk')
            omega
          · exact hou _ _ (hk'.symm.trans hzm)
      · try dsimp only
        split_ifs with h0 h1 h2
        · rfl
        · simp only [legMark, if_true, List.map_cons, hou, if_false,
            hfix b fun w hw => hfar w (by simp [hw])]
        · simp only [legMark, if_true, List.map_cons, hou, if_false,
            hfix b' fun w hw => hfar w (by simp [hw])]
        · rfl

/-! ### R2 on the last two crossings -/

/-- Forgetting the last two chords, which have no marks left. -/
theorem compact_setChords_append {d : Diagram Bool} (hd : d.Valid) (x y : Bool) :
    compact (d.setChords (d.chords ++ [x, y])) = d := by
  set N := d.chords.length with hN
  have hlt : ∀ {k : ℕ}, (Mark.over k ∈ d.marks ∨ Mark.under k ∈ d.marks) → k < N := by
    intro k hk
    rcases hk with hk | hk <;> rcases hd.mark_lt hk with hw | ⟨j, hj, hj' | hj'⟩
    · exact absurd hw (by intro h; cases h)
    · exact (over_inj hj') ▸ hj
    · exact absurd hj' (over_ne _ _)
    · exact absurd hw (by intro h; cases h)
    · exact absurd hj'.symm (over_ne _ _)
    · exact (under_inj hj') ▸ hj
  have hmem : ∀ k < N, Mark.over k ∈ d.marks := fun k hk =>
    List.mem_of_mem_filter (hd.2.mem_iff.2 (List.mem_flatMap.2
      ⟨k, List.mem_range.2 hk, List.mem_cons_self⟩))
  have hu : ((List.range (d.chords ++ [x, y]).length).filter fun k =>
      decide (Mark.over k ∉ d.marks ∧ Mark.under k ∉ d.marks)) = [N, N + 1] := by
    rw [List.length_append, ← hN]
    change (List.range (N + 1 + 1)).filter _ = _
    rw [List.range_succ, List.range_succ, List.filter_append, List.filter_append]
    have h0 : ((List.range N).filter fun k =>
        decide (Mark.over k ∉ d.marks ∧ Mark.under k ∉ d.marks)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k hk
      simp [hmem k (List.mem_range.1 hk)]
    have h1 : ∀ k, N ≤ k →
        decide (Mark.over k ∉ d.marks ∧ Mark.under k ∉ d.marks) = true := fun k hk =>
      decide_eq_true ⟨fun hh => absurd (hlt (Or.inl hh)) (not_lt.2 hk),
        fun hh => absurd (hlt (Or.inr hh)) (not_lt.2 hk)⟩
    rw [h0, List.filter_singleton, List.filter_singleton, h1 _ le_rfl, h1 _ (Nat.le_succ N)]
    rfl
  have hm : (d.setChords (d.chords ++ [x, y])).marks = d.marks := rfl
  have hc : (d.setChords (d.chords ++ [x, y])).chords = d.chords ++ [x, y] := rfl
  unfold compact
  rw [hm, hc, hu]
  have hid : ∀ z ∈ d.marks, z.map (shiftDown [N, N + 1]) = z := by
    intro z hz
    have hs : ∀ k < N, shiftDown [N, N + 1] k = k := fun k hk => by
      simp [shiftDown, not_lt.2 hk.le, not_lt.2 (hk.le.trans (Nat.le_succ N))]
    rcases hd.mark_lt hz with rfl | ⟨k, hk, rfl | rfl⟩
    · rfl
    · exact congrArg Mark.over (hs k hk)
    · exact congrArg Mark.under (hs k hk)
  have hw : ∀ w ∈ d.words, w.map (Mark.map (shiftDown [N, N + 1])) = w := fun w hw =>
    (List.map_congr_left (g := id) fun z hz => hid z (List.mem_flatten.2 ⟨w, hw, hz⟩)).trans
      (List.map_id w)
  have hz : (((d.chords ++ [x, y]).zipIdx.filter fun a => decide (a.2 ∉ [N, N + 1])).map
      Prod.fst) = d.chords := by
    rw [List.zipIdx_append, List.filter_append, List.map_append]
    have h1 : (d.chords.zipIdx.filter fun a => decide (a.2 ∉ [N, N + 1])) = d.chords.zipIdx := by
      rw [List.filter_eq_self]
      intro a ha
      have h2 : a.2 < N := by
        have := List.snd_lt_of_mem_zipIdx ha
        omega
      simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      omega
    have h3 : ([x, y].zipIdx (0 + d.chords.length)).filter
        (fun a => decide (a.2 ∉ [N, N + 1])) = [] := by
      simp [List.zipIdx_cons, hN]
    rw [h1, h3, List.map_nil, List.append_nil, List.zipIdx_map_fst]
  simp only [hz]
  obtain ⟨E, V, C, S, L, X⟩ := d
  simp only [mapMarks, setStrands, setLoops, setChords, mk, strands, loops, ends, vertices, caps,
    chords]
  refine congrArg₂ (fun a b => (E, V, C, a, b, X)) ?_ ?_
  · refine (List.map_congr_left (g := id) fun s hs => ?_).trans (List.map_id S)
    rw [hw _ (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
    rfl
  · exact (List.map_congr_left (g := id) fun w hs => hw _ (List.mem_append_right _ hs)).trans
      (List.map_id L)

/-- Two crossings of opposite signs, numbered last, next to each other on the leg `j'` and on
the crossing piece, are removed. -/
theorem Around.cong_moveR2 (h : Around up v c n e) (q : Bool) (j : Bool) {cs : List Bool}
    (hn : cs.length = n) {x y : Bool} (hxy : x ≠ y) :
    WFoamB.Cong ORel ofoamAux
      (at3 up v c (if q then [pieceMark up c, pieceMark up (n + 1), pieceMark up n]
          else [pieceMark up n, pieceMark up (n + 1), pieceMark up c]) []
        (if j then [legMark up c] else [legMark up (n + 1), legMark up n])
        (if j then [legMark up (n + 1), legMark up n] else [legMark up c]) (cs ++ [x, y]) e)
      (at3 up v c [pieceMark up c] [] (if j then [legMark up c] else [])
        (if j then [] else [legMark up c]) cs e) := by
  set A := at3 up v c (if q then [pieceMark up c, pieceMark up (n + 1), pieceMark up n]
          else [pieceMark up n, pieceMark up (n + 1), pieceMark up c]) []
        (if j then [legMark up c] else [legMark up (n + 1), legMark up n])
        (if j then [legMark up (n + 1), legMark up n] else [legMark up c]) (cs ++ [x, y]) e
    with hA
  set B := at3 up v c [pieceMark up c] [] (if j then [legMark up c] else [])
        (if j then [] else [legMark up c]) cs e with hB
  have hVB : B.Valid := by
    refine h.valid_at3 (new := []) ?_ (by rw [hn, List.append_nil])
    cases j <;>
      simp only [Bool.false_eq_true, if_true, if_false, List.append_nil,
        List.singleton_append] <;> exact List.Perm.swap _ _ _
  have hVA : A.Valid := by
    refine h.valid_at3
      (new := [Mark.over n, Mark.under n, Mark.over (n + 1), Mark.under (n + 1)]) ?_ ?_
    · rw [List.perm_iff_count]
      intro z
      cases up <;> cases q <;> cases j <;>
        simp only [pieceMark, legMark, List.count_append, List.count_cons, List.count_nil,
          Bool.false_eq_true, if_true, if_false] <;> omega
    · simp [hn, allMarks_succ]
  have hlen : A.chords.length = n + 2 := by simp [hA, chords_at3, hn]
  refine WFoamB.Cong.of _ _ ⟨hVA, hVB, Or.inr (Or.inr (Or.inr (Or.inl
    ⟨n, List.mem_range.2 (by omega), n + 1, List.mem_range.2 (by omega), ?_, ?_, ?_, ?_⟩)))⟩
  · have e1 : sgn A n = x := by
      rw [sgn, hA, chords_at3, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (le_of_eq hn), hn, Nat.sub_self]
      rfl
    have e2 : sgn A (n + 1) = y := by
      rw [sgn, hA, chords_at3, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hn, Nat.add_sub_cancel_left]
      rfl
    rw [e1, e2]
    exact hxy
  · -- the over passages
    cases up
    · cases j
      · exact (adjacent_dress_end _ _ (h.leg_mem 1) (x := legMark false (n + 1))
          (y := legMark false n) (t := []) (by simp [leg_ne])).symm
      · exact (adjacent_dress_end _ _ (h.leg_mem 2) (x := legMark false (n + 1))
          (y := legMark false n) (t := []) (by simp [leg_ne])).symm
    · cases q
      · exact Or.inl (before_dress_mark _ _ h.pieceMark_mem (x := pieceMark true n)
          (y := pieceMark true (n + 1)) (u := []) (v := [pieceMark true c]) (by simp))
      · exact Or.inr (before_dress_mark _ _ h.pieceMark_mem (x := pieceMark true (n + 1))
          (y := pieceMark true n) (u := [pieceMark true c]) (v := []) (by simp))
  · -- the under passages
    cases up
    · cases q
      · exact Or.inl (before_dress_mark _ _ h.pieceMark_mem (x := pieceMark false n)
          (y := pieceMark false (n + 1)) (u := []) (v := [pieceMark false c]) (by simp))
      · exact Or.inr (before_dress_mark _ _ h.pieceMark_mem (x := pieceMark false (n + 1))
          (y := pieceMark false n) (u := [pieceMark false c]) (v := []) (by simp))
    · cases j
      · exact (adjacent_dress_end _ _ (h.leg_mem 1) (x := legMark true (n + 1))
          (y := legMark true n) (t := []) (by simp [leg_ne])).symm
      · exact (adjacent_dress_end _ _ (h.leg_mem 2) (x := legMark true (n + 1))
          (y := legMark true n) (t := []) (by simp [leg_ne])).symm
  · symm
    unfold removeChords
    have key : A.bindMarks (fun z =>
          if z.chord = some n then [] else if z.chord = some (n + 1) then [] else [z]) =
        B.setChords (A.chords) := by
      rw [hA, hB, at3, at3, bindMarks_dress _ (fun ε z hz => by split_ifs <;> simp),
        setChords_dress, chords_dress]
      have hcn : c ≠ n ∧ c ≠ n + 1 := by have := h.chord_lt; omega
      have hp : ∀ k, (pieceMark up k).chord = some k := fun k => by cases up <;> rfl
      have hl : ∀ k, (legMark up k).chord = some k := fun k => by cases up <;> rfl
      refine dress_congr _ (fun z hz => ?_) fun ε => ?_
      · try dsimp only
        by_cases hzc : z = pieceMark up c
        · rw [if_pos hzc, if_pos hzc]
          cases q <;> simp [hp, hcn.1, hcn.2]
        · rw [if_neg hzc, if_neg hzc, List.flatMap_singleton, if_neg, if_neg] <;>
            obtain ⟨⟨i, hi, rfl | rfl⟩, -⟩ := h.mark_lt hz <;>
            simp only [Mark.chord, Option.some.injEq] <;> omega
      · try dsimp only
        split_ifs with h0 h1 h2 <;> simp [hl, hcn.1, hcn.2]
    have hw : ∀ w : List Mark, (w.flatMap fun z =>
          if z.chord = some n then [] else if z.chord = some (n + 1) then [] else [z]) =
        w.filter fun z => decide (z.chord ≠ some n ∧ z.chord ≠ some (n + 1)) := by
      intro w
      induction w with
      | nil => rfl
      | cons a t ih =>
        rw [List.flatMap_cons, ih, List.filter_cons]
        split_ifs <;> simp_all
    refine (congrArg compact ?_).trans (compact_setChords_append hVB x y)
    rw [show B.chords ++ [x, y] = A.chords from rfl, ← key]
    simp only [bindMarks, hw, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]

/-! ### The fourth move of knotted graphs -/

/-- The leg that the leg `l` becomes. -/
def flipLeg (t : Bool) (l : Leg) : Leg := if t then -l else l

/-- A leg keeps what it carries when the vertex carrying it is relabelled. -/
theorem relabel_insertAt {σ : Type} (T : ℕ → Bool) (ε : End) (x : Mark) (d : Diagram σ) :
    relabel T (d.insertAt ε x) = (relabel T d).insertAt (flipEnd T ε) x :=
  congrArg (fun y => y.setVertices ((List.range d.vertices.length).map T))
    (insertAt_mapEnds (flipEnd_injective T) ε x d).symm

/-- Substitution in the words commutes with relabelling. -/
theorem relabel_bindMarks {σ : Type} (T : ℕ → Bool) (h : Mark → List Mark) (d : Diagram σ) :
    relabel T (d.bindMarks h) = (relabel T d).bindMarks h :=
  congrArg (fun y => y.setVertices ((List.range d.vertices.length).map T))
    (bindMarks_mapEnds (flipEnd T) h d).symm

theorem relabel_setChords {σ τ : Type} (T : ℕ → Bool) (cs : List τ) (d : Diagram σ) :
    relabel T (d.setChords cs) = (relabel T d).setChords cs :=
  rfl

/-- The directions of the edges at the relabelled ends. -/
theorem isSome_strandFrom_relabel {σ : Type} (T : ℕ → Bool) (d : Diagram σ) (ε : End) :
    ((relabel T d).strandFrom (flipEnd T ε)).isSome = (d.strandFrom ε).isSome :=
  (congrArg Option.isSome (strandFrom_mapEnds (flipEnd_injective T) ε d)).trans
    (Option.isSome_map ..)

/-- The type of a vertex of a relabelled diagram. -/
theorem getD_vertices_relabel {σ : Type} (T : ℕ → Bool) {d : Diagram σ} {v : ℕ}
    (hv : v < d.vertices.length) : (relabel T d).vertices.getD v true = T v := by
  change ((List.range d.vertices.length).map T).getD v true = T v
  simp [List.getD_eq_getElem?_getD, hv]

/-- Take the passage of the crossing `c` on a leg out of every word. -/
def dropLegMark {σ : Type} (up : Bool) (c : ℕ) (f : Diagram σ) : Diagram σ :=
  f.bindMarks fun z => if z = legMark up c then [] else [z]

/-- A word without a mark is unchanged when the mark is taken out. -/
theorem flatMap_drop_eq_self {x : Mark} {w : List Mark} (h : x ∉ w) :
    (w.flatMap fun z => if z = x then [] else [z]) = w := by
  refine (List.flatMap_congr (g := fun z => [z]) fun z hz => ?_).trans (List.flatMap_singleton' w)
  exact if_neg (show z ≠ x from fun he => h (he ▸ hz))

/-- A diagram is the dressing of what remains when a mark nearest to an end is taken out. -/
theorem eq_dress_dropLegMark {f : Diagram Bool} (hf : f.Valid) {up : Bool} {c : ℕ} {ε : End}
    (hcount : f.marks.count (legMark up c) = 1) (hnext : NextTo (legMark up c) ε f) :
    f = (dropLegMark up c f).dress (fun z => [z])
      (fun e => if e = ε then [legMark up c] else []) f.chords := by
  obtain ⟨s, hs, hsε⟩ := hnext
  set x := legMark up c with hx
  have hsx : x ∈ s.2.1 := by
    rcases hsε with ⟨-, h⟩ | ⟨-, h⟩
    · exact List.mem_of_mem_head? h
    · exact List.mem_of_mem_getLast? h
  have hp : f.strands.Perm (s :: f.strands.erase s) := List.perm_cons_erase hs
  have hc : s.2.1.count x + ((f.strands.erase s).map fun t => t.2.1).flatten.count x +
      f.loops.flatten.count x = 1 := by
    rw [← hcount, marks, words, List.flatten_append, List.count_append,
      ((hp.map fun t => t.2.1).flatten).count_eq, List.map_cons, List.flatten_cons,
      List.count_append]
  have hs1 : s.2.1.count x = 1 := by
    have := List.count_pos_iff.2 hsx
    omega
  have hloop : ∀ w ∈ f.loops, x ∉ w := fun w hw hxw => by
    have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨w, hw, hxw⟩)
    omega
  have hrest : ∀ t ∈ f.strands.erase s, x ∉ t.2.1 := fun t ht hxt => by
    have hm : x ∈ ((f.strands.erase s).map fun t => t.2.1).flatten :=
      List.mem_flatten.2 ⟨t.2.1, List.mem_map.2 ⟨t, ht, rfl⟩, hxt⟩
    have := List.count_pos_iff.2 hm
    omega
  have hnd : f.strandEnds.Nodup := hf.1.nodup_iff.2 f.nodup_skeletonEnds
  have hne : ∀ t ∈ f.strands, t ≠ s → t.1 ≠ ε ∧ t.2.2 ≠ ε := by
    intro t ht hts
    have h1 : (([s.1, s.2.2] : List End) ++
        (f.strands.erase s).flatMap fun t => [t.1, t.2.2]).Nodup :=
      (hp.flatMap_right fun t : Strand => [t.1, t.2.2]).nodup_iff.1 hnd
    have h2 := (List.nodup_append.1 h1).2.2 ε
      (by rcases hsε with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h])
    have ht' : t ∈ f.strands.erase s := (List.mem_erase_of_ne hts).2 ht
    exact ⟨fun e => h2 _ (List.mem_flatMap.2 ⟨t, ht', List.mem_cons_self⟩) e.symm,
      fun e => h2 _ (List.mem_flatMap.2 ⟨t, ht', List.mem_cons_of_mem _ List.mem_cons_self⟩)
        e.symm⟩
  obtain ⟨E, V, C, S, L, X⟩ := f
  simp only [dropLegMark, bindMarks, dress, setStrands, setLoops, mk, strands, loops, ends,
    vertices, caps, chords, List.map_map, Function.comp_def, List.flatMap_singleton'] at *
  refine congrArg₂ (fun a b => (E, V, C, a, b, X)) ?_ ?_
  · refine (List.map_id S).symm.trans (List.map_congr_left fun t ht => ?_)
    obtain ⟨a, w, b⟩ := t
    by_cases hts : (a, w, b) = s
    · subst hts
      have hab : a ≠ b := by
        have := (List.nodup_flatMap.1 hnd).1 _ ht
        simpa using this
      rcases hsε with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
      · obtain ⟨r, rfl⟩ : ∃ r, w = x :: r := by
          cases w with
          | nil => cases hh
          | cons y r => exact ⟨r, by rw [Option.some.inj hh]⟩
        have hr : x ∉ r := fun hr => by
          have := List.count_pos_iff.2 hr
          simp only [List.count_cons, beq_self_eq_true, if_true] at hs1
          omega
        simp [hab.symm, hx]
        exact (flatMap_drop_eq_self hr).symm
      · obtain ⟨r, rfl⟩ : ∃ r, w = r ++ [x] := List.getLast?_eq_some_iff.1 hh
        have hr : x ∉ r := fun hr => by
          have := List.count_pos_iff.2 hr
          simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
            if_true] at hs1
          omega
        simp [hab, hx]
        exact (flatMap_drop_eq_self hr).symm
    · obtain ⟨h1, h2⟩ := hne _ ht hts
      simp [h1, h2]
      exact (flatMap_drop_eq_self (hrest _ ((List.mem_erase_of_ne hts).2 ht))).symm
  · exact (List.map_id L).symm.trans (List.map_congr_left fun w hw =>
      (flatMap_drop_eq_self (hloop w hw)).symm)

/-- The list of attributes when a crossing and the one after all others exchange their numbers. -/
theorem getD_set_append {cs : List Bool} {c : ℕ} (hc : c < cs.length) (x y : Bool) {i : ℕ}
    (hi : i < (cs.set c x ++ [y]).length) :
    (cs.set c y ++ [x]).getD i true =
      (cs.set c x ++ [y]).getD
        (if i = c then cs.length else if i = cs.length then c else i) true := by
  simp only [List.length_append, List.length_set, List.length_singleton] at hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_set,
    List.getElem?_set]
  split_ifs <;> try omega
  all_goals (subst_vars; try simp)

/-- The same with one more attribute in between. -/
theorem getD_set_append₂ {cs : List Bool} {c : ℕ} (hc : c < cs.length) (x y z : Bool) {i : ℕ}
    (hi : i < (cs.set c x ++ [z, y]).length) :
    (cs.set c y ++ [z, x]).getD i true =
      (cs.set c x ++ [z, y]).getD
        (if i = c then cs.length + 1 else if i = cs.length + 1 then c else i) true := by
  simp only [List.length_append, List.length_set, List.length_cons, List.length_nil] at hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_set,
    List.getElem?_set]
  split_ifs <;> try omega
  all_goals (subst_vars; try simp)
  all_goals (rw [show i - cs.length = 0 by omega]; rfl)

/-- A piece next to a vertex on the inner (`j`) or outer edge is carried across the vertex: an
R4 at the stem and an R2 on the other edge. -/
theorem Around.cong_cross_leg (h : Around up v c n e) (j q : Bool) {cs : List Bool}
    (hn : cs.length = n) {A : Leg → Bool}
    (hA : ∀ k, (e.strandFrom (End.leg v k)).isSome = A k) {s sa sb : Bool}
    (hs : cs.getD c true = s) (hsa : sa = if A (if j then 1 else 2) != A 0 then s else !s)
    (hsb : sb = if A (if j then 1 else 2) != A (if j then 2 else 1) then s else !s)
    (hi : up = true ∨ (j == q) = ((sa == A 0) == e.vertices.getD v true)) :
    WFoamB.Cong ORel ofoamAux
      (at3 up v c [pieceMark up c] [] (if j then [legMark up c] else [])
        (if j then [] else [legMark up c]) cs e)
      (at3 up v c (pair up q c n) [legMark up c] (if j then [] else [legMark up n])
        (if j then [legMark up n] else []) (cs.set c sa ++ [sb]) e) := by
  have hc := h.chord_lt
  have hlen : (cs.set c sa ++ [sb]).length = n + 1 := by simp [hn]
  have hsa' : (cs.set c sa ++ [sb]).getD c true = sa := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    simp [hn, hc]
  have hset : ∀ si, (cs.set c sa ++ [sb]).set c si = cs.set c si ++ [sb] := fun si => by
    rw [List.set_append, if_pos (by simp; omega), List.set_set]
  have hcs : cs.set c s = cs := by
    rw [← hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hn ▸ hc), Option.getD_some]
    exact List.set_getElem_self _
  have hmk : ∀ k, k = n → legMark up k ≠ legMark up c ∧ legMark up k ≠ pieceMark up c ∧
      pieceMark up k ≠ legMark up c ∧ pieceMark up k ≠ pieceMark up c := fun k hk =>
    ⟨fun e' => by have := legMark_inj.1 e'; omega, legMark_ne_pieceMark _ _ _,
      fun e' => legMark_ne_pieceMark _ _ _ e'.symm,
      fun e' => by have := pieceMark_inj.1 e'; omega⟩
  have hall : allMarks (cs.set c sa ++ [sb]).length =
      allMarks n ++ [Mark.over n, Mark.under n] := by rw [hlen, allMarks_succ]
  obtain ⟨k1, k2, k3, k4⟩ := hmk n rfl
  have hR := h.cong_moveR4 (L₁ := if q then [] else [pieceMark up n])
    (L₂ := if q then [pieceMark up n] else []) (b := if j then [] else [legMark up n])
    (b' := if j then [legMark up n] else []) (new := [Mark.over n, Mark.under n])
    (cs := cs.set c sa ++ [sb]) (j == q) sa hsa' (by rwa [hA]) ?_ hall ?_
  · rw [hlen, hA, hA, hA, hset] at hR
    refine WFoamB.Cong.symm _ _ (WFoamB.Cong.trans _ _ ?_ (WFoamB.Cong.trans _ _ hR ?_))
    · refine (congrArg (fun x => WFoamB.Cong ORel ofoamAux x _) ?_).mpr (WFoamB.Cong.refl _ _ _)
      cases q <;> rfl
    cases j
    · -- the old passage is on the inner edge
      have e1 : (if A 0 != A 2 then sa else !sa) = s := by
        rw [hsa]; simp only [Bool.false_eq_true, if_false]
        cases A 0 <;> cases A 2 <;> cases s <;> rfl
      have e2 : sb ≠ (if A 0 != A 1 then sa else !sa) := by
        rw [hsa, hsb]; simp only [Bool.false_eq_true, if_false]
        cases A 0 <;> cases A 1 <;> cases A 2 <;> cases s <;> decide
      simp only [Bool.false_eq_true, if_false, List.append_assoc, List.singleton_append, e1]
        at hR ⊢
      generalize (if A 0 != A 1 then sa else !sa) = si at e2
      have hv := h.swapChords_at3 (L := (if q then [] else [pieceMark up n]) ++
          (pair up (false == q) c (n + 1) ++ if q then [pieceMark up n] else []))
        (L' := if q then [pieceMark up c, pieceMark up (n + 1), pieceMark up n]
          else [pieceMark up n, pieceMark up (n + 1), pieceMark up c])
        (a := []) (a₁ := []) (b := [legMark up c, legMark up n])
        (b₁ := [legMark up (n + 1), legMark up n]) (b' := [legMark up (n + 1)])
        (b₁' := [legMark up c]) (cs := cs.set c si ++ [sb, s]) (cs' := cs.set c s ++ [sb, si])
        (k := n + 1) (Nat.le_succ n) (by simp [hn])
        (by cases q <;> simp [pair, map_pieceMark, show n ≠ c by omega, show n + 1 ≠ c by omega])
        rfl (by simp [map_legMark, show n ≠ c by omega])
        (by simp [map_legMark, show n + 1 ≠ c by omega])
        (by simp) (fun i hi' => by
          have := getD_set_append₂ (hn ▸ hc) si s sb hi'
          rwa [hn] at this)
      rw [hcs] at hv
      have hnew : allMarks (n + 2) = allMarks n ++
          [Mark.over n, Mark.under n, Mark.over (n + 1), Mark.under (n + 1)] := by
        simp [allMarks_succ]
      refine WFoamB.Cong.trans _ _ (cong_swapChords ?_ ?_ ?_ ?_ hv)
        (h.cong_moveR2 q false hn e2)
      · refine h.valid_at3 (new :=
          [Mark.over n, Mark.under n, Mark.over (n + 1), Mark.under (n + 1)]) ?_
          (by rw [List.length_append, List.length_set, hn]; exact hnew)
        rw [List.perm_iff_count]
        intro z
        cases up <;> cases q <;>
          simp [pair, pieceMark, legMark, List.count_cons] <;> omega
      · refine h.valid_at3 (new :=
          [Mark.over n, Mark.under n, Mark.over (n + 1), Mark.under (n + 1)]) ?_
          (by rw [List.length_append, hn]; exact hnew)
        rw [List.perm_iff_count]
        intro z
        cases up <;> cases q <;>
          simp [pieceMark, legMark, List.count_cons] <;> omega
      · rw [chords_at3, List.length_append, List.length_set, hn]; omega
      · rw [chords_at3, List.length_append, List.length_set, hn]; simp
    · -- the old passage is on the outer edge
      have e1 : (if A 0 != A 1 then sa else !sa) = s := by
        rw [hsa]; simp only [if_true]
        cases A 0 <;> cases A 1 <;> cases s <;> rfl
      have e2 : sb ≠ (if A 0 != A 2 then sa else !sa) := by
        rw [hsa, hsb]; simp only [if_true]
        cases A 0 <;> cases A 1 <;> cases A 2 <;> cases s <;> decide
      simp only [if_true, List.append_assoc, List.singleton_append, e1, hcs] at hR ⊢
      refine (congrArg (fun x => WFoamB.Cong ORel ofoamAux x _) ?_).mpr
        (h.cong_moveR2 q true hn e2)
      cases q <;> rfl
  · rw [List.perm_iff_count]
    intro z
    cases up <;> cases q <;> cases j <;> simp [pieceMark, legMark, List.count_cons] <;> omega
  · intro z hz
    cases q <;> cases j <;>
      simp only [Bool.false_eq_true, if_true, if_false, List.nil_append, List.append_nil,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hz <;>
      rcases hz with rfl | rfl <;> exact ⟨by assumption, by assumption⟩

/-- Exchanging the numbers of `c` and of the new crossing. -/
theorem Around.cong_swap_pair (h : Around up v c n e) (q : Bool) {cs : List Bool}
    (hn : cs.length = n) (x y : Bool) {a b b' a₁ b₁ b₁' : List Mark}
    (ha : a.map (Mark.map fun i => if i = c then n else if i = n then c else i) = a₁)
    (hb : b.map (Mark.map fun i => if i = c then n else if i = n then c else i) = b₁)
    (hb' : b'.map (Mark.map fun i => if i = c then n else if i = n then c else i) = b₁')
    (hperm : (a ++ b ++ b').Perm [legMark up c, legMark up n])
    (hperm' : (a₁ ++ b₁ ++ b₁').Perm [legMark up c, legMark up n]) :
    WFoamB.Cong ORel ofoamAux (at3 up v c (pair up q c n) a b b' (cs.set c x ++ [y]) e)
      (at3 up v c (pair up (!q) c n) a₁ b₁ b₁' (cs.set c y ++ [x]) e) := by
  have hc := h.chord_lt
  have hall : ∀ x y : Bool, allMarks (cs.set c x ++ [y]).length =
      allMarks n ++ [Mark.over n, Mark.under n] := fun x y => by
    rw [List.length_append, List.length_set, List.length_singleton, hn, allMarks_succ]
  refine cong_swapChords ?_ ?_ (a := c) (b := n) ?_ ?_ (h.swapChords_at3 le_rfl (by simp [hn])
    (by rw [map_pair, ← pair_comm up q]; simp [show n ≠ c by omega]) ha hb hb' (by simp)
    fun i hi => by
      have := getD_set_append (hn ▸ hc) x y hi
      rwa [hn] at this)
  · refine h.valid_at3 (new := [Mark.over n, Mark.under n]) ?_ (hall _ _)
    rw [List.perm_iff_count] at hperm ⊢
    intro z
    have := hperm z
    cases up <;> cases q <;>
      simp [pair, pieceMark, legMark, List.count_cons, List.count_append] at this ⊢ <;> omega
  · refine h.valid_at3 (new := [Mark.over n, Mark.under n]) ?_ (hall _ _)
    rw [List.perm_iff_count] at hperm' ⊢
    intro z
    have := hperm' z
    cases up <;> cases q <;>
      simp [pair, pieceMark, legMark, List.count_cons, List.count_append] at this ⊢ <;> omega
  · simp [chords_at3, hn]; omega
  · simp [chords_at3, hn]

/-- The fourth move of knotted graphs becomes congruent foam diagrams. -/
theorem cong_relabel_slide (T : ℕ → Bool) {d : Diagram Bool} (hd : d.Valid)
    (hw : Mark.wen ∉ d.marks) {up : Bool} {v : ℕ} (hv : v < d.vertices.length) (l : Leg) {c : ℕ}
    (hc : c < d.chords.length) (hnext : NextTo (legMark up c) (End.leg v l) d) :
    WFoamB.Cong ORel ofoamAux (relabel T d) (relabel T (slide up v l c d)) := by
  set f := relabel T d with hfdef
  have hfv : f.Valid := valid_relabel T hd
  have hfm : f.marks = d.marks := congrArg List.flatten (words_mapEnds (flipEnd T) d)
  set n := d.chords.length with hndef
  have hfm' : f.marks.Perm (allMarks n) := by
    refine (List.Perm.of_eq ?_).trans hfv.2
    refine (List.filter_eq_self.2 fun z hz => ?_).symm
    rw [hfm] at hz
    simpa using fun e' : z = Mark.wen => hw (e' ▸ hz)
  have hmem : legMark up c ∈ allMarks n :=
    List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, by cases up <;> simp [legMark]⟩
  have hcount : f.marks.count (legMark up c) = 1 := by
    rw [hfm'.count_eq]
    exact List.count_eq_one_of_mem (nodup_allMarks n) hmem
  have hnextf : NextTo (legMark up c) (End.leg v (flipLeg (T v) l)) f :=
    (nextTo_mapEnds (flipEnd_injective T) _ _ d).2 hnext
  set e := dropLegMark up c f with hedef
  have hfe := eq_dress_dropLegMark hfv hcount hnextf
  have h : Around up v c n e := by
    refine ⟨?_, hc, ?_, ?_⟩
    · change v < ((List.range d.vertices.length).map T).length
      simpa using hv
    · have e1 : e.strandEnds = f.strandEnds := by
        simp [hedef, dropLegMark, strandEnds, bindMarks, setStrands, setLoops, mk, strands,
          List.flatMap_map]
      rw [e1]
      exact hfv.1
    · have hnd : f.marks.Nodup := hfm'.nodup_iff.2 (nodup_allMarks n)
      have he : e.marks = f.marks.erase (legMark up c) := by
        rw [hedef, dropLegMark, Diagram.marks_bindMarks, hnd.erase_eq_filter]
        induction f.marks with
        | nil => rfl
        | cons a t ih => rw [List.flatMap_cons, ih, List.filter_cons]; by_cases ha : a = legMark up c <;> simp [ha]
      rw [he]
      exact (List.perm_cons_erase (hfm'.mem_iff.2 hmem)).symm.trans hfm'
  have hstarts : ∀ ε, (e.strandFrom ε).isSome = (f.strandFrom ε).isSome := fun ε => by
    conv_rhs => rw [hfe, isSome_strandFrom_dress]
  have hA : ∀ k, (d.strandFrom (End.leg v k)).isSome =
      (e.strandFrom (End.leg v (flipLeg (T v) k))).isSome := fun k => by
    rw [hstarts]
    exact (isSome_strandFrom_relabel T d (End.leg v k)).symm
  have hT : e.vertices.getD v true = T v := getD_vertices_relabel T hv
  have hsrc : f = at3 up v c [pieceMark up c]
      (if flipLeg (T v) l = 0 then [legMark up c] else [])
      (if flipLeg (T v) l = 1 then [legMark up c] else [])
      (if flipLeg (T v) l = 2 then [legMark up c] else []) d.chords e := by
    refine hfe.trans (dress_congr _ (fun z hz => ?_) fun ε => ?_)
    · split_ifs with hz'
      · rw [hz']
      · rfl
    · generalize flipLeg (T v) l = j
      by_cases h0 : ε = End.leg v 0
      · subst h0; fin_cases j <;> simp [leg_ne]
      · by_cases h1 : ε = End.leg v 1
        · subst h1; fin_cases j <;> simp [leg_ne]
        · by_cases h2 : ε = End.leg v 2
          · subst h2; fin_cases j <;> simp [leg_ne]
          · fin_cases j <;> simp [h0, h1, h2]
  set q := ((sgn d c == (d.strandFrom (End.leg v l)).isSome) == up) with hq
  set σ₁ := (if (d.strandFrom (End.leg v l)).isSome != (d.strandFrom (End.leg v (l + 1))).isSome
    then sgn d c else !sgn d c) with hσ₁
  set σ₂ := (if (d.strandFrom (End.leg v l)).isSome != (d.strandFrom (End.leg v (l + 2))).isSome
    then sgn d c else !sgn d c) with hσ₂
  have htgt : relabel T (slide up v l c d) = at3 up v c (pair up q c n)
      ((if flipLeg (T v) (l + 2) = 0 then [legMark up n] else []) ++
        if flipLeg (T v) (l + 1) = 0 then [legMark up c] else [])
      ((if flipLeg (T v) (l + 2) = 1 then [legMark up n] else []) ++
        if flipLeg (T v) (l + 1) = 1 then [legMark up c] else [])
      ((if flipLeg (T v) (l + 2) = 2 then [legMark up n] else []) ++
        if flipLeg (T v) (l + 1) = 2 then [legMark up c] else [])
      (d.chords.set c σ₁ ++ [σ₂]) e := by
    unfold slide
    simp only [← legMark_def, ← pieceMark_def, ← hq, ← hσ₁, ← hσ₂]
    rw [relabel_setChords, relabel_insertAt, relabel_insertAt, relabel_bindMarks, ← hfdef, hfe,
      bindMarks_dress _ (fun ε z hz => by
        split_ifs at hz
        · rw [List.mem_singleton] at hz
          subst hz
          simp
        · simp at hz),
      insertAt_dress _ _ _ h.strand_ne, insertAt_dress _ _ _ h.strand_ne, setChords_dress]
    refine dress_congr _ (fun z hz => ?_) fun ε => ?_
    · rw [List.flatMap_singleton, if_neg (h.mark_lt hz).2]
      rfl
    · have el : ∀ k, flipEnd T (End.leg v k) = End.leg v (flipLeg (T v) k) := fun k => rfl
      simp only [el]
      have hz0 : ∀ {ε' : End} {M : List Mark}, ((if ε = ε' then [legMark up c] else []).flatMap
          fun z => if z = legMark up c then ([] : List Mark)
          else if z = pieceMark up c then M else [z]) = [] := fun {ε' M} => by
        split_ifs <;> simp
      simp only [hz0, ← hndef]
      have h12 : flipLeg (T v) (l + 2) ≠ flipLeg (T v) (l + 1) := by
        fin_cases l <;> cases T v <;> decide
      generalize flipLeg (T v) (l + 2) = j₂ at *
      generalize flipLeg (T v) (l + 1) = j₁ at *
      by_cases h0 : ε = End.leg v 0
      · subst h0; fin_cases j₁ <;> fin_cases j₂ <;> simp [leg_ne] at *
      · by_cases h1 : ε = End.leg v 1
        · subst h1; fin_cases j₁ <;> fin_cases j₂ <;> simp [leg_ne] at *
        · by_cases h2 : ε = End.leg v 2
          · subst h2; fin_cases j₁ <;> fin_cases j₂ <;> simp [leg_ne] at *
          · fin_cases j₁ <;> fin_cases j₂ <;> simp [h0, h1, h2]
  rw [hsrc, htgt]
  clear hsrc htgt hfe hnextf hnext
  rw [hA] at hq hσ₁ hσ₂
  rw [hA] at hσ₁ hσ₂
  have hn : d.chords.length = n := hndef.symm
  have hcn : n ≠ c := by omega
  generalize hs : sgn d c = s at hq hσ₁ hσ₂
  have hs' : d.chords.getD c true = s := hs
  clear_value q σ₁ σ₂
  fin_cases l <;> cases htv : T v <;>
    simp only [flipLeg, htv, Bool.false_eq_true, if_false, if_true, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq, show (-1 : Fin 3) = 2 from rfl,
      show (-2 : Fin 3) = 1 from rfl, neg_zero, zero_add,
      List.append_nil, List.nil_append] at hq hσ₁ hσ₂ ⊢
  · subst hσ₁ hσ₂
    refine h.cong_moveR4 (L₁ := []) (L₂ := []) (b := []) (b' := []) (new := []) q s hs' ?_ ?_ ?_
      ?_ |>.trans _ _ ?_
    · rw [hT, htv]
      cases up
      · exact Or.inr hq
      · exact Or.inl rfl
    · exact List.Perm.refl _
    · rw [hn, List.append_nil]
    · simp
    · rw [hn]
      simp only [List.nil_append, List.append_nil]
      exact WFoamB.Cong.refl _ _ _
  · subst hσ₁ hσ₂
    refine h.cong_moveR4 (L₁ := []) (L₂ := []) (b := []) (b' := []) (new := []) (!q) s hs' ?_ ?_
      ?_ ?_ |>.trans _ _ (WFoamB.Cong.symm _ _ ?_)
    · rw [hT, htv]
      cases up
      · refine Or.inr ?_
        rw [hq]
        cases (s == (e.strandFrom (End.leg v 0)).isSome) <;> rfl
      · exact Or.inl rfl
    · exact List.Perm.refl _
    · rw [hn, List.append_nil]
    · simp
    · rw [hn]
      simp only [List.nil_append, List.append_nil]
      exact h.cong_swap_pair q hn _ _ (a := []) (a₁ := []) (b := [legMark up n])
        (b' := [legMark up c]) (b₁ := [legMark up c]) (b₁' := [legMark up n]) rfl
        (by simp [map_legMark, hcn]) (by simp [map_legMark])
        (List.Perm.swap _ _ _) (List.Perm.refl _)
  · refine (h.cong_cross_leg true (!q) hn (A := fun k => (e.strandFrom (End.leg v k)).isSome)
      (fun _ => rfl) hs' rfl rfl ?_).trans _ _ (WFoamB.Cong.symm _ _ ?_)
    · rw [hT, htv]
      cases up
      · refine Or.inr ?_
        rw [hq]
        simp only [if_true]
        cases (e.strandFrom (End.leg v 0)).isSome <;>
          cases (e.strandFrom (End.leg v 1)).isSome <;> cases s <;> rfl
      · exact Or.inl rfl
    · convert h.cong_swap_pair q hn σ₁ σ₂ (a := [legMark up n]) (b := []) (b' := [legMark up c])
        (a₁ := [legMark up c]) (b₁ := []) (b₁' := [legMark up n])
        (by simp [map_legMark, hcn]) rfl (by simp [map_legMark])
        (List.Perm.swap _ _ _) (List.Perm.refl _) using 3 <;>
      simp [hσ₁, hσ₂]
  · refine (h.cong_cross_leg false (!q) hn (A := fun k => (e.strandFrom (End.leg v k)).isSome)
      (fun _ => rfl) hs' rfl rfl ?_).trans _ _ (WFoamB.Cong.symm _ _ ?_)
    · rw [hT, htv]
      cases up
      · refine Or.inr ?_
        rw [hq]
        simp only [Bool.false_eq_true, if_false]
        cases (e.strandFrom (End.leg v 0)).isSome <;>
          cases (e.strandFrom (End.leg v 2)).isSome <;> cases s <;> rfl
      · exact Or.inl rfl
    · convert h.cong_swap_pair q hn σ₁ σ₂ (a := [legMark up n]) (b := [legMark up c]) (b' := [])
        (a₁ := [legMark up c]) (b₁ := [legMark up n]) (b₁' := [])
        (by simp [map_legMark, hcn]) (by simp [map_legMark]) rfl
        (List.Perm.swap _ _ _) (List.Perm.refl _) using 3 <;>
      simp [hσ₁, hσ₂]
  · refine (h.cong_cross_leg false q hn (A := fun k => (e.strandFrom (End.leg v k)).isSome)
      (fun _ => rfl) hs' rfl rfl ?_).trans _ _ ?_
    · rw [hT, htv]
      cases up
      · refine Or.inr ?_
        rw [hq]
        simp only [Bool.false_eq_true, if_false]
        cases (e.strandFrom (End.leg v 0)).isSome <;>
          cases (e.strandFrom (End.leg v 2)).isSome <;> cases s <;> rfl
      · exact Or.inl rfl
    · convert WFoamB.Cong.refl ORel ofoamAux _ using 3 <;> simp [hσ₁, hσ₂]
  · refine (h.cong_cross_leg true q hn (A := fun k => (e.strandFrom (End.leg v k)).isSome)
      (fun _ => rfl) hs' rfl rfl ?_).trans _ _ ?_
    · rw [hT, htv]
      cases up
      · refine Or.inr ?_
        rw [hq]
        simp only [if_true]
        cases (e.strandFrom (End.leg v 0)).isSome <;>
          cases (e.strandFrom (End.leg v 1)).isSome <;> cases s <;> rfl
      · exact Or.inl rfl
    · convert WFoamB.Cong.refl ORel ofoamAux _ using 3 <;> simp [hσ₁, hσ₂]

/-! ### All moves -/

/-- A move keeps the vertices and the ends at which the edges start. -/
theorem Move.starts_eq {d d' : Diagram Bool} (h : Move d d') :
    d'.vertices = d.vertices ∧ ∀ ε, (d'.strandFrom ε).isSome = (d.strandFrom ε).isSome := by
  suffices key : d'.vertices = d.vertices ∧
      (d'.strands.map fun s => s.1).Perm (d.strands.map fun s => s.1) by
    refine ⟨key.1, fun ε => Bool.eq_iff_iff.2 ?_⟩
    have e : ∀ x : Diagram Bool, (x.strandFrom ε).isSome = true ↔
        ε ∈ x.strands.map fun s => s.1 := fun x => by
      simp [strandFrom, List.find?_isSome]
    rw [e, e, key.2.mem_iff]
  have hm : ∀ (g : Mark → Mark) (x : Diagram Bool),
      ((x.mapMarks g).strands.map fun s => s.1) = x.strands.map fun s => s.1 := fun g x => by
    change (x.strands.map fun s => (s.1, s.2.1.map g, s.2.2)).map _ = _
    rw [List.map_map]
    rfl
  have hb : ∀ (g : Mark → List Mark) (x : Diagram Bool),
      ((x.bindMarks g).strands.map fun s => s.1) = x.strands.map fun s => s.1 := fun g x => by
    change (x.strands.map fun s => (s.1, s.2.1.flatMap g, s.2.2)).map _ = _
    rw [List.map_map]
    rfl
  have hi : ∀ (ε : End) (z : Mark) (x : Diagram Bool),
      ((insertAt ε z x).strands.map fun s => s.1) = x.strands.map fun s => s.1 := fun ε z x => by
    change (x.strands.map fun s => if s.1 = ε then _ else _).map _ = _
    rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  rcases h with ⟨-, -, h | ⟨a, -, b, -, rfl⟩ | ⟨a, -, -, rfl⟩ | ⟨a, -, b, -, -, -, -, rfl⟩ |
    ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ | ⟨up, v, -, l, c, -, -, rfl⟩⟩
  · exact ⟨h.2.1, h.2.2.2.2.1.map _⟩
  · exact ⟨rfl, List.Perm.of_eq (hm _ d)⟩
  · exact ⟨rfl, List.Perm.of_eq (hm _ d)⟩
  · refine ⟨rfl, List.Perm.of_eq ((hm _ _).trans ?_)⟩
    change (d.strands.map fun s => (s.1, _, s.2.2)).map _ = _
    rw [List.map_map]
    rfl
  · exact ⟨rfl, List.Perm.of_eq ((hm _ _).trans ((hm _ _).trans (hm _ d)))⟩
  · exact ⟨rfl, List.Perm.of_eq ((hi _ _ _).trans ((hi _ _ _).trans (hb _ d)))⟩

/-- **A Reidemeister move of knotted graphs gives congruent foam diagrams**, for any choice of
the types of the vertices. -/
theorem cong_relabel_of_move (T : ℕ → Bool) {d d' : Diagram Bool} (h : Move d d') :
    WFoamB.Cong ORel ofoamAux (relabel T d) (relabel T d') := by
  have hv := (Move.starts_eq h).1
  have hd := valid_relabel T h.1.1
  have hd' := valid_relabel T h.2.1.1
  have e : relabel T d' = (d'.mapEnds (flipEnd T)).setVertices
      ((List.range d.vertices.length).map T) := by
    unfold relabel
    rw [hv]
  rcases h with ⟨hdd, -, h | h | h | h | h | ⟨up, v, hv', l, c, hc, hnext, rfl⟩⟩
  · have hs : Same d d' := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      List.Perm.of_eq h.2.2.2.2.2⟩
    refine WFoamB.Cong.of _ _ ⟨hd, hd', Or.inl ?_⟩
    rw [e]
    exact (hs.mapEnds _).setVertices _
  · refine WFoamB.Cong.of _ _ ⟨hd, hd', Or.inr (Or.inl ?_)⟩
    rw [e]
    exact (h.mapEnds _).setVertices _
  · refine WFoamB.Cong.of _ _ ⟨hd, hd', Or.inr (Or.inr (Or.inl ?_))⟩
    rw [e]
    exact (h.mapEnds _).setVertices _
  · refine WFoamB.Cong.of _ _ ⟨hd, hd', Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    rw [e]
    exact (h.mapEnds _).setVertices _
  · refine WFoamB.Cong.of _ _ ⟨hd, hd', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
    rw [e]
    exact (h.mapEnds _).setVertices _
  · exact cong_relabel_slide T hdd.1 hdd.2.2.1 (List.mem_range.1 hv') l (List.mem_range.1 hc)
      (by rw [legMark_def]; exact hnext)

end SKTG

end WFoamB
