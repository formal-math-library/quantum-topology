import Canon.Lemmas.WFoam.SKTG.Isotopy.Moves
import Canon.Lemmas.WFoam.SKTG.Plane.Insert

/-!
# Reidemeister moves of a part of a diagram

A diagram can be a part of another one: its crossings and vertices are among those of the other
diagram, and marks that follow each other do so there as well. A Reidemeister move of the part is
then a Reidemeister move of the whole diagram.

## Main definitions

* `WFoamB.SKTG.Within`: a diagram is a part of another one.
* `WFoamB.SKTG.Extends`: a move that can be made in all diagrams of which the diagram is a part.

## Main results

* `WFoamB.SKTG.extends_renumber`, `WFoamB.SKTG.extends_moveR1s`, `WFoamB.SKTG.extends_moveR2`,
  `WFoamB.SKTG.extends_moveR3`, `WFoamB.SKTG.extends_slide`.
-/

namespace WFoamB

namespace Diagram

variable {σ τ : Type}

/-- Joining two edges at an end at which no mark is put commutes with dressing. -/
theorem fuse_dress {F : Mark → List Mark} {g : End → List Mark} (cs : List τ) {ε : End}
    (hε : g ε = []) (d : Diagram σ) : fuse ε (d.dress F g cs) = (fuse ε d).dress F g cs := by
  set G : Strand → Strand := fun s => (s.1, g s.1 ++ s.2.1.flatMap F ++ (g s.2.2).reverse, s.2.2)
    with hG
  have e : ∀ d : Diagram σ, d.dress F g cs = (d.edit G fun w => w.flatMap F).reword id cs :=
    fun d => by simp [dress, edit, reword, hG, Function.comp_def]
  rw [e, e, fuse_reword _ _ fun _ _ => rfl]
  congr 1
  have h := edit_fuse_edit (d := d) (ε := ε) (g := G) (g' := id) (g'' := G)
    (G := fun w => w.flatMap F) (G' := id) (G'' := fun w => w.flatMap F) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun x y hx hy _ => ?_) fun x hx hy => ?_
  · rw [← h]
    exact (edit_eq_self (fun _ _ => rfl) fun _ _ => rfl).symm
  · have hx2 : x.2.2 = ε := by simpa using List.find?_some hx
    have hy1 : y.1 = ε := by simpa using List.find?_some hy
    simp [hG, hx2, hy1, hε]
  · have hx2 : x.2.2 = ε := by simpa using List.find?_some hx
    have hy1 : x.1 = ε := by simpa using List.find?_some hy
    simp [hG, hx2, hy1, hε]

end Diagram

namespace SKTG

open WFoamB.Diagram

/-- Two diagrams with named crossings side by side: the crossings keep their names, the vertices
and the tangle ends of the second diagram are numbered after those of the first. -/
def sideBySide (J S : Diagram Bool) : Diagram Bool :=
  Diagram.mk (J.ends + S.ends) (J.vertices ++ S.vertices) (J.caps + S.caps)
    (J.strands ++
      (S.mapEnds (End.map (· + J.ends) (· + J.vertices.length) (· + J.caps))).strands)
    (J.loops ++ S.loops) []

/-- Two dressed diagrams side by side are the dressed diagram of both together. -/
theorem sideBySide_dress {J S : Diagram Bool} {F F₁ F₂ : Mark → List Mark}
    {g g₁ g₂ : End → List Mark} (hF₁ : ∀ z ∈ J.marks, F₁ z = F z) (hF₂ : ∀ z ∈ S.marks, F₂ z = F z)
    (hg₁ : ∀ e ∈ J.strandEnds, g₁ e = g e) (hg₂ : ∀ e ∈ S.strandEnds,
      g₂ e = g (e.map (· + J.ends) (· + J.vertices.length) (· + J.caps))) (cs₁ cs₂ : List Bool) :
    sideBySide (J.dress F₁ g₁ cs₁) (S.dress F₂ g₂ cs₂) = (sideBySide J S).dress F g [] := by
  have h1 : ∀ w ∈ J.words, w.flatMap F₁ = w.flatMap F := fun w hw =>
    List.flatMap_congr fun z hz => hF₁ z (mem_marks_of_mem_words hw hz)
  have h2 : ∀ w ∈ S.words, w.flatMap F₂ = w.flatMap F := fun w hw =>
    List.flatMap_congr fun z hz => hF₂ z (mem_marks_of_mem_words hw hz)
  have he : ∀ {d : Diagram Bool} {s : Strand}, s ∈ d.strands →
      s.1 ∈ d.strandEnds ∧ s.2.2 ∈ d.strandEnds := fun hs =>
    ⟨List.mem_flatMap.2 ⟨_, hs, by simp⟩, List.mem_flatMap.2 ⟨_, hs, by simp⟩⟩
  unfold sideBySide dress mapEnds
  simp only [setStrands, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk,
    List.map_append, List.map_map]
  congr 1
  · refine congrArg₂ (· ++ ·) (List.map_congr_left fun s hs => ?_)
      (List.map_congr_left fun s hs => ?_)
    · rw [hg₁ _ (he hs).1, hg₁ _ (he hs).2, h1 _ (List.mem_append_left _ (List.mem_map_of_mem hs))]
    · simp only [Function.comp_apply]
      rw [hg₂ _ (he hs).1, hg₂ _ (he hs).2, h2 _ (List.mem_append_left _ (List.mem_map_of_mem hs))]
  · exact congrArg₂ (· ++ ·) (List.map_congr_left fun w hw => h1 _ (List.mem_append_right _ hw))
      (List.map_congr_left fun w hw => h2 _ (List.mem_append_right _ hw))

/-- The juxtaposition of two diagrams is the diagram in which they stand side by side, once the
crossings of the second one have been renamed. -/
theorem juxt_eq_sideBySide (J S : Diagram Bool) : juxt J S =
    (sideBySide J (S.mapMarks (Mark.map (· + J.chords.length)))).setChords
      (J.chords ++ S.chords) := by
  simp [juxt, sideBySide, mapMarks, mapEnds, setStrands, setLoops, setChords, Function.comp_def]

/-! ### Parts of diagrams -/

variable {s : ℕ → Bool} {d D E : Diagram Bool} {x y : Mark}

/-- The diagram `d` with named crossings is a part of the diagram `D`, in which its vertices are
numbered from `n` on: marks that follow each other in `d` do so in `D`, and a mark next to a vertex
is next to it in `D`, unless this is at the end `e` of the skeleton. -/
structure Within (e : End) (n : ℕ) (d D : Diagram Bool) : Prop where
  before : ∀ {x y : Mark}, Before x y d → Before x y D
  nextTo : ∀ {x : Mark} {v : ℕ} {l : Leg}, End.leg v l ≠ e → NextTo x (End.leg v l) d →
    NextTo x (End.leg (v + n) l) D
  starts : ∀ {v : ℕ}, v < d.vertices.length → ∀ l,
    (End.leg (v + n) l ∈ D.starts ↔ End.leg v l ∈ d.starts)
  vertices : d.vertices.length + n ≤ D.vertices.length

/-- A part of a part is a part. -/
theorem Within.trans {e : End} {m n : ℕ} (h : Within e n d D) (h' : Within (End.cap 0) m D E) :
    Within e (n + m) d E where
  before hb := h'.before (h.before hb)
  nextTo hv hx := by
    rw [← Nat.add_assoc]
    exact h'.nextTo (fun h => by cases h) (h.nextTo hv hx)
  starts hv l := by
    have := h.vertices
    rw [← Nat.add_assoc, h'.starts (by omega), h.starts hv]
  vertices := by
    have := h.vertices
    have := h'.vertices
    omega

/-- A diagram is a part of the diagram with two edges joined at a tangle end. -/
theorem within_fuse (i : ℕ) (d : Diagram Bool) :
    Within (End.cap 0) 0 d (fuse (End.tangle i) d) where
  before h := h.fuse _
  nextTo {x v l} _ h := by
    have hne : End.leg v l ≠ End.tangle i := fun h => by cases h
    obtain ⟨t, ht, h⟩ := h
    cases hx : d.strandInto (End.tangle i) with
    | none =>
      rw [fuse_of_strandInto_eq_none hx]
      exact ⟨t, ht, h⟩
    | some a =>
      cases hy : d.strandFrom (End.tangle i) with
      | none =>
        rw [fuse_of_strandFrom_eq_none hy]
        exact ⟨t, ht, h⟩
      | some b =>
        have ha : a.2.2 = End.tangle i := by simpa using List.find?_some hx
        have hb : b.1 = End.tangle i := by simpa using List.find?_some hy
        by_cases hab : a = b
        · subst hab
          rw [fuse_of_eq hx hy]
          have hta : t ≠ a := by
            rintro rfl
            rw [ha, hb] at h
            exact h.elim (fun h => hne h.1.symm) fun h => hne h.1.symm
          exact ⟨t, (List.mem_erase_of_ne hta).2 ht, h⟩
        · rw [fuse_of_ne hx hy hab]
          by_cases hta : t = a
          · subst hta
            refine ⟨_, List.mem_cons_self, Or.inl ?_⟩
            rcases h with h | h
            · refine ⟨h.1, ?_⟩
              rw [List.head?_append, h.2]
              rfl
            · exact absurd (h.1.symm.trans ha) hne
          by_cases htb : t = b
          · subst htb
            refine ⟨_, List.mem_cons_self, Or.inr ?_⟩
            rcases h with h | h
            · exact absurd (h.1.symm.trans hb) hne
            · refine ⟨h.1, ?_⟩
              rw [List.getLast?_append, h.2]
              rfl
          · exact ⟨t, List.mem_cons_of_mem _
              ((List.mem_erase_of_ne htb).2 ((List.mem_erase_of_ne hta).2 ht)), h⟩
  starts {v} _ l := by
    have hne : End.leg v l ≠ End.tangle i := fun h => by cases h
    by_cases h1 : End.tangle i ∈ d.stops
    · by_cases h2 : End.tangle i ∈ d.starts
      · have := (count_fuse h1 h2 (End.leg v l)).1
        rw [if_neg hne] at this
        rw [Nat.add_zero, ← List.count_pos_iff, ← List.count_pos_iff]
        omega
      · rw [fuse_of_strandFrom_eq_none (Option.not_isSome_iff_eq_none.1
          fun h => h2 (strandFrom_isSome_iff.1 h))]
        exact Iff.rfl
    · rw [fuse_of_not_mem (Or.inl h1)]
      exact Iff.rfl
  vertices := (vertices_fuse _ d).symm ▸ le_rfl

/-- The words of two diagrams side by side. -/
theorem words_sideBySide_perm (J S : Diagram Bool) :
    (sideBySide J S).words.Perm (J.words ++ S.words) := by
  unfold sideBySide words mapEnds
  simp only [setStrands, strands_mk, loops_mk, List.map_append, List.map_map, List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

/-- The names of the crossings of two diagrams side by side. -/
theorem names_sideBySide (J S : Diagram Bool) :
    names (sideBySide J S) = names J ∪ names S := by
  have h : ∀ x, x ∈ (sideBySide J S).marks ↔ x ∈ J.marks ∨ x ∈ S.marks := fun x => by
    unfold marks
    rw [(words_sideBySide_perm J S).flatten.mem_iff, List.flatten_append, List.mem_append]
  ext c
  simp only [names, Set.mem_ofPred_eq, Set.mem_union, h]
  tauto

/-- The first of two diagrams side by side is a part of both together. -/
theorem within_left (J S : Diagram Bool) : Within (End.cap 0) 0 J (sideBySide J S) where
  before := fun ⟨w, hw, h⟩ =>
    ⟨w, (words_sideBySide_perm J S).mem_iff.2 (List.mem_append_left _ hw), h⟩
  nextTo := fun _ ⟨t, ht, h⟩ => ⟨t, List.mem_append_left _ ht, h⟩
  starts {v} hv l := by
    unfold sideBySide starts mapEnds
    simp only [setStrands, strands_mk, List.map_append, List.map_map, List.mem_append,
      Nat.add_zero, or_iff_left_iff_imp]
    intro h
    obtain ⟨s, -, h⟩ := List.mem_map.1 h
    rcases hs : s.1 with i | ⟨w, l'⟩ | c <;> rw [Function.comp_apply, hs] at h
    · cases h
    · have : w + J.vertices.length = v := congrArg (fun p : ℕ × Leg => p.1)
        (Sum.inl.inj (Sum.inr.inj h))
      omega
    · cases h
  vertices := by simp [sideBySide]

/-- The second of two diagrams side by side is a part of both together. -/
theorem within_right {J : Diagram Bool}
    (hJ : ∀ v l, End.leg v l ∈ J.starts → v < J.vertices.length) (S : Diagram Bool) :
    Within (End.cap 0) J.vertices.length S (sideBySide J S) where
  before := fun ⟨w, hw, h⟩ =>
    ⟨w, (words_sideBySide_perm J S).mem_iff.2 (List.mem_append_right _ hw), h⟩
  nextTo := fun _ ⟨t, ht, h⟩ => ⟨_, List.mem_append_right _ (List.mem_map_of_mem ht),
    h.imp (fun h => ⟨congrArg (End.map _ _ _) h.1, h.2⟩)
      fun h => ⟨congrArg (End.map _ _ _) h.1, h.2⟩⟩
  starts {v} hv l := by
    unfold sideBySide starts mapEnds
    simp only [setStrands, strands_mk, List.map_append, List.map_map, List.mem_append]
    rw [or_iff_right fun h => by have := hJ _ _ h; omega]
    constructor <;> intro h <;> obtain ⟨s, hs, h⟩ := List.mem_map.1 h
    · exact List.mem_map.2 ⟨s, hs, End.map_injective (add_left_injective _)
        (add_left_injective _) (add_left_injective _) h⟩
    · exact List.mem_map.2 ⟨s, hs, congrArg (End.map _ _ _) h⟩
  vertices := by simp [sideBySide, Nat.add_comm]

/-! ### Moves of a part -/

/-- The marks `g l` next to the legs `l` of the vertex `v`. -/
def atVertex (v : ℕ) (g : Leg → List Mark) : End → List Mark
  | End.leg w l => if w = v then g l else []
  | _ => []

/-- A move of the diagram `d` with named crossings and the signs `s` that can be made in all
diagrams of which `d` is a part, if the names of their crossings are less than `N`: a mark `z`
becomes the word `F z`, and the marks `g l'` are put next to the legs `l'` of the vertex `v`. The
move takes place at the leg `l` of `v`, or at no vertex. -/
structure Local (s : ℕ → Bool) (N : ℕ) (d : Diagram Bool) (F : Mark → List Mark) (v : ℕ) (l : Leg)
    (g : Leg → List Mark) : Prop where
  apply_eq : ∀ z : Mark, (∀ c ∈ names d, z.chord ≠ some c) → F z = [z]
  mem_names : ∀ c ∈ names (d.dress F (atVertex v g) []), c ∈ names d ∨ N ≤ c
  vertex : v < d.vertices.length ∨ g = fun _ => []
  leads : ∀ {e : End} {n : ℕ} {D : Diagram Bool}, End.leg v l ≠ e → Within e n d D →
    (∀ c ∈ names D, c < N) → Leads s D (D.dress F (atVertex (v + n) g) [])

/-! ### The moves -/

variable {s' : ℕ → Bool} {f : ℕ → ℕ} {d' X X' : Diagram Bool}

/-- The signs recorded in a diagram do not change the names of its crossings. -/
theorem names_congr (h : d'.setChords ([] : List Bool) = d.setChords []) : names d' = names d :=
  (congrArg names h :)

/-- The signs recorded in a diagram with named crossings do not matter. -/
theorem Numbers.congr (h : Numbers f s d X) (hd : d'.setChords ([] : List Bool) = d.setChords [])
    (hs : ∀ c ∈ names d, s' c = s c) : Numbers f s' d' X := by
  have hn := names_congr hd
  refine ⟨h.valid, ?_, hn ▸ h.injOn, fun c hc => ?_⟩
  · exact (congrArg (fun d => Diagram.relabel f X.chords d) hd).trans h.relabel_eq
  · rw [hn] at hc
    rw [hs c hc, h.sgn_eq c hc]

/-- The signs recorded in the result of a sequence of moves do not matter. -/
theorem Leads.congr (h : Leads s D X)
    (hX : X'.setChords ([] : List Bool) = X.setChords []) : Leads s D X' := by
  intro f e hf he
  obtain ⟨f', e', hf', h'⟩ := h f e hf he
  exact ⟨f', e', hf'.congr hX fun _ _ => rfl, h'⟩

/-- At a vertex at which nothing is put, nothing is put at any end. -/
theorem atVertex_nil (v : ℕ) : atVertex v (fun _ => []) = fun _ => [] := by
  funext e
  rcases e with i | ⟨w, l⟩ | c
  · rfl
  · exact ite_self _
  · rfl

/-- A diagram that is dressed at no end is its reworded diagram, up to recorded signs. -/
theorem dress_nil {F : Mark → List Mark} {φ : List Mark → List Mark} (h : ∀ w, w.flatMap F = φ w)
    (cs cs' : List Bool) (d : Diagram Bool) :
    (d.dress F (fun _ => []) cs).setChords ([] : List Bool) = (d.reword φ cs').setChords [] := by
  obtain rfl : φ = fun w => w.flatMap F := funext fun w => (h w).symm
  simp [dress, reword, setChords]

/-- Marks that follow each other in a part of a diagram do so in the diagram. -/
theorem joins_of_adjacent {e : End} {n : ℕ} (w : Within e n d D) (h : Adjacent x y d) :
    Joins (decide (Before x y d)) x y D := by
  unfold Joins
  by_cases hb : Before x y d
  · rw [if_pos (decide_eq_true hb)]
    exact Or.inl (w.before hb)
  · rw [if_neg (by simpa using hb)]
    exact Or.inl (w.before (h.resolve_left hb))

/-- What a move of a plane diagram looks like on the diagrams of which this diagram is a part. The
new crossings get the names `N` and `N + 1`. -/
def Extends (N : ℕ) (d d' : Diagram Bool) : Prop :=
  ∀ s₀ : ℕ → Bool, (∀ c < d.chords.length, s₀ c = sgn d c) → ∃ s F v l g f,
    (∀ c < N, s c = s₀ c) ∧ Local s N d F v l g ∧
      Numbers f s (d.dress F (atVertex v g) []) d'

variable {N : ℕ}

/-- The names of the crossings of a valid diagram are their numbers. -/
theorem lt_of_mem_names (hd : d.Valid) {c : ℕ} (hc : c ∈ names d) : c < d.chords.length :=
  hc.elim (fun h => hd.chord_lt h rfl) fun h => hd.chord_lt h rfl

/-- The numbers of the crossings of a valid diagram are their names. -/
theorem mem_names_of_lt (hd : d.Valid) {c : ℕ} (hc : c < d.chords.length) : c ∈ names d :=
  Or.inl (hd.mem_marks hc).1

/-- Exchanging two marks of a diagram gives no new names. -/
theorem names_swapMarks (hx : x ∈ d.marks) (hy : y ∈ d.marks) :
    names (d.swapMarks x y) ⊆ names d := by
  have h : ∀ z ∈ (d.swapMarks x y).marks, z ∈ d.marks := fun z hz => by
    rw [swapMarks_eq, marks_mapMarks] at hz
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hz
    unfold swapFun
    split_ifs <;> assumption
  exact fun c hc => hc.imp (h _) (h _)

/-- The spun first move can be made in every diagram of which the diagram is a part. -/
theorem extends_moveR1s (hd : IsDiagram d) (hd' : IsDiagram d') (h : MoveR1s d d') :
    Extends N d d' := by
  obtain ⟨c, hc, hadj, rfl⟩ := h
  intro s hs
  have hm : ∀ z, (∀ k ∈ names d, z.chord ≠ some k) →
      swapFun (Mark.over c) (Mark.under c) z = z := fun z hz => by
    have hc' : c ∈ names d := Or.inl (hd.1.mem_marks (List.mem_range.1 hc)).1
    unfold swapFun
    rw [if_neg fun h => hz c hc' (by rw [h]; rfl), if_neg fun h => hz c hc' (by rw [h]; rfl)]
  have key : ∀ D : Diagram Bool, (D.dress (fun z => [swapFun (Mark.over c) (Mark.under c) z])
      (fun _ => []) []).setChords ([] : List Bool) =
        (D.swapMarks (Mark.over c) (Mark.under c)).setChords [] := fun D =>
    dress_nil (fun w => List.map_eq_flatMap.symm) _ _ D
  refine ⟨s, fun z => [swapFun (Mark.over c) (Mark.under c) z], 0, 0, fun _ => [], id,
    fun _ _ => rfl, ⟨fun z hz => by rw [hm z hz], fun k hk => Or.inl ?_, Or.inr rfl,
      fun {e n D} _ w _ => ?_⟩, ?_⟩
  · rw [atVertex_nil] at hk
    have hm := hd.1.mem_marks (List.mem_range.1 hc)
    exact names_swapMarks hm.1 hm.2 (names_congr (key d) ▸ hk)
  · rw [atVertex_nil]
    exact (leads_moveR1s (joins_of_adjacent w hadj)).congr (key D)
  · rw [atVertex_nil]
    refine (numbers_self hd'.1).congr (key d) fun k hk => ?_
    exact hs k (lt_of_mem_names hd'.1 hk)

/-- A renumbering of the crossings of a diagram numbers them. -/
theorem numbers_renumber (hd : d.Valid) (hd' : d'.Valid) (h : Renumber d d')
    (hs : ∀ c < d.chords.length, s c = sgn d c) : ∃ f, Numbers f s d d' := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  have ha' := List.mem_range.1 ha
  have hb' := List.mem_range.1 hb
  have e : d.swapChords a b = d.relabel (fun c => if c = a then b else if c = b then a else c)
      ((List.range d.chords.length).filterMap
        fun i => d.chords[if i = a then b else if i = b then a else i]?) := by
    conv_lhs => rw [← relabel_eq_self hd (f := id) fun _ _ => rfl]
    exact swapChords_relabel d id d.chords a b
  refine ⟨fun c => if c = a then b else if c = b then a else c, hd', ?_, ?_, fun c hc => ?_⟩
  · conv_rhs => rw [e]
    rfl
  · intro i _ j _ hij
    dsimp only at hij
    split_ifs at hij <;> omega
  · have hc' := lt_of_mem_names hd hc
    rw [hs c hc', e]
    unfold sgn
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    refine congrArg (fun o => Option.getD o true) ((getElem?_filterMap_swap ha' hb' _).trans ?_)
    congr 1
    split_ifs <;> omega

/-- A renumbering of crossings is no change of the diagrams of which the diagram is a part. -/
theorem extends_renumber (hd : IsDiagram d) (hd' : IsDiagram d') (h : Renumber d d') :
    Extends N d d' := by
  intro s hs
  have key : ∀ D : Diagram Bool, (D.dress (fun z => [z]) (fun _ => []) []).setChords
      ([] : List Bool) = D.setChords [] := fun D => by
    rw [dress_nil (φ := id) (fun w => List.flatMap_singleton' w) _ [] D]
    simp [reword, setChords]
  obtain ⟨f, hf⟩ := numbers_renumber hd.1 hd'.1 h hs
  refine ⟨s, fun z => [z], 0, 0, fun _ => [], f, fun _ _ => rfl, ⟨fun _ _ => rfl,
    fun k hk => Or.inl ?_, Or.inr rfl, fun {e n D} _ w _ => ?_⟩, ?_⟩ <;> rw [atVertex_nil] at *
  · exact names_congr (key d) ▸ hk
  · exact (Leads.refl s D).congr (key D)
  · exact hf.congr (key d) fun _ _ => rfl

/-- The second move can be made in every diagram of which the diagram is a part. -/
theorem extends_moveR2 (hd : IsDiagram d) (hd' : IsDiagram d') (h : MoveR2 d d') :
    Extends N d d' := by
  obtain ⟨a, ha, b, hb, hab, ho, hu, rfl⟩ := h
  intro s hs
  have ha' := List.mem_range.1 ha
  have hb' := List.mem_range.1 hb
  have key : ∀ D : Diagram Bool, (D.dress (fun z => if ∀ c ∈ [a, b], z.chord ≠ some c then [z]
      else []) (fun _ => []) []).setChords ([] : List Bool) = (without [a, b] D).setChords [] :=
    fun D => dress_nil (fun w => by
      induction w with
      | nil => rfl
      | cons z w ih =>
        rw [List.flatMap_cons, ih, List.filter_cons]
        simp only [decide_eq_true_eq]
        split_ifs <;> rfl) _ _ D
  have hn : ∀ c ∈ [a, b], c ∈ names d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Or.inl (hd.1.mem_marks ha').1, Or.inl (hd.1.mem_marks hb').1⟩
  obtain ⟨f, hf⟩ := (numbers_self hd.1).without (cs := [a, b]) hn
  refine ⟨s, fun z => if ∀ c ∈ [a, b], z.chord ≠ some c then [z] else [], 0, 0, fun _ => [], f,
    fun _ _ => rfl, ⟨fun z hz => if_pos fun c hc => hz c (hn c hc), fun k hk => Or.inl ?_,
      Or.inr rfl, fun {e n D} _ w _ => ?_⟩, ?_⟩
  · rw [atVertex_nil] at hk
    exact (mem_names_without.1 (names_congr (key d) ▸ hk)).1
  · rw [atVertex_nil]
    refine (leads_moveR2 (joins_of_adjacent w ho) (joins_of_adjacent w hu) ?_).congr (key D)
    rwa [hs a ha', hs b hb']
  · rw [atVertex_nil]
    rw [List.map_id] at hf
    refine hf.congr (key d) fun k hk => hs k (lt_of_mem_names hd.1 (mem_names_without.1 hk).1)

/-- The third move can be made in every diagram of which the diagram is a part. -/
theorem extends_moveR3 (hd : IsDiagram d) (hd' : IsDiagram d') (h : MoveR3 d d') :
    Extends N d d' := by
  obtain ⟨a, ha, b, hb, c, hc, hac, h1, h2, h3, hs1, hs2, rfl⟩ := h
  intro s hs
  have ha' := List.mem_range.1 ha
  have hb' := List.mem_range.1 hb
  have hc' := List.mem_range.1 hc
  have hn : ∀ {x y : Mark}, Adjacent x y d → x ≠ y := by
    have hnd := (numbers_self hd.1).nodup hd.2.2.1
    have hb : ∀ {x y : Mark}, Before x y d → x ≠ y := fun hb h => by
      subst h
      exact before_asymm hnd hb hb
    exact fun {x y} h => h.elim hb fun h => (hb h).symm
  have hab : a ≠ b := fun h => hn h1 (congrArg Mark.over h)
  have hbc : b ≠ c := fun h => hn h3 (congrArg Mark.under h)
  set F : Mark → Mark := swapFun (Mark.under b) (Mark.under c) ∘
    swapFun (Mark.under a) (Mark.over c) ∘ swapFun (Mark.over a) (Mark.over b) with hF
  have key : ∀ D : Diagram Bool, (D.dress (fun z => [F z]) (fun _ => []) []).setChords
      ([] : List Bool) = (((D.swapMarks (Mark.over a) (Mark.over b)).swapMarks (Mark.under a)
        (Mark.over c)).swapMarks (Mark.under b) (Mark.under c)).setChords [] := fun D => by
    rw [swapMarks_eq, swapMarks_eq, swapMarks_eq, mapMarks_mapMarks, mapMarks_mapMarks]
    exact dress_nil (fun w => List.map_eq_flatMap.symm) _ _ D
  have hbeq : ∀ {p q : Prop} [Decidable p] [Decidable q] {u v : Bool}, (u = v ↔ (p ↔ q)) →
      (u == v) = (decide p == decide q) := fun {p q} _ _ {u v} h => by
    by_cases hp : p <;> by_cases hq : q <;> simp_all
  refine ⟨s, fun z => [F z], 0, 0, fun _ => [], id, fun _ _ => rfl,
    ⟨fun z hz => ?_, fun k hk => Or.inl ?_, Or.inr rfl, fun {e n D} _ w _ => ?_⟩, ?_⟩
  · have hz' : ∀ {x : Mark} {k : ℕ}, x.chord = some k → k < d.chords.length → z ≠ x :=
      fun hx hk h => hz _ (Or.inl (hd.1.mem_marks hk).1) (h ▸ hx)
    have e1 : ∀ {x y : Mark}, z ≠ x → z ≠ y → swapFun x y z = z := fun hx hy => by
      unfold swapFun
      rw [if_neg hx, if_neg hy]
    simp only [hF, Function.comp_apply]
    rw [e1 (hz' rfl ha') (hz' rfl hb'), e1 (hz' rfl ha') (hz' rfl hc'),
      e1 (hz' rfl hb') (hz' rfl hc')]
  · rw [atVertex_nil] at hk
    rw [names_congr (key d)] at hk
    exact mem_names_of_lt hd.1 (lt_of_mem_names hd'.1 hk)
  · rw [atVertex_nil]
    refine (leads_moveR3 hac hab hbc (joins_of_adjacent w h1) (joins_of_adjacent w h2)
      (joins_of_adjacent w h3) ?_ ?_).congr (key D)
    · rw [hs a ha', hs b hb']
      exact hbeq hs1
    · rw [hs b hb', hs c hc']
      exact hbeq hs2
  · rw [atVertex_nil]
    exact (numbers_self hd'.1).congr (key d) fun k hk => hs k (lt_of_mem_names hd'.1 hk)

/-- A piece slid across a vertex, written as a dressed diagram. -/
theorem slid_eq_dress {up : Bool} {v : ℕ} {l : Leg} {c c₁ c₂ : ℕ} {q : Bool}
    (hd : ∀ t ∈ d.strands, t.1 ≠ t.2.2) : slid up v l c c₁ c₂ q d = d.dress (slidMark up c c₁ c₂ q)
      (atVertex v fun k => if k = l + 1 then [legMark up c₁] else
        if k = l + 2 then [legMark up c₂] else []) d.chords := by
  have hb : ∀ F : Mark → List Mark, d.bindMarks F = d.dress F (fun _ => []) d.chords := fun F => by
    simp [bindMarks, dress, setStrands, setLoops]
  have hl : l + 1 ≠ l + 2 := by simp
  rw [slid, hb, insertAt_dress _ _ _ hd, insertAt_dress _ _ _ hd]
  refine dress_congr _ (fun _ _ => rfl) fun e => ?_
  rcases e with i | ⟨w, k⟩ | c
  · rfl
  · change (if End.leg w k = _ then _ else _) = if w = v then _ else _
    have hk : ∀ k', End.leg w k = End.leg v k' ↔ w = v ∧ k = k' := fun k' =>
      ⟨fun h => Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h)), fun h => by rw [h.1, h.2]⟩
    simp only [show (Sum.inr (Sum.inl (w, k)) : End) = End.leg w k from rfl, hk]
    by_cases h1 : w = v
    · by_cases h2 : k = l + 1
      · simp [h1, h2, hl]
      · by_cases h3 : k = l + 2 <;> simp [h1, h2, h3]
    · simp [h1]
  · rfl

/-- The fourth move can be made in every diagram of which the diagram is a part. -/
theorem extends_slide (hN : d.chords.length ≤ N) (hd : IsDiagram d) (hd' : IsDiagram d')
    (h : Slide d d') : Extends N d d' := by
  obtain ⟨up, v, hv, l, c, hc, hnext, rfl⟩ := h
  intro s₀ hs₀
  have hc' := List.mem_range.1 hc
  have hcn : c ∈ names d := Or.inl (hd.1.mem_marks hc').1
  obtain ⟨away, haway⟩ : ∃ away : Leg → Bool, ∀ k, away k = (d.strandFrom (End.leg v k)).isSome :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ → Bool, s = fun k =>
    if k = N then (if away l != away (l + 1) then sgn d c else !sgn d c)
    else if k = N + 1 then (if away l != away (l + 2) then sgn d c else !sgn d c) else s₀ k :=
      ⟨_, rfl⟩
  have hsN : ∀ k < N, s k = s₀ k := fun k hk => by
    rw [hs]
    dsimp only
    rw [if_neg hk.ne, if_neg (by omega)]
  have hsc : s c = sgn d c := (hsN c (by omega)).trans (hs₀ c hc')
  have hs₁ : s N = if away l != away (l + 1) then s c else !s c := by
    rw [hsc, hs]
    exact if_pos rfl
  have hs₂ : s (N + 1) = if away l != away (l + 2) then s c else !s c := by
    rw [hsc, hs]
    dsimp only
    rw [if_neg (by omega), if_pos rfl]
  have hsd : ∀ k ∈ names d, s k = sgn d k := fun k hk => by
    have := lt_of_mem_names hd.1 hk
    rw [hsN k (by omega), hs₀ k this]
  have hne : ∀ {D : Diagram Bool}, D.strandEnds.Nodup → ∀ t ∈ D.strands, t.1 ≠ t.2.2 :=
    fun h t ht => by
      have := (List.nodup_flatMap.1 h).1 t ht
      simpa using this
  have hfar : ∀ k ∈ names d, k ≠ N ∧ k ≠ N + 1 := fun k hk => by
    have := lt_of_mem_names hd.1 hk
    omega
  obtain ⟨f, hf⟩ := ((numbers_self hd.1).congr rfl hsd).slide (up := up) (l := l) hcn
    (fun h => (hfar N h).1 rfl) (fun h => (hfar (N + 1) h).2 rfl) (Nat.lt_succ_self N).ne haway hs₁
    hs₂ rfl hd'.1
  rw [slid_eq_dress (hne (HasSkeleton.nodup_strandEnds hd.1.1))] at hf
  refine ⟨s, _, v, l, _, f, hsN, ⟨fun z hz => ?_, fun k hk => ?_, Or.inl (List.mem_range.1 hv), ?_⟩,
    hf.congr rfl fun _ _ => rfl⟩
  · have hz' : ∀ {x : Mark}, x.chord = some c → z ≠ x := fun hx h => hz _ hcn (h ▸ hx)
    rw [slidMark, if_neg (hz' (chord_legMark up c)), if_neg (hz' (chord_pieceMark up c))]
  · have := congrArg names (slid_eq_dress (up := up) (v := v) (l := l) (c := c) (c₁ := N)
      (c₂ := N + 1) (q := (s c == away l) == up) (hne (HasSkeleton.nodup_strandEnds hd.1.1)))
    rcases names_slid (this ▸ hk :) with rfl | rfl | h
    · exact Or.inr le_rfl
    · exact Or.inr (Nat.le_succ _)
    · exact Or.inl h.1
  · intro e n D hle w hD f e hf he
    refine Leads.congr (X := slid up (v + n) l c N (N + 1) ((s c == away l) == up) D)
      (leads_slide ?_ ?_ (fun h => (hD N h).ne rfl) (fun h => ?_) (Nat.lt_succ_self N).ne
        (fun k => ?_) hs₁ hs₂ rfl) ?_ f e hf he
    · have := w.vertices
      have := List.mem_range.1 hv
      omega
    · exact w.nextTo hle hnext
    · have := hD _ h
      omega
    · rw [haway, Bool.eq_iff_iff, strandFrom_isSome_iff, strandFrom_isSome_iff,
        w.starts (List.mem_range.1 hv)]
    · rw [slid_eq_dress (hne ?_)]
      · rfl
      · have h1 := HasSkeleton.nodup_strandEnds he.1.1
        rw [← hf.relabel_eq] at h1
        rwa [show (D.relabel _ _).strandEnds = D.strandEnds from strandEnds_reword _ _ D] at h1

end SKTG

end WFoamB
