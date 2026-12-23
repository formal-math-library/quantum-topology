/-
The fourth Reidemeister move at the distinguished edges.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Renumbered
import Canon.Lemmas.WFoam.SKTG.Isotopy.Moves

/-!
# The fourth Reidemeister move at the stems of the vertices

The fourth Reidemeister move takes a piece of an edge that crosses one of the three edges at a
vertex across the vertex. It is enough to have it for a piece that crosses the stem, the
distinguished edge: a piece that crosses another edge is moved across the vertex by the second move
and a move backwards.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.StemMove`: the moves, with the fourth one at the stems alone.

## Main results

* `RefinedNotions.TrivalentIsotopy.eqvGen_stemMove`: they generate the isotopy.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Relation

variable {up q : Bool} {v c c₁ c₂ : ℕ} {l : Leg} {d d' e : Diagram Bool}

/-- A Reidemeister move between diagrams of signed knotted trivalent graphs, with the fourth move
only for a piece of an edge that crosses the stem of a vertex. -/
def StemMove (d d' : Diagram Bool) : Prop :=
  IsDiagram d ∧ IsDiagram d' ∧
    (Relisted d d' ∨ Renumber d d' ∨ MoveR1s d d' ∨ MoveR2 d d' ∨ MoveR3 d d' ∨
      ∃ up, ∃ v < d.vertices.length, ∃ c < d.chords.length,
        NextTo (legMark up c) (End.leg v 0) d ∧ d' = slide up v 0 c d)

/-- The fourth move on a diagram with marks put next to its ends. -/
theorem slid_dress (he : ∀ s ∈ e.strands, s.1 ≠ s.2.2) (F : Mark → List Mark) {g : End → List Mark}
    (hg : ∀ ε, pieceMark up c ∉ g ε) (cs : List Bool) :
    slid up v l c c₁ c₂ q (e.dress F g cs) =
      e.dress (fun z => (F z).flatMap (slidMark up c c₁ c₂ q))
        (fun ε => (if ε = End.leg v (l + 2) then [legMark up c₂] else []) ++
          (if ε = End.leg v (l + 1) then [legMark up c₁] else []) ++
            (g ε).filter fun z => decide (z ≠ legMark up c)) cs := by
  have key : ∀ ε, (g ε).flatMap (slidMark up c c₁ c₂ q) =
      (g ε).filter fun z => decide (z ≠ legMark up c) := fun ε => by
    have := hg ε
    generalize g ε = w at this
    induction w with
    | nil => rfl
    | cons z w ih =>
      rw [List.mem_cons, not_or] at this
      rw [List.flatMap_cons, List.filter_cons, ih this.2, slidMark]
      by_cases h : z = legMark up c
      · simp [h]
      · simp [h, Ne.symm this.1]
  rw [slid, bindMarks_dress _ (fun ε z hz => ?_), insertAt_dress _ _ _ he, insertAt_dress _ _ _ he]
  · refine dress_congr _ (fun _ _ => rfl) fun ε => ?_
    rw [key]
    split_ifs <;> simp
  · rw [slidMark]
    split_ifs with h1 h2
    · simp
    · exact absurd (h2 ▸ hz) (hg ε)
    · simp

/-- Crossings are taken out of a diagram with marks put next to its ends. -/
theorem without_dress (L : List ℕ) (F : Mark → List Mark) (g : End → List Mark) (cs : List Bool) :
    without L (e.dress F g cs) =
      e.dress (fun z => (F z).filter fun x => decide (∀ c ∈ L, x.chord ≠ some c))
        (fun ε => (g ε).filter fun x => decide (∀ c ∈ L, x.chord ≠ some c)) cs := by
  unfold without Diagram.reword dress
  simp only [strands_mk, ends_mk, vertices_mk, caps_mk, loops_mk, chords_mk, List.map_map,
    Function.comp_def, List.filter_append, List.filter_flatMap, List.filter_reverse]

/-- A piece that crosses the leg `l + 1` is moved across the vertex, and then back over the leg `l`:
it crosses the leg `l + 1` again, and the leg `l + 2` twice. -/
theorem without_slid_slid (he : IsPlain e) (hv : v < e.vertices.length) (hc : c < e.chords.length)
    (hn : NextTo (legMark up c) (End.leg v (l + 1)) e) :
    let n := e.chords.length
    let d := slid up v (l + 1) c n (n + 1) q e
    let d' := slid up v l (n + 1) c (n + 2) (!q) d
    NextTo (legMark up (n + 1)) (End.leg v l) d ∧
      Adjacent (legMark up n) (legMark up (n + 2)) d' ∧
      Adjacent (pieceMark up n) (pieceMark up (n + 2)) d' ∧ without [n, n + 2] d' = e := by
  intro n d d'
  obtain ⟨hA, h0, -⟩ := he.eq_dress_slide hv hc hn
  set E := dropLegMark up c e
  have hLP := legMark_ne_pieceMark up
  have l3 : l + 1 + 2 = l := by fin_cases l <;> rfl
  have l2 : l + 1 + 1 = l + 2 := by fin_cases l <;> rfl
  have l01 : l ≠ l + 1 := by fin_cases l <;> decide
  have l02 : l ≠ l + 2 := by fin_cases l <;> decide
  have l12 : l + 1 ≠ l + 2 := by fin_cases l <;> decide
  have h1 : d = E.dress (slidMark up c n (n + 1) q)
      (fun ε => if ε = End.leg v l then [legMark up (n + 1)] else
        if ε = End.leg v (l + 2) then [legMark up n] else []) e.chords := by
    refine (congrArg (slid up v (l + 1) c n (n + 1) q) h0).trans
      ((slid_dress hA.strand_ne _ (fun ε => ?_) _).trans (dress_congr _ (fun z _ => by simp)
        fun ε => ?_))
    · split_ifs
      · simpa using (hLP c c).symm
      · exact List.not_mem_nil
    · rw [l3, l2]
      by_cases h : ε = End.leg v l
      · subst h
        simp [leg_ne, l02, l01]
      · by_cases h' : ε = End.leg v (l + 2)
        · subst h'
          simp [leg_ne, l02.symm, l12.symm]
        · by_cases h'' : ε = End.leg v (l + 1)
          · subst h''
            simp [leg_ne, l01.symm, l12]
          · simp [h, h', h'']
  have h2 : d' = E.dress (fun z => (slidMark up c n (n + 1) q z).flatMap
        (slidMark up (n + 1) c (n + 2) (!q)))
      (fun ε => if ε = End.leg v (l + 2) then [legMark up (n + 2), legMark up n] else
        if ε = End.leg v (l + 1) then [legMark up c] else []) e.chords := by
    refine (congrArg (slid up v l (n + 1) c (n + 2) (!q)) h1).trans
      ((slid_dress hA.strand_ne _ (fun ε => ?_) _).trans (dress_congr _ (fun z _ => rfl)
        fun ε => ?_))
    · split_ifs
      · simpa using (hLP _ _).symm
      · simpa using (hLP _ _).symm
      · exact List.not_mem_nil
    · by_cases h : ε = End.leg v l
      · subst h
        simp [leg_ne, l02, l01]
      · by_cases h' : ε = End.leg v (l + 2)
        · subst h'
          simp [leg_ne, l02.symm, l12.symm, legMark_inj]
        · by_cases h'' : ε = End.leg v (l + 1)
          · subst h''
            simp [leg_ne, l01.symm, l12]
          · simp [h, h', h'']
  have hcn : c ≠ n := hc.ne
  have hcn2 : c ≠ n + 2 := by omega
  have hp : (slidMark up c n (n + 1) q (pieceMark up c)).flatMap
      (slidMark up (n + 1) c (n + 2) (!q)) =
        if q then [pieceMark up n, pieceMark up (n + 2), pieceMark up c]
        else [pieceMark up c, pieceMark up (n + 2), pieceMark up n] := by
    cases q <;> simp [slidMark, pair, (hLP _ _).symm, pieceMark_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
    exact nextTo_dress _ _ (hA.leg_mem l) (if_pos rfl)
  · rw [h2]
    exact (adjacent_dress_end _ _ (hA.leg_mem (l + 2)) (if_pos rfl)).symm
  · rw [h2]
    cases q
    · exact Or.inr (before_dress_mark _ _ hA.pieceMark_mem (u := [pieceMark up c]) (v := []) hp)
    · exact Or.inl (before_dress_mark _ _ hA.pieceMark_mem (u := []) (v := [pieceMark up c]) hp)
  · conv_rhs => rw [h0]
    rw [h2, without_dress]
    refine dress_congr _ (fun z hz => ?_) fun ε => ?_
    · by_cases hzc : z = pieceMark up c
      · subst hzc
        rw [hp]
        cases q <;> simp [chord_pieceMark, hcn, hcn2]
      · obtain ⟨⟨k, hk, hz'⟩, hz''⟩ := hA.mark_lt hz
        have hk' : z.chord = some k := by rcases hz' with rfl | rfl <;> rfl
        have hne : ∀ {x : Mark} {i : ℕ}, x.chord = some i → n ≤ i → z ≠ x := fun h hi h' => by
          rw [h', h] at hk'
          exact absurd (Option.some.inj hk') (by omega)
        rw [slidMark, if_neg hz'', if_neg hzc, List.flatMap_singleton, slidMark,
          if_neg (hne (chord_legMark up _) n.le_succ),
          if_neg (hne (chord_pieceMark up _) n.le_succ)]
        have : k ≠ n ∧ k ≠ n + 2 := by omega
        simp [hk', this]
    · by_cases h' : ε = End.leg v (l + 2)
      · subst h'
        simp [leg_ne, l12.symm, chord_legMark]
      · by_cases h'' : ε = End.leg v (l + 1)
        · subst h''
          simp [leg_ne, l12, chord_legMark, hcn, hcn2]
        · simp [h', h'']

/-- The fourth move keeps the directions of the edges. -/
theorem isSome_strandFrom_slid (ε : End) :
    ((slid up v l c c₁ c₂ q d).strandFrom ε).isSome = (d.strandFrom ε).isSome := by
  have key : ∀ (ε' : End) (x : Mark) (d : Diagram Bool),
      ((insertAt ε' x d).strandFrom ε).isSome = (d.strandFrom ε).isSome := fun ε' x d => by
    show ((d.strands.map _).find? _).isSome = _
    rw [List.find?_map, Option.isSome_map]
    refine congrArg (fun p => (d.strands.find? p).isSome) (funext fun s => ?_)
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  rw [slid, key, key]
  show ((d.strands.map _).find? _).isSome = _
  rw [List.find?_map, Option.isSome_map]
  rfl

/-- The fourth move at one leg of a vertex gives that at the next leg. -/
theorem eqvGen_slide_succ (H : ∀ (e : Diagram Bool) (c : ℕ), IsDiagram e → v < e.vertices.length →
      c < e.chords.length → NextTo (legMark up c) (End.leg v l) e →
      EqvGen StemMove e (slide up v l c e)) (he : IsDiagram e) (hv : v < e.vertices.length)
    (hc : c < e.chords.length) (hn : NextTo (legMark up c) (End.leg v (l + 1)) e) :
    EqvGen StemMove e (slide up v (l + 1) c e) := by
  set n := e.chords.length
  set away : Leg → Bool := fun k => (e.strandFrom (End.leg v k)).isSome
  set s : ℕ → Bool := fun k =>
    if k = n then if away (l + 1) != away (l + 2) then sgn e c else !sgn e c
    else if k = n + 1 then if away (l + 1) != away l then sgn e c else !sgn e c
    else if k = n + 2 then if away (l + 1) != away (l + 2) then !sgn e c else sgn e c
    else sgn e k with hs
  have l3 : l + 1 + 2 = l := by fin_cases l <;> rfl
  have l2 : l + 1 + 1 = l + 2 := by fin_cases l <;> rfl
  have hlt : ∀ k ∈ names e, k < n := fun k hk => (numbers_self he.1).lt hk
  have hse : ∀ k < n, s k = sgn e k := fun k hk => by
    have : k ≠ n ∧ k ≠ n + 1 ∧ k ≠ n + 2 := by omega
    simp [hs, this]
  have s0 : s n = if away (l + 1) != away (l + 2) then sgn e c else !sgn e c := if_pos rfl
  have s1 : s (n + 1) = if away (l + 1) != away l then sgn e c else !sgn e c := by simp [hs]
  have s2 : s (n + 2) = if away (l + 1) != away (l + 2) then !sgn e c else sgn e c := by simp [hs]
  have s02 : s n ≠ s (n + 2) := by
    rw [s0, s2]
    split_ifs <;> simp
  have hf : Numbers id s e e :=
    ⟨he.1, (numbers_self he.1).relabel_eq, fun _ _ _ _ h => h, fun k hk => (hse k (hlt k hk)).symm⟩
  obtain ⟨a1, a2, a3, a4⟩ := without_slid_slid (q := (s c == away (l + 1)) == up)
    he.isPlain hv hc hn
  obtain ⟨f₁, -, -, hr₁, hf₁⟩ := hf.exists_slide (c₁ := n) (c₂ := n + 1) he hv hn
    (fun h => (hlt _ h).false) (fun h => by have := hlt _ h; omega) (by omega) (fun _ => rfl)
    (by rw [s0, hse c hc, l2]) (by rw [s1, hse c hc, l3]) rfl
  have he₁ := he.slide hr₁
  have hnd' : ∀ {k}, k ∈ names (slid up v (l + 1) c n (n + 1) ((s c == away (l + 1)) == up) e) →
      k = n ∨ k = n + 1 ∨ k < n ∧ k ≠ c := fun h =>
    (names_slid h).imp_right fun h => h.imp_right fun h => ⟨hlt _ h.1, h.2⟩
  obtain ⟨f₂, h1, h2, hr₂, hf₂⟩ := hf₁.exists_slide (l := l) (c₁ := c) (c₂ := n + 2)
    (q := !((s c == away (l + 1)) == up)) (away := away) he₁ hv a1
    (fun h => by have := hnd' h; omega) (fun h => by have := hnd' h; omega) (by omega)
    (fun k => (isSome_strandFrom_slid _).symm)
    (by rw [s1, hse c hc]; cases away l <;> cases away (l + 1) <;> simp)
    (by rw [s1, s2]; cases away l <;> cases away (l + 1) <;> cases away (l + 2) <;> simp)
    (by
      rw [s1, hse c hc]
      cases away l <;> cases away (l + 1) <;> cases sgn e c <;> cases up <;> rfl)
  have he₂ := he₁.slide hr₂
  have both : ∀ {up : Bool} {d : Diagram Bool}, Adjacent (legMark up n) (legMark up (n + 2)) d →
      Adjacent (pieceMark up n) (pieceMark up (n + 2)) d →
      Adjacent (Mark.over n) (Mark.over (n + 2)) d ∧
        Adjacent (Mark.under n) (Mark.under (n + 2)) d := fun {up _} h h' => by
    cases up
    · exact ⟨h, h'⟩
    · exact ⟨h', h⟩
  obtain ⟨o1, o2⟩ := both a2 a3
  obtain ⟨m1, m2⟩ := o1.elim mem_of_before fun h => (mem_of_before h).symm
  have hr₃ : MoveR2 (slide up v l (f₁ (n + 1)) (slide up v (l + 1) c e)) _ :=
    ⟨f₂ n, List.mem_range.2 (hf₂.lt (Or.inl m1)), f₂ (n + 2), List.mem_range.2 (hf₂.lt (Or.inl m2)),
      fun h => s02 ((hf₂.sgn_eq _ (Or.inl m1)).symm.trans (h.trans (hf₂.sgn_eq _ (Or.inl m2)))),
      o1.imp hf₂.before hf₂.before, o2.imp hf₂.before hf₂.before, rfl⟩
  have he₃ := he₂.moveR2 hr₃
  obtain ⟨f₃, hf₃⟩ := hf₂.without (cs := [n, n + 2])
    (List.forall_mem_cons.2 ⟨Or.inl m1, List.forall_mem_singleton.2 (Or.inl m2)⟩)
  rw [a4] at hf₃
  have hf₃' : Numbers f₃ (sgn e) e _ :=
    ⟨hf₃.valid, hf₃.relabel_eq, hf₃.injOn, fun k hk => (hf₃.sgn_eq k hk).trans (hse k (hlt k hk))⟩
  have h3 := ((isRewritten_of_numbers he.1 hf₃').eqvGen (r := StemMove)
    (fun _ _ h h' h'' => ⟨h, h', h''.imp_right Or.inl⟩) he).2
  have h4 : EqvGen StemMove _ _ := .rel _ _ ⟨he₂, he₃, Or.inr (Or.inr (Or.inr (Or.inl hr₃)))⟩
  exact h3.trans _ _ _ (h4.symm.trans _ _ _ (H _ _ he₁ hv h1 h2).symm)

/-- **The moves with the fourth one at the stems alone generate the isotopy.** -/
theorem eqvGen_stemMove (h : SKTG.Isotopic d d') : EqvGen StemMove d d' := by
  have H : ∀ (up : Bool) (v : ℕ) (l : Leg) (e : Diagram Bool) (c : ℕ), IsDiagram e →
      v < e.vertices.length → c < e.chords.length → NextTo (legMark up c) (End.leg v l) e →
      EqvGen StemMove e (slide up v l c e) := by
    intro up v
    have h0 : ∀ (e : Diagram Bool) (c : ℕ), IsDiagram e → v < e.vertices.length →
        c < e.chords.length → NextTo (legMark up c) (End.leg v 0) e →
        EqvGen StemMove e (slide up v 0 c e) := fun e c he hv hc hn =>
      .rel _ _ ⟨he, he.slide ⟨up, v, List.mem_range.2 hv, 0, c, List.mem_range.2 hc, hn, rfl⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨up, v, hv, c, hc, hn, rfl⟩))))⟩
    have h1 := fun e c he hv hc hn => eqvGen_slide_succ (e := e) (c := c) h0 he hv hc hn
    have h2 := fun e c he hv hc hn => eqvGen_slide_succ (e := e) (c := c) h1 he hv hc hn
    intro l
    fin_cases l
    exacts [h0, h1, h2]
  induction h with
  | rel d d' h =>
    obtain ⟨hd, hd', h | h | h | h | h | ⟨up, v, hv, l, c, hc, hn, rfl⟩⟩ := h
    · exact .rel _ _ ⟨hd, hd', Or.inl h⟩
    · exact .rel _ _ ⟨hd, hd', Or.inr (Or.inl h)⟩
    · exact .rel _ _ ⟨hd, hd', Or.inr (Or.inr (Or.inl h))⟩
    · exact .rel _ _ ⟨hd, hd', Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact .rel _ _ ⟨hd, hd', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
    · exact H up v l d c hd (List.mem_range.1 hv) (List.mem_range.1 hc) hn
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

end RefinedNotions.TrivalentIsotopy
