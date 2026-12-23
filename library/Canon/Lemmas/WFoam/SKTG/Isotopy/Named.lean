import Canon.Lemmas.WFoam.ChordRel.Closing
import Canon.Lemmas.WFoam.SKTG.Plane.Moves
import Canon.Lemmas.WFoam.Symbol.Relabel
import Canon.Lemmas.WFoam.ToFoamMove

/-!
# Plane diagrams with named crossings

The crossings of a Gauss diagram are numbered from zero without gaps. It is often convenient to name
them otherwise, for instance to keep the numbers of the others when a crossing disappears. Such a
diagram `d`, with a sign `s c` for every name `c`, stands for all the Gauss diagrams that arise by
numbering its crossings, and these are isotopic.

## Main definitions

* `WFoamB.SKTG.Numbers`: a numbering of the crossings.
* `WFoamB.SKTG.Leads`: moves between diagrams with named crossings.

## Main results

* `WFoamB.SKTG.Numbers.isotopic`: two numberings of one diagram are isotopic.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram

/-- Exchanging two crossings twice changes nothing. -/
theorem swapChords_swapChords_relabel {d : Diagram Bool} {f : ℕ → ℕ} {l : List Bool} {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) :
    ((d.relabel f l).swapChords a b).swapChords a b = d.relabel f l := by
  rw [swapChords_relabel, swapChords_relabel]
  congr 1
  · funext c
    split_ifs <;> omega
  · have hlen := length_filterMap_swap ha hb
    refine List.ext_getElem? fun i => ?_
    rw [getElem?_filterMap_swap (by rw [hlen]; exact ha) (by rw [hlen]; exact hb),
      getElem?_filterMap_swap ha hb]
    congr 1
    split_ifs <;> omega

/-- Giving the crossings of a diagram other numbers, the signs carried along, is a sequence of
exchanges of the numbers of two crossings. -/
theorem reflTransGen_renumber_relabel {e : Diagram Bool} (he : e.Valid) {f : ℕ → ℕ} {l : List Bool}
    (h' : (e.relabel f l).Valid) (hl : ∀ c < e.chords.length, l[f c]? = e.chords[c]?) :
    Relation.ReflTransGen Renumber e (e.relabel f l) := by
  suffices H : ∀ (j : ℕ) (f : ℕ → ℕ) (l : List Bool), (∀ c, c + j < e.chords.length → f c = c) →
      (e.relabel f l).Valid → (∀ c < e.chords.length, l[f c]? = e.chords[c]?) →
      Relation.ReflTransGen Renumber e (e.relabel f l) from
    H e.chords.length f l (fun c hc => absurd hc (by omega)) h' hl
  intro j
  induction j with
  | zero =>
    intro f l hf hv hl
    have e' : l = e.chords := by
      refine List.ext_getElem? fun c => ?_
      by_cases hc : c < e.chords.length
      · conv_lhs => rw [← hf c hc]
        exact hl c hc
      · rw [List.getElem?_eq_none (by rw [he.length_relabel hv]; omega),
          List.getElem?_eq_none (Nat.le_of_not_lt hc)]
    subst e'
    rw [relabel_eq_self he hf]
  | succ j ih =>
    intro f l hf hv hl
    by_cases hn : e.chords.length ≤ j
    · exact ih f l (fun c hc => by omega) hv hl
    obtain ⟨a, ha⟩ : ∃ a, a + (j + 1) = e.chords.length := ⟨_, Nat.sub_add_cancel (by omega)⟩
    have hlen := he.length_relabel hv
    have hal : a < l.length := by omega
    have hbl : f a < l.length := by rw [hlen]; exact he.lt_relabel hv (by omega)
    have hv' : ((e.relabel f l).swapChords a (f a)).Valid := hv.swapChords hal hbl
    have hback := swapChords_swapChords_relabel (d := e) (f := f) hal hbl
    rw [swapChords_relabel] at hv' hback
    have hlen' := length_filterMap_swap hal hbl
    refine (ih _ _ (fun c hc => ?_) hv' fun c hc => ?_).tail
      ⟨a, List.mem_range.2 (hlen'.symm ▸ hal), f a, List.mem_range.2 (hlen'.symm ▸ hbl), hback.symm⟩
    · by_cases hca : c = a
      · subst hca
        split_ifs <;> simp_all
      · have hfc : f c = c := hf c (by omega)
        rw [hfc, if_neg hca, if_neg fun he' => hca ?_]
        exact he.injOn_relabel hv (Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))
          (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) (hfc.trans he')
    · have hsw : ∀ i : ℕ, (if (if i = a then f a else if i = f a then a else i) = a then f a
          else if (if i = a then f a else if i = f a then a else i) = f a then a
          else (if i = a then f a else if i = f a then a else i)) = i := by
        intro i
        split_ifs <;> omega
      rw [getElem?_filterMap_swap hal hbl, hsw, hl c hc]

/-- Renumbering the crossings of a plane diagram, the signs carried along, gives an isotopic plane
diagram. -/
theorem isotopic_relabel {e : Diagram Bool} (he : IsDiagram e) {f : ℕ → ℕ} {l : List Bool}
    (h' : (e.relabel f l).Valid) (hl : ∀ c < e.chords.length, l[f c]? = e.chords[c]?) :
    IsDiagram (e.relabel f l) ∧ Isotopic e (e.relabel f l) := by
  have h := reflTransGen_renumber_relabel he.1 h' hl
  generalize e.relabel f l = e' at h ⊢
  induction h with
  | refl => exact ⟨he, .refl _⟩
  | tail _ hr ih =>
    exact ⟨ih.1.renumber hr, ih.2.trans _ _ _ (.rel _ _ ⟨ih.1, ih.1.renumber hr, .inr (.inl hr)⟩)⟩

/-- The names of the crossings of a diagram. -/
def names (d : Diagram Bool) : Set ℕ :=
  {c | Mark.over c ∈ d.marks ∨ Mark.under c ∈ d.marks}

/-- `f` **numbers** the crossings of the diagram `d`, which have names and, under these names, the
signs `s`: with these numbers `d` is the diagram `e`. -/
structure Numbers (f : ℕ → ℕ) (s : ℕ → Bool) (d e : Diagram Bool) : Prop where
  valid : e.Valid
  relabel_eq : d.relabel f e.chords = e
  injOn : Set.InjOn f (names d)
  sgn_eq : ∀ c ∈ names d, sgn e (f c) = s c

variable {f f' : ℕ → ℕ} {s : ℕ → Bool} {d d' d'' e e' : Diagram Bool}

/-- A mark of a diagram belongs to a crossing with a name or is a wen. -/
theorem mark_cases {x : Mark} (hx : x ∈ d.marks) :
    (∃ c ∈ names d, x = Mark.over c ∨ x = Mark.under c) ∨ x = Mark.wen := by
  rcases x with (c | c) | ⟨⟩
  · exact Or.inl ⟨c, Or.inl hx, Or.inl rfl⟩
  · exact Or.inl ⟨c, Or.inr hx, Or.inr rfl⟩
  · exact Or.inr rfl

theorem mem_names {x : Mark} (h : x ∈ d.marks) {c : ℕ} (hc : x.chord = some c) : c ∈ names d := by
  rcases x with (k | k) | ⟨⟩ <;> cases hc
  exacts [Or.inl h, Or.inr h]

theorem chord_legMark (up : Bool) (c : ℕ) : (legMark up c).chord = some c := by
  cases up <;> rfl

theorem chord_pieceMark (up : Bool) (c : ℕ) : (pieceMark up c).chord = some c := by
  cases up <;> rfl

theorem legMark_eq (up : Bool) (c : ℕ) : legMark up c = pieceMark (!up) c := by
  cases up <;> rfl

theorem mark_map_inj (h : Set.InjOn f (names d)) {x y : Mark} (hx : x ∈ d.marks) (hy : y ∈ d.marks)
    (hxy : x.map f = y.map f) : x = y := by
  rcases mark_cases hx with ⟨a, ha, rfl | rfl⟩ | rfl <;>
    rcases mark_cases hy with ⟨b, hb, rfl | rfl⟩ | rfl
  · exact congrArg Mark.over (h ha hb (over_inj hxy))
  · exact absurd hxy (over_ne _ _)
  · exact absurd hxy (over_ne_wen _)
  · exact absurd hxy.symm (over_ne _ _)
  · exact congrArg Mark.under (h ha hb (under_inj hxy))
  · exact absurd hxy (under_ne_wen _)
  · exact absurd hxy.symm (over_ne_wen _)
  · exact absurd hxy.symm (under_ne_wen _)
  · rfl

namespace Numbers

theorem marks_eq (h : Numbers f s d e) : e.marks = d.marks.map (Mark.map f) :=
  (congrArg marks h.relabel_eq).symm.trans (marks_mapMarks _ d)

/-- Different marks stay different. -/
theorem map_inj (h : Numbers f s d e) {x y : Mark} (hx : x ∈ d.marks) (hy : y ∈ d.marks)
    (hxy : x.map f = y.map f) : x = y :=
  mark_map_inj h.injOn hx hy hxy

theorem lt (h : Numbers f s d e) {c : ℕ} (hc : c ∈ names d) : f c < e.chords.length := by
  rcases hc with hc | hc
  · exact h.valid.chord_lt (x := Mark.over (f c)) (h.marks_eq ▸ List.mem_map_of_mem hc) rfl
  · exact h.valid.chord_lt (x := Mark.under (f c)) (h.marks_eq ▸ List.mem_map_of_mem hc) rfl

/-- Every number is the number of a crossing with a name, both of whose passages are there. -/
theorem exists_name (h : Numbers f s d e) {i : ℕ} (hi : i < e.chords.length) :
    ∃ c, Mark.over c ∈ d.marks ∧ Mark.under c ∈ d.marks ∧ f c = i := by
  have h1 := (h.valid.mem_marks hi).1
  have h2 := (h.valid.mem_marks hi).2
  rw [h.marks_eq] at h1 h2
  obtain ⟨x, hx, ex⟩ := List.mem_map.1 h1
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 h2
  rcases mark_cases hx with ⟨a, ha, rfl | rfl⟩ | rfl
  · rcases mark_cases hy with ⟨b, hb, rfl | rfl⟩ | rfl
    · exact absurd ey (over_ne _ _)
    · obtain rfl := h.injOn ha hb ((over_inj ex).trans (under_inj ey).symm)
      exact ⟨a, hx, hy, over_inj ex⟩
    · exact absurd ey.symm (under_ne_wen _)
  · exact absurd ex.symm (over_ne _ _)
  · exact absurd ex.symm (over_ne_wen _)

/-- **Two numberings of a diagram with named crossings are isotopic.** -/
theorem isotopic (h : Numbers f s d e) (h' : Numbers f' s d e') (he : IsDiagram e) :
    IsDiagram e' ∧ Isotopic e e' := by
  set g : ℕ → ℕ := fun i => f' (Function.invFunOn f (names d) i) with hg
  have hgf : ∀ c ∈ names d, g (f c) = f' c := fun c hc =>
    congrArg f' (h.injOn.leftInvOn_invFunOn hc)
  have hr : e.relabel g e'.chords = e' := by
    conv_lhs => rw [← h.relabel_eq]
    conv_rhs => rw [← h'.relabel_eq]
    unfold Diagram.relabel
    rw [reword_reword]
    refine reword_congr (fun w hw => ?_) _
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    rcases mark_cases (mem_marks_of_mem_words hw hx) with ⟨c, hc, rfl | rfl⟩ | rfl
    · exact congrArg Mark.over (hgf c hc)
    · exact congrArg Mark.under (hgf c hc)
    · rfl
  rw [← hr]
  refine isotopic_relabel he (hr ▸ h'.valid) fun i hi => ?_
  obtain ⟨c, hc, -, rfl⟩ := h.exists_name hi
  rw [hgf c (Or.inl hc)]
  have h1 := h.sgn_eq c (Or.inl hc)
  have h2 := h'.sgn_eq c (Or.inl hc)
  unfold sgn at h1 h2
  rw [List.getD_eq_getElem _ _ hi] at h1
  rw [List.getD_eq_getElem _ _ (h'.lt (Or.inl hc))] at h2
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h'.lt (Or.inl hc)), h1, h2]

end Numbers

/-- A valid diagram is numbered by its own numbers. -/
theorem numbers_self (hd : d.Valid) : Numbers id (sgn d) d d := by
  refine ⟨hd, ?_, fun _ _ _ _ h => h, fun _ _ => rfl⟩
  exact relabel_eq_self hd fun _ _ => rfl

/-- The crossings of a numbered diagram may be named otherwise. -/
theorem Numbers.rename (h : Numbers f s d e) {g : ℕ → ℕ} {s' : ℕ → Bool}
    (hg : Set.InjOn g (names d)) (hs : ∀ c ∈ names d, s' (g c) = s c) :
    ∃ f', Numbers f' s' (d.mapMarks (Mark.map g)) e := by
  have hn : ∀ k ∈ names (d.mapMarks (Mark.map g)), ∃ c ∈ names d, g c = k := by
    have key : ∀ z ∈ (d.mapMarks (Mark.map g)).marks, ∀ k, z.chord = some k →
        ∃ c ∈ names d, g c = k := by
      intro z hz k hk
      rw [marks_mapMarks] at hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      rcases mark_cases hy with ⟨c, hc, rfl | rfl⟩ | rfl <;> cases hk <;> exact ⟨c, hc, rfl⟩
    exact fun k hk => hk.elim (fun h => key _ h k rfl) fun h => key _ h k rfl
  set i := Function.invFunOn g (names d) with hi
  have hig : ∀ c ∈ names d, i (g c) = c := fun c hc => hg.leftInvOn_invFunOn hc
  refine ⟨f ∘ i, h.valid, ?_, fun a ha b hb hab => ?_, fun k hk => ?_⟩
  · conv_rhs => rw [← h.relabel_eq]
    rw [mapMarks_eq_reword, Diagram.relabel, Diagram.relabel, reword_reword]
    refine reword_congr (fun w hw => ?_) _
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    rcases mark_cases (mem_marks_of_mem_words hw hx) with ⟨c, hc, rfl | rfl⟩ | rfl
    · exact congrArg (fun k => Mark.over (f k)) (hig c hc)
    · exact congrArg (fun k => Mark.under (f k)) (hig c hc)
    · rfl
  · obtain ⟨a, ha', rfl⟩ := hn a ha
    obtain ⟨b, hb', rfl⟩ := hn b hb
    rw [Function.comp_apply, Function.comp_apply, hig a ha', hig b hb'] at hab
    rw [h.injOn ha' hb' hab]
  · obtain ⟨c, hc, rfl⟩ := hn k hk
    rw [Function.comp_apply, hig c hc, hs c hc]
    exact h.sgn_eq c hc

/-- Forgetting the numbers that no crossing has numbers the crossings. -/
theorem numbers_compact (hd : ∀ c ∈ names d, c < d.chords.length) (hv : (compact d).Valid) :
    ∃ f, Numbers f (sgn d) d (compact d) := by
  have hlt : ∀ x ∈ d.marks, ∀ c, x.chord = some c → c < d.chords.length := fun x hx c hc => by
    rcases mark_cases hx with ⟨k, hk, rfl | rfl⟩ | rfl <;> cases hc <;> exact hd _ hk
  have hu : ∀ c ∈ names d, c ∈ d.usedChords := fun c hc => mem_usedChords.2 ⟨hd c hc, hc⟩
  have hc := compact_eq_kept hlt
  refine ⟨rank d.usedChords, hv, ?_, fun a ha b hb h => rank_injOn _ (hu a ha) (hu b hb) h,
    fun c hc' => ?_⟩
  · rw [hc, chords_kept, Diagram.kept, Diagram.relabel]
    refine reword_congr (fun w hw => ?_) _
    unfold Mark.keep
    rw [List.filter_eq_self.2 fun x hx => ?_]
    rcases mark_cases (mem_marks_of_mem_words hw hx) with ⟨c, hc, rfl | rfl⟩ | rfl
    · exact decide_eq_true (hu c hc)
    · exact decide_eq_true (hu c hc)
    · rfl
  · rw [hc]
    have h1 := getElem?_keptAttrs (hu c hc') (hd c hc')
    unfold sgn
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, chords_kept]
    exact congrArg (fun o => Option.getD o true) h1

/-- The plane diagrams that `d` stands for, with the signs `s`, are isotopic to those that `d'`
stands for. -/
def Leads (s : ℕ → Bool) (d d' : Diagram Bool) : Prop :=
  ∀ f e, Numbers f s d e → IsDiagram e → ∃ f' e', Numbers f' s d' e' ∧ IsDiagram e' ∧ Isotopic e e'

theorem Leads.refl (s : ℕ → Bool) (d : Diagram Bool) : Leads s d d :=
  fun f e h he => ⟨f, e, h, he, .refl _⟩

theorem Leads.trans (h : Leads s d d') (h' : Leads s d' d'') : Leads s d d'' := by
  intro f e hf he
  obtain ⟨f', e', hf', he', h1⟩ := h f e hf he
  obtain ⟨f'', e'', hf'', he'', h2⟩ := h' f' e' hf' he'
  exact ⟨f'', e'', hf'', he'', h1.trans _ _ _ h2⟩

/-- Crossings may be renamed. -/
theorem leads_rename {g : ℕ → ℕ} (hg : Set.InjOn g (names d)) (hs : ∀ k ∈ names d, s (g k) = s k) :
    Leads s d (d.mapMarks (Mark.map g)) := fun _ e hf he => by
  obtain ⟨f', hf'⟩ := hf.rename hg hs
  exact ⟨f', e, hf', he, .refl _⟩

/-- Moves between diagrams with named crossings are isotopies of the numbered diagrams. -/
theorem Leads.isotopic (h : Leads s d d') (hf : Numbers f s d e) (he : IsDiagram e)
    (hf' : Numbers f' s d' e') : IsDiagram e' ∧ Isotopic e e' := by
  obtain ⟨f'', e'', hf'', he'', h1⟩ := h f e hf he
  obtain ⟨h2, h3⟩ := hf''.isotopic hf' he''
  exact ⟨h2, h1.trans _ _ _ h3⟩

end WFoamB.SKTG
