import Canon.Lemmas.WFoam.EndWens

/-!
# Moving wens along the edges

By the flip relations and W² a valid foam diagram depends, up to these relations, only on the
diagram without its wens, with the effective signs of the crossings, and on the parity of the
number of wens of every word. In the space of arrow diagrams on skeleta with wens this says
that moving wens along the edges multiplies a diagram by `-1` for every tail that is passed by
an odd number of wens.

## Main results

* `WFoamB.Diagram.eqvGen_wenRel_of_strip_eq`.
* `WFoamB.ArrowSpace.of_eq_smul_of_filter_eq`.
-/

namespace WFoamB

open Diagram

/-- The parity of the number of wens of every word. -/
def Diagram.wordParities {σ : Type} (d : Diagram σ) : List ℕ :=
  d.words.map fun u => wenCount u % 2

/-- A word in which no wen is followed by a mark is its word without wens, followed by a wen if
it has one. -/
theorem eq_filter_append_of_no_wen_before : ∀ w : List Mark,
    (∀ x, ¬[Mark.wen, x] <:+: w) →
      w = w.filter (fun x => x ≠ Mark.wen) ++ if wenCount w % 2 = 1 then [Mark.wen] else []
  | [], _ => rfl
  | a :: t, h => by
    by_cases ha : a = Mark.wen
    · subst ha
      cases t with
      | nil => simp [wenCount]
      | cons b t => exact absurd (List.infix_cons_iff.2 (Or.inl (by simp))) (h b)
    · have ih := eq_filter_append_of_no_wen_before t fun x hx =>
        h x (List.infix_cons_iff.2 (Or.inr hx))
      rw [List.filter_cons_of_pos (by simpa using ha),
        show wenCount (a :: t) = wenCount t from List.count_cons_of_ne ha, List.cons_append, ← ih]

namespace Diagram

/-- A valid diagram is carried by flip relations and W² to one in which no wen is followed by a
mark, with the same diagram without wens and the same parities. -/
theorem exists_wens_last : ∀ (n : ℕ) (d : Diagram Bool), d.wenWeight ≤ n → d.Valid →
    ∃ d', Relation.ReflTransGen WenRel d d' ∧ d'.Valid ∧ d'.strip = d.strip ∧
      d'.wordParities = d.wordParities ∧ ∀ w ∈ d'.words, ∀ x, ¬[Mark.wen, x] <:+: w := by
  intro n
  induction n with
  | zero =>
    intro d hn hd
    refine ⟨d, .refl, hd, rfl, rfl, fun w hw x hx => ?_⟩
    obtain ⟨d', -, hlt, -⟩ := exists_wenRel_strip hd hw hx
    omega
  | succ n ih =>
    intro d hn hd
    by_cases h : ∃ w ∈ d.words, ∃ x, [Mark.wen, x] <:+: w
    · obtain ⟨w, hw, x, hx⟩ := h
      obtain ⟨d', hr, hlt, hs, hp⟩ := exists_wenRel_strip hd hw hx
      obtain ⟨d'', hr', hv, hs', hp', hlast⟩ := ih d' (by omega) hr.2.1
      exact ⟨d'', hr'.head hr, hv, hs'.trans hs, hp'.trans hp, hlast⟩
    · exact ⟨d, .refl, hd, rfl, rfl, fun w hw x hx => h ⟨w, hw, x, hx⟩⟩

/-- Two diagrams with the wens last on every word, the same parities and the same diagram
without wens are equal. -/
theorem eq_of_wens_last {a b : Diagram Bool} (ha : ∀ w ∈ a.words, ∀ x, ¬[Mark.wen, x] <:+: w)
    (hb : ∀ w ∈ b.words, ∀ x, ¬[Mark.wen, x] <:+: w) (hp : a.wordParities = b.wordParities)
    (hs : a.strip = b.strip) : a = b := by
  let f : List Mark → List Mark := fun w => w.filter fun x => x ≠ Mark.wen
  have hf : a.mapWords f = (b.mapWords f).setChords a.chords := by
    have := congrArg (Diagram.setChords · a.chords) hs
    exact this
  have hS : a.strands.map (fun s => (s.1, f s.2.1, s.2.2)) =
      b.strands.map fun s => (s.1, f s.2.1, s.2.2) := congrArg Diagram.strands hf
  have hL : a.loops.map f = b.loops.map f := congrArg Diagram.loops hf
  have hlen : a.strands.length = b.strands.length := by
    simpa using congrArg List.length hS
  have hpar : a.strands.map (fun s => wenCount s.2.1 % 2) =
        b.strands.map (fun s => wenCount s.2.1 % 2) ∧
      a.loops.map (fun u => wenCount u % 2) = b.loops.map (fun u => wenCount u % 2) := by
    simp only [wordParities, words, List.map_append, List.map_map] at hp
    exact List.append_inj hp (by simp [hlen])
  have hLe : a.loops = b.loops := by
    refine List.ext_getElem (by simpa using congrArg List.length hL) fun i h1 h2 => ?_
    have e1 := eq_filter_append_of_no_wen_before a.loops[i]
      (ha _ (List.mem_append_right _ (List.getElem_mem h1)))
    have e2 := eq_filter_append_of_no_wen_before b.loops[i]
      (hb _ (List.mem_append_right _ (List.getElem_mem h2)))
    have q1 := List.getElem_of_eq hL (i := i) (by simpa using h1)
    have q2 := List.getElem_of_eq hpar.2 (i := i) (by simpa using h1)
    simp only [List.getElem_map, f] at q1 q2
    rw [e1, e2, q1, q2]
  have hSe : a.strands = b.strands := by
    refine List.ext_getElem hlen fun i h1 h2 => ?_
    have e1 := eq_filter_append_of_no_wen_before a.strands[i].2.1
      (ha _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.getElem_mem h1, rfl⟩)))
    have e2 := eq_filter_append_of_no_wen_before b.strands[i].2.1
      (hb _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.getElem_mem h2, rfl⟩)))
    have q1 := List.getElem_of_eq hS (i := i) (by simpa using h1)
    have q2 := List.getElem_of_eq hpar.1 (i := i) (by simpa using h1)
    simp only [List.getElem_map, f, Prod.mk.injEq] at q1 q2
    refine Prod.ext q1.1 (Prod.ext ?_ q1.2.2)
    rw [e1, e2, q1.2.1, q2]
  have hm : a.marks = b.marks := by
    unfold marks words
    rw [hSe, hLe]
  have hc : a.effSigns = b.effSigns := congrArg Diagram.chords hs
  have hchords : a.chords = b.chords := by
    have hl : a.chords.length = b.chords.length := by
      simpa [effSigns] using congrArg List.length hc
    refine List.ext_getElem hl fun i h1 h2 => ?_
    have := List.getElem_of_eq hc (i := i) (by simpa [effSigns] using h1)
    simp only [effSigns, List.getElem_map, List.getElem_range, hm] at this
    have h3 := (Bool.bne_left_inj).1 this
    rwa [sgn, sgn, getD_eq_getElem_of_lt _ _ h1, getD_eq_getElem_of_lt _ _ h2] at h3
  exact Diagram.ext_of (congrArg Diagram.ends hs :) (congrArg Diagram.vertices hs :)
    (congrArg Diagram.caps hs :) hSe hLe hchords

/-- **Moving wens**: valid diagrams with the same diagram without wens and the same parities
of wens on every word are joined by flip relations and W². -/
theorem eqvGen_wenRel_of_strip_eq {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid)
    (hs : a.strip = b.strip) (hp : a.wordParities = b.wordParities) :
    Relation.EqvGen WenRel a b := by
  obtain ⟨a', hra, -, hsa, hpa, hla⟩ := exists_wens_last _ a le_rfl ha
  obtain ⟨b', hrb, -, hsb, hpb, hlb⟩ := exists_wens_last _ b le_rfl hb
  obtain rfl := eq_of_wens_last hla hlb ((hpa.trans hp).trans hpb.symm)
    ((hsa.trans hs).trans hsb.symm)
  exact .trans _ _ _ (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hra) (.symm _ _ (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ hrb))

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- The signed arrows do not change along the moves of wens. -/
theorem signedArrows_eq_of_eqvGen {a b : Diagram Bool} (h : Relation.EqvGen WenRel a b) :
    signedArrows K a = signedArrows K b := by
  induction h with
  | rel _ _ h => exact signedArrows_eq_of_wenMoveRel K (Or.inl h)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- A diagram with all arrows made positive crossings is valid. -/
theorem valid_mapChords_bool {e : Diagram Unit} (he : e.Valid) :
    (e.mapChords fun _ => true).Valid := by
  refine ⟨he.1, ?_⟩
  rw [show (e.mapChords fun _ => true).chords.length = e.chords.length from List.length_map _]
  exact he.2

/-- An arrow diagram is the signed arrows of itself with all crossings positive. -/
theorem signedArrows_mapChords (e : Diagram Unit) :
    signedArrows K (e.mapChords fun _ => true) = of K false e := by
  have h1 : (e.mapChords fun _ => true).mapChords (fun _ => ()) = e :=
    Diagram.ext_of rfl rfl rfl rfl rfl (by
      change (e.chords.map fun _ => true).map (fun _ => ()) = e.chords
      rw [List.map_map]
      exact List.map_id e.chords)
  have h2 : (e.mapChords fun _ => true).chords.count false = 0 :=
    List.count_eq_zero.2 fun h => by
      obtain ⟨x, -, hx⟩ := List.mem_map.1 h
      cases hx
  rw [signedArrows, h1, h2, pow_zero, one_smul]

/-- **Moving wens in arrow diagrams**: two valid diagrams with the same words up to their wens
and the same parities differ by the sign `-1` for every arrow whose tail has, in the two, numbers
of wens before it of different parity. -/
theorem of_eq_smul_of_filter_eq {e e' : Diagram Unit} (he : e.Valid) (he' : e'.Valid)
    (hf : e.mapWords (fun w => w.filter fun x => x ≠ Mark.wen) =
      e'.mapWords fun w => w.filter fun x => x ≠ Mark.wen)
    (hp : e.wordParities = e'.wordParities) :
    of K false e = (-1 : K) ^ (List.range e.chords.length).countP (fun c =>
      decide (wensBefore c e.marks % 2 = 1) != decide (wensBefore c e'.marks % 2 = 1)) •
        of K false e' := by
  set q : ℕ → Bool := fun c =>
    decide (wensBefore c e.marks % 2 = 1) != decide (wensBefore c e'.marks % 2 = 1) with hq
  set a := e.mapChords fun _ => true
  set b := (e'.mapChords fun _ => true).setChords ((List.range e.chords.length).map fun c => !q c)
    with hbdef
  have hc : e.chords = e'.chords := (congrArg Diagram.chords hf :)
  have hlen : b.chords.length = e.chords.length := by simp [hbdef, setChords]
  have hb : b.Valid := by
    refine ⟨he'.1, ?_⟩
    rw [hlen, hc]
    exact he'.2
  have hbm : b.mapChords (fun _ => ()) = e' :=
    Diagram.ext_of rfl rfl rfl rfl rfl (eq_of_length_eq_unit (by
      change (b.chords.map _).length = _
      rw [List.length_map, hlen, hc]))
  have hs : a.strip = b.strip := by
    refine Diagram.ext_of (congrArg Diagram.ends hf :) (congrArg Diagram.vertices hf :)
      (congrArg Diagram.caps hf :) (congrArg Diagram.strands hf :)
      (congrArg Diagram.loops hf :) ?_
    change a.effSigns = b.effSigns
    unfold effSigns
    rw [hlen, show a.chords.length = e.chords.length from List.length_map _]
    refine List.map_congr_left fun c hc' => ?_
    have h' := List.mem_range.1 hc'
    have ea : sgn a c = true := by
      unfold sgn
      rw [getD_eq_getElem_of_lt _ _ (by
        rw [show a.chords.length = e.chords.length from List.length_map _]; exact h')]
      exact List.getElem_map _
    have eb : sgn b c = !q c := by
      unfold sgn
      rw [getD_eq_getElem_of_lt _ _ (by rwa [hlen])]
      simp [hbdef, setChords]
    rw [ea, eb, show a.marks = e.marks from rfl, show b.marks = e'.marks from rfl, hq]
    simp only
    cases decide (wensBefore c e.marks % 2 = 1) <;>
      cases decide (wensBefore c e'.marks % 2 = 1) <;> rfl
  have h := signedArrows_eq_of_eqvGen K
    (eqvGen_wenRel_of_strip_eq (valid_mapChords_bool he) hb hs hp)
  have hcount : b.chords.count false = (List.range e.chords.length).countP q := by
    change ((List.range e.chords.length).map fun c => !q c).count false = _
    rw [List.count, List.countP_map]
    refine List.countP_congr fun c _ => ?_
    simp
  rw [signedArrows_mapChords] at h
  rw [h, signedArrows, hbm, hcount]

end ArrowSpace

end WFoamB
