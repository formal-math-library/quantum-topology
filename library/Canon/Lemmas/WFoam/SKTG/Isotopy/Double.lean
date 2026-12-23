import Canon.Lemmas.WFoam.SKTG.Isotopy.Local
import Canon.Lemmas.WFoam.SKTG.Plane.Unzip

/-!
# The unzip of diagrams with named crossings

When an edge is unzipped, a crossing of it with another edge becomes two crossings, and a crossing
of it with itself becomes four. In a diagram with named crossings these get names of their own,
which do not depend on the number of crossings.

## Main definitions

* `WFoamB.SKTG.copyName`: the names of the copies of a crossing.
* `WFoamB.SKTG.unzipNamed`: the unzip of an edge of a diagram with named crossings.

## Main results

* `WFoamB.SKTG.numbers_unzipNamed`: numbering the crossings of this diagram gives the unzip.
-/

namespace WFoamB.SKTG

open WFoamB.Diagram ChordRel

/-- The name of the crossing of two copies of the strands at the crossing `c`; `i` and `j` say
whether the copy of the strand above and of the strand below are the far ones. -/
def copyName (c : ℕ) (i j : Bool) : ℕ :=
  4 * c + 2 * i.toNat + j.toNat

theorem copyName_div (c : ℕ) (i j : Bool) : copyName c i j / 4 = c := by
  cases i <;> cases j <;> simp only [copyName, Bool.toNat] <;> simp <;> omega

theorem copyName_inj {c c' : ℕ} {i i' j j' : Bool} :
    copyName c i j = copyName c' i' j' ↔ c = c' ∧ i = i' ∧ j = j' := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, h₃⟩ => by rw [h₁, h₂, h₃]⟩
  obtain rfl : c = c' := by rw [← copyName_div c i j, h, copyName_div]
  cases i <;> cases i' <;> cases j <;> cases j' <;>
    first | exact ⟨rfl, rfl, rfl⟩ | (simp only [copyName, Bool.toNat] at h; simp at h; try omega)

/-- What a passage through a crossing becomes when the edge with the word `w` is doubled, as in
`WFoamB.SKTG.doubleMark`; `s` are the signs of the crossings. -/
def double (s : ℕ → Bool) (t : Bool) (w : List Mark) (far : Bool) : Mark → List Mark
  | Mark.over c => if Mark.under c ∈ w then
      [Mark.over (copyName c far (s c == t)), Mark.over (copyName c far !(s c == t))]
    else [Mark.over (copyName c far false)]
  | Mark.under c => if Mark.over c ∈ w then
      [Mark.under (copyName c (!(s c == t)) far), Mark.under (copyName c (s c == t) far)]
    else [Mark.under (copyName c false far)]
  | x => [x]

/-- The unzip of the edge from the vertex `v` to the vertex `v'` in a diagram with named
crossings. -/
def unzipNamed (s : ℕ → Bool) (v v' : ℕ) (d : Diagram Bool) : Diagram Bool :=
  let t := d.vertices.getD v true
  let w := edgeWord v d
  (unzipClosing v v' d.ends d.vertices).finish (unzipPre v v' (w.flatMap (double s t w t))
    (w.flatMap (double s t w !t)) ((edgeRest v d).bindMarks (double s t w false)))

variable {f : ℕ → ℕ} {s : ℕ → Bool} {d e : Diagram Bool} {v v' : ℕ}

/-- The number of a copy of a crossing in `WFoamB.SKTG.doubleEdge`. -/
def copyNumber (n : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  f (k / 4) + (if k / 2 % 2 = 1 then n else 0) + if k % 2 = 1 then 2 * n else 0

theorem copyNumber_copyName (n : ℕ) (f : ℕ → ℕ) (c : ℕ) (i j : Bool) :
    copyNumber n f (copyName c i j) = f c + (if i then n else 0) + if j then 2 * n else 0 := by
  unfold copyNumber
  rw [copyName_div]
  have h1 : copyName c i j / 2 % 2 = 1 ↔ i = true := by
    cases i <;> cases j <;> simp only [copyName, Bool.toNat] <;> simp <;> omega
  have h2 : copyName c i j % 2 = 1 ↔ j = true := by
    cases i <;> cases j <;> simp only [copyName, Bool.toNat] <;> simp <;> omega
  simp only [h1, h2]

theorem getD_copyNumber {l : List Bool} {k : ℕ} (h : f (k / 4) < l.length) :
    (l ++ l ++ l ++ l).getD (copyNumber l.length f k) true = l.getD (f (k / 4)) true := by
  unfold copyNumber
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append]
  generalize f (k / 4) = c at h ⊢
  split_ifs <;> first | omega | rfl | (congr 2; omega)

theorem mem_names_relabel {k : ℕ} (hk : k ∈ names d) (f : ℕ → ℕ) (l : List Bool) :
    f k ∈ names (d.relabel f l) := by
  have h : (d.relabel f l).marks = d.marks.map (Mark.map f) := marks_mapMarks _ _
  rw [names, Set.mem_ofPred_eq, h]
  exact hk.imp List.mem_map_of_mem List.mem_map_of_mem

/-- Both passages through a crossing with a name are there. -/
theorem Numbers.over_mem (h : Numbers f s d e) {c : ℕ} (hc : c ∈ names d) :
    Mark.over c ∈ d.marks ∧ Mark.under c ∈ d.marks := by
  obtain ⟨k, h1, h2, hk⟩ := h.exists_name (h.lt hc)
  obtain rfl := h.injOn (Or.inl h1) hc hk
  exact ⟨h1, h2⟩

theorem Numbers.double_map (h : Numbers f s d e) {w : List Mark} (hw : ∀ x ∈ w, x ∈ d.marks)
    (t far : Bool) {x : Mark} (hx : x ∈ d.marks) :
    (double s t w far x).map (Mark.map (copyNumber e.chords.length f)) =
      doubleMark e.chords t (w.map (Mark.map f)) far (x.map f) := by
  have hm : ∀ y ∈ d.marks, y.map f ∈ w.map (Mark.map f) ↔ y ∈ w := fun y hy =>
    ⟨fun hy' => by
      obtain ⟨z, hz, e⟩ := List.mem_map.1 hy'
      exact h.map_inj (hw z hz) hy e ▸ hz, List.mem_map_of_mem⟩
  rcases mark_cases hx with ⟨c, hc, rfl | rfl⟩ | rfl
  · have h1 : Mark.under (f c) ∈ w.map (Mark.map f) ↔ Mark.under c ∈ w := hm _ (h.over_mem hc).2
    have h2 : e.chords.getD (f c) true = s c := h.sgn_eq c hc
    show _ = doubleMark e.chords t _ far (Mark.over (f c))
    have h3 : ∀ i j, (Mark.over (copyName c i j)).map (copyNumber e.chords.length f) =
        Mark.over (f c + (if i then e.chords.length else 0) +
          if j then 2 * e.chords.length else 0) :=
      fun i j => congrArg Mark.over (copyNumber_copyName _ f c i j)
    simp only [double, doubleMark, h1, h2]
    cases s c == t <;> split_ifs <;> simp_all
  · have h1 : Mark.over (f c) ∈ w.map (Mark.map f) ↔ Mark.over c ∈ w := hm _ (h.over_mem hc).1
    have h2 : e.chords.getD (f c) true = s c := h.sgn_eq c hc
    show _ = doubleMark e.chords t _ far (Mark.under (f c))
    have h3 : ∀ i j, (Mark.under (copyName c i j)).map (copyNumber e.chords.length f) =
        Mark.under (f c + (if j then 2 * e.chords.length else 0) +
          if i then e.chords.length else 0) :=
      fun i j => congrArg Mark.under ((copyNumber_copyName _ f c i j).trans (Nat.add_right_comm ..))
    simp only [double, doubleMark, h1, h2]
    cases s c == t <;> split_ifs <;> simp_all
  · rfl

theorem mem_marks_of_mem_edgeWord {x : Mark} (hx : x ∈ edgeWord v d) : x ∈ d.marks := by
  unfold edgeWord at hx
  split at hx
  · rename_i t ht
    exact mem_marks.2 (Or.inl ⟨t, List.mem_of_find?_eq_some ht, hx⟩)
  · simp at hx

theorem mem_marks_of_mem_edgeRest {x : Mark} (hx : x ∈ (edgeRest v d).marks) : x ∈ d.marks := by
  unfold edgeRest at hx
  split at hx
  · rename_i t ht
    exact (mem_marks.1 hx).elim (fun ⟨u, hu, h⟩ =>
      mem_marks.2 (Or.inl ⟨u, List.mem_of_mem_erase hu, h⟩)) fun h => mem_marks.2 (Or.inr h)
  · exact hx

/-- The marks of an unzipped diagram are copies of marks, on the edge or elsewhere. -/
theorem mem_marks_unzipNamed {x : Mark} (hx : x ∈ (unzipNamed s v v' d).marks) :
    (∃ far, ∃ y ∈ edgeWord v d, x ∈ double s (d.vertices.getD v true) (edgeWord v d) far y) ∨
      ∃ y ∈ (edgeRest v d).marks,
        x ∈ double s (d.vertices.getD v true) (edgeWord v d) false y := by
  have h1 := (Closing.marks_finish_perm _ _).subset hx
  have h2 : x ∈ (edgeWord v d).flatMap (double s (d.vertices.getD v true) (edgeWord v d)
      (d.vertices.getD v true)) ++ ((edgeWord v d).flatMap (double s (d.vertices.getD v true)
        (edgeWord v d) !(d.vertices.getD v true)) ++ ((edgeRest v d).bindMarks
          (double s (d.vertices.getD v true) (edgeWord v d) false)).marks) := h1
  rw [marks_bindMarks] at h2
  rcases List.mem_append.1 h2 with h | h
  · exact Or.inl ⟨_, List.mem_flatMap.1 h⟩
  · rcases List.mem_append.1 h with h | h
    · exact Or.inl ⟨_, List.mem_flatMap.1 h⟩
    · exact Or.inr (List.mem_flatMap.1 h)

theorem chord_double {t far : Bool} {w : List Mark} {x y : Mark} (h : x ∈ double s t w far y)
    {k : ℕ} (hk : x.chord = some k) : y.chord = some (k / 4) := by
  rcases y with (c | c) | ⟨⟩
  · change x ∈ double s t w far (Mark.over c) at h
    simp only [double] at h
    split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
      (try rcases h with rfl | rfl) <;> cases hk <;> exact congrArg some (copyName_div ..).symm
  · change x ∈ double s t w far (Mark.under c) at h
    simp only [double] at h
    split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
      (try rcases h with rfl | rfl) <;> cases hk <;> exact congrArg some (copyName_div ..).symm
  · change x ∈ [Mark.wen] at h
    rw [List.mem_singleton] at h
    subst h
    cases hk

theorem names_unzipNamed {k : ℕ} (hk : k ∈ names (unzipNamed s v v' d)) : k / 4 ∈ names d := by
  have key : ∀ x ∈ (unzipNamed s v v' d).marks, x.chord = some k → k / 4 ∈ names d := by
    intro x hx hxk
    rcases mem_marks_unzipNamed hx with ⟨far, y, hy, h⟩ | ⟨y, hy, h⟩
    · have := chord_double h hxk
      exact mem_names (mem_marks_of_mem_edgeWord hy) this
    · have := chord_double h hxk
      exact mem_names (mem_marks_of_mem_edgeRest hy) this
  exact hk.elim (fun h => key _ h rfl) fun h => key _ h rfl

/-- **Numbering the crossings of the unzipped diagram with named crossings gives the unzip.** -/
theorem numbers_unzipNamed (h : Numbers f s d e) (he : IsDiagram e) (hu : UnzipAt v v' e) :
    ∃ f', Numbers f' (fun k => s (k / 4)) (unzipNamed s v v' d) (unzipFrom v e) := by
  have hval := (he.unzipFrom v).1
  rw [unzipFrom_eq hu he.1.1] at hval ⊢
  set t := e.vertices.getD v true with ht
  have hw : edgeWord v e = (edgeWord v d).map (Mark.map f) := by
    conv_lhs => rw [← h.relabel_eq]
    exact edgeWord_reword rfl _ _ _
  have hr : edgeRest v e = (edgeRest v d).relabel f e.chords := by
    conv_lhs => rw [← h.relabel_eq]
    exact edgeRest_reword _ _ _ _
  have ht' : d.vertices.getD v true = t := by
    rw [ht]
    conv_rhs => rw [← h.relabel_eq]
    rfl
  set n := e.chords.length
  set A := (edgeWord v e).flatMap (doubleMark e.chords t (edgeWord v e) t) with hA
  set B := (edgeWord v e).flatMap (doubleMark e.chords t (edgeWord v e) !t) with hB
  set D := (e.bindMarks (doubleMark e.chords t (edgeWord v e) false)).setChords
    (e.chords ++ e.chords ++ e.chords ++ e.chords)
  have hU : unzipped v v' e = (unzipNamed s v v' d).relabel (copyNumber n f) D.chords := by
    change unzipWith v v' A B D = _
    have hs : (D.strandFrom (End.leg v 0)).isSome := by
      show ((e.bindMarks _).strandFrom (End.leg v 0)).isSome
      rw [strandFrom_bindMarks, Option.isSome_map]
      exact hu.isSome
    have hends : d.ends = D.ends := by
      show d.ends = e.ends
      conv_rhs => rw [← h.relabel_eq]
      rfl
    have hvs : d.vertices = D.vertices := by
      show d.vertices = e.vertices
      conv_rhs => rw [← h.relabel_eq]
      rfl
    have hflat : ∀ far, ∀ u : List Mark, (∀ x ∈ u, x ∈ d.marks) →
        (u.map (Mark.map f)).flatMap (doubleMark e.chords t (edgeWord v e) far) =
          (u.flatMap (double s t (edgeWord v d) far)).map (Mark.map (copyNumber n f)) := by
      intro far u hu
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun x hx => ?_
      rw [hw]
      exact (h.double_map (fun _ => mem_marks_of_mem_edgeWord) t far (hu x hx)).symm
    rw [unzipWith_eq hs, Diagram.relabel]
    unfold unzipNamed
    rw [← Closing.finish_reword _ fun u v => List.map_append, ht', hends, hvs]
    refine congrArg (unzipClosing v v' D.ends D.vertices).finish ?_
    have e1 : edgeRest v D = ((edgeRest v d).bindMarks (double s t (edgeWord v d) false)).reword
        (List.map (Mark.map (copyNumber n f))) D.chords := by
      refine (edgeRest_reword (fun u => u.flatMap (doubleMark e.chords t (edgeWord v e) false))
        D.chords v e).trans ?_
      rw [hr, Diagram.relabel, reword_reword, bindMarks_eq_reword, reword_reword]
      exact reword_congr (fun u hu => hflat false u fun x hx =>
        mem_marks_of_mem_edgeRest (mem_marks_of_mem_words hu hx)) _
    have e2 : ∀ far, (edgeWord v e).flatMap (doubleMark e.chords t (edgeWord v e) far) =
        ((edgeWord v d).flatMap (double s t (edgeWord v d) far)).map
          (Mark.map (copyNumber n f)) := fun far =>
      (congrArg (fun u => u.flatMap (doubleMark e.chords t (edgeWord v e) far)) hw).trans
        (hflat far _ fun x => mem_marks_of_mem_edgeWord)
    rw [e1, hA, hB, e2, e2]
    rfl
  have hlt : ∀ k ∈ names (unzipped v v' e), k < (unzipped v v' e).chords.length := fun k hk => by
    obtain ⟨c, hc, a, ha, b, hb, rfl⟩ := (mem_names_unzipped hu he.isPlain).1 hk
    have ha' := ha.trans (Bool.toNat_le _)
    have hb' := hb.trans (Bool.toNat_le _)
    unfold unzipped copyNo
    rw [chords_unzipWith]
    simp only [setChords, chords_mk, List.length_append]
    interval_cases a <;> interval_cases b <;> omega
  obtain ⟨f₀, h₀⟩ := numbers_compact hlt hval
  have hmem : ∀ k ∈ names (unzipNamed s v v' d),
      copyNumber n f k ∈ names (unzipped v v' e) := fun k hk => by
    rw [hU]
    exact mem_names_relabel hk _ _
  refine ⟨f₀ ∘ copyNumber n f, h₀.valid, ?_, fun a ha b hb hab => ?_, fun k hk => ?_⟩
  · conv_rhs => rw [← h₀.relabel_eq]
    rw [hU, Diagram.relabel, Diagram.relabel, Diagram.relabel, reword_reword]
    refine reword_congr (fun w _ => ?_) _
    rw [List.map_map]
    exact List.map_congr_left fun x _ => (Mark.map_map_eq _ _ _).symm
  · have h1 := h₀.injOn (hmem a ha) (hmem b hb) hab
    have h2 := h.lt (names_unzipNamed ha)
    have h3 := h.lt (names_unzipNamed hb)
    unfold copyNumber at h1
    have h4 : f (a / 4) = f (b / 4) ∧ (a / 2 % 2 = 1 ↔ b / 2 % 2 = 1) ∧
        (a % 2 = 1 ↔ b % 2 = 1) := by
      split_ifs at h1 <;> refine ⟨?_, ?_, ?_⟩ <;> omega
    have h5 := h.injOn (names_unzipNamed ha) (names_unzipNamed hb) h4.1
    omega
  · refine (h₀.sgn_eq _ (hmem k hk)).trans ?_
    rw [← h.sgn_eq _ (names_unzipNamed hk)]
    unfold sgn unzipped
    rw [chords_unzipWith]
    exact getD_copyNumber (h.lt (names_unzipNamed hk))

end WFoamB.SKTG
