import Canon.Lemmas.WFoam.ChordRel.Renumber

/-!
# The operations on chord diagrams and the numbers of the vertices

The vertices of a chord diagram on a trivalent graph skeleton are numbered. The numbers are
only labels: the operations with one and with two inputs commute with a renumbering
(`WFoamB.ChordRel.chordUnary_renumber`, `WFoamB.ChordRel.chordBinary_renumber`), and the two
ends of an edge name the same switch and the same unzip
(`WFoamB.ChordRel.chordSwitch_either_end`, `WFoamB.ChordRel.chordUnzip_either_end`). A switch
made twice is the identity (`WFoamB.ChordRel.chordSwitch_twice`).
-/

namespace WFoamB.ChordRel

open Diagram SKTG ArrowFlow ArrowOp ChordSpace

variable {g : ℕ → ℕ}

/-! ### The operations with one input -/

/-- The switch of an edge commutes with a renumbering of the vertices. -/
theorem chordSwitch_renumber (hg : ∀ k, g (g k) = k) {d : Diagram Unit}
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (ε : End) :
    chordSwitch (End.map id g id ε) (d.renumber g id) =
      (chordSwitch ε d).map fun t => (t.1, t.2.renumber g id) := by
  unfold chordSwitch
  rw [strandAt_renumber (map_injective_of_involutive hg), switchWith_renumber hg hlt]
  cases d.strandAt ε <;> rfl

/-- The switch of a closed component commutes with a renumbering of the vertices. -/
theorem chordSwitchLoop_renumber (k : ℕ) (d : Diagram Unit) :
    chordSwitchLoop k (d.renumber g id) =
      (chordSwitchLoop k d).map fun t => (t.1, t.2.renumber g id) := by
  unfold chordSwitchLoop
  rw [show (d.renumber g id).loops = d.loops from rfl, switchLoop_renumber]
  cases d.loops[k]? <;> rfl

/-- The unzip of the edge that starts at a vertex, on a diagram in which two consecutive
vertices have exchanged their numbers: the unzip of the diagram, renumbered. -/
theorem chordUnzipFrom_renumber {d : Diagram Unit} (hd : IsChordDiagram d)
    (hg : IsAdjacentSwap d.vertices.length g) (v : ℕ) :
    ∃ g', (∀ k, g' (g' k) = k) ∧ chordUnzipFrom (g v) (d.renumber g id) =
      (chordUnzipFrom v d).map fun t => (t.1, t.2.renumber g' id) := by
  have hf : Function.Injective (End.map id g id) := hg.map_injective (h := id) fun _ => rfl
  have hlt : ∀ k < d.vertices.length, g k < d.vertices.length := fun k hk => hg.lt hk
  unfold chordUnzipFrom
  rw [show (d.renumber g id).strandFrom (End.leg (g v) 0) = _ from
    strandFrom_renumber hf (End.leg v 0) d]
  cases hs : d.strandFrom (End.leg v 0) with
  | none => exact ⟨g, hg.involutive, rfl⟩
  | some s =>
    obtain ⟨x, w, y⟩ := s
    rcases y with i | ⟨v', l⟩ | c
    · exact ⟨g, hg.involutive, rfl⟩
    swap
    · exact ⟨g, hg.involutive, rfl⟩
    show ∃ g', _ ∧ (if l = 0 ∧ Unzippable (g v) (g v') (d.renumber g id) then _ else _) =
      (if l = 0 ∧ Unzippable v v' d then _ else _ : List (ℤ × Diagram Unit)).map _
    by_cases hu : l = 0 ∧ Unzippable v v' d
    · have hu' : l = 0 ∧ Unzippable (g v) (g v') (d.renumber g id) :=
        ⟨hu.1, (unzippable_renumber hg.involutive hlt v v').2 hu.2⟩
      obtain ⟨rfl, hu⟩ := hu
      have hsm := List.mem_of_find?_eq_some hs
      have hx : x = End.leg v 0 := of_decide_eq_true (List.find?_some (p := fun u : Strand =>
        decide (u.1 = End.leg v 0)) hs)
      subst hx
      have hat : UnzipAt v v' d := ⟨hu, List.mem_map.2 ⟨_, hsm, rfl⟩⟩
      have hv : v < d.vertices.length := lt_of_leg_mem_skeletonEnds
        (hd.1.1.mem_iff.1 (List.mem_flatMap.2 ⟨_, hsm, List.mem_cons_self⟩))
      have hv' : v' < d.vertices.length := lt_of_leg_mem_skeletonEnds
        (hd.1.1.mem_iff.1 (List.mem_flatMap.2 ⟨_, hsm, List.mem_cons_of_mem _ List.mem_cons_self⟩))
      obtain ⟨g', a', -, hE, hT⟩ := hg.exists_pair hv hv' hu.1
      refine ⟨g', a'.involutive, ?_⟩
      rw [if_pos hu', if_pos ⟨rfl, hu⟩, List.map_map]
      exact List.map_congr_left fun p _ =>
        Prod.ext rfl (unzipWith_renumber hd.1.1 hat (wen_not_mem_edgeWord hd v) hf p.1 p.2 hE hT)
    · refine ⟨g, hg.involutive, ?_⟩
      rw [if_neg (fun h => hu ⟨h.1, (unzippable_renumber hg.involutive hlt v v').1 h.2⟩),
        if_neg hu]
      rfl

/-- The unzip commutes with an exchange of the numbers of two consecutive vertices, up to the
renumbering of the vertices that remain. -/
theorem chordUnzip_renumber {d : Diagram Unit} (hd : IsChordDiagram d)
    (hg : IsAdjacentSwap d.vertices.length g) (ε : End) :
    ∃ g', (∀ k, g' (g' k) = k) ∧ chordUnzip (End.map id g id ε) (d.renumber g id) =
      (chordUnzip ε d).map fun t => (t.1, t.2.renumber g' id) := by
  have hf : Function.Injective (End.map id g id) := hg.map_injective (h := id) fun _ => rfl
  have hid : ∃ g', (∀ k, g' (g' k) = k) ∧ [((1 : ℤ), d.renumber g id)] =
      [((1 : ℤ), d)].map fun t => (t.1, t.2.renumber g' id) := ⟨g, hg.involutive, rfl⟩
  rcases ε with i | ⟨v, l⟩ | c
  · exact hid
  swap
  · exact hid
  by_cases hl : l = 0
  swap
  · show ∃ g', _ ∧ (if l = 0 then _ else _ : List (ℤ × Diagram Unit)) =
      (if l = 0 then _ else _ : List (ℤ × Diagram Unit)).map _
    rw [if_neg hl, if_neg hl]
    exact hid
  subst hl
  show ∃ g', _ ∧ chordUnzip (End.leg (g v) 0) (d.renumber g id) =
    (chordUnzip (End.leg v 0) d).map _
  have eF := strandFrom_renumber hf (End.leg v 0) d
  have eI := strandInto_renumber hf (End.leg v 0) d
  rw [show End.map id g id (End.leg v 0) = End.leg (g v) 0 from rfl] at eF eI
  cases hs : d.strandFrom (End.leg v 0) with
  | some s =>
    rw [hs] at eF
    simp only [End.leg] at eF hs
    simpa [chordUnzip, End.leg, eF, hs] using chordUnzipFrom_renumber hd hg v
  | none =>
    rw [hs] at eF
    cases hi : d.strandInto (End.leg v 0) with
    | none =>
      rw [hi] at eI
      simp only [End.leg] at eF eI hs hi
      refine ⟨g, hg.involutive, ?_⟩
      simp [chordUnzip, End.leg, eF, eI, hs, hi]
    | some s =>
      obtain ⟨x, w, y⟩ := s
      rw [hi] at eI
      simp only [End.leg] at eF eI hs hi
      rcases x with i | ⟨v', l'⟩ | c
      · refine ⟨g, hg.involutive, ?_⟩
        simp [chordUnzip, End.leg, eF, eI, hs, hi, End.map]
      swap
      · refine ⟨g, hg.involutive, ?_⟩
        simp [chordUnzip, End.leg, eF, eI, hs, hi, End.map]
      by_cases hl' : l' = 0
      · subst hl'
        simpa [chordUnzip, End.leg, eF, eI, hs, hi, End.map] using chordUnzipFrom_renumber hd hg v'
      · refine ⟨g, hg.involutive, ?_⟩
        simp [chordUnzip, End.leg, eF, eI, hs, hi, End.map, hl']

/-- The operations with one input commute with an exchange of the numbers of two consecutive
vertices: on the renumbered diagram, with the edge renamed, they give the terms of the
operation on the diagram, with the same coefficients and with the vertices renumbered. -/
theorem chordUnary_renumber {d : Diagram Unit} (hd : IsChordDiagram d)
    (hg : IsAdjacentSwap d.vertices.length g) (i : Op₁) :
    ∃ g', (∀ k, g' (g' k) = k) ∧
      chordUnary (Sum.map (Sum.map (End.map id g id) id) (End.map id g id) i) (d.renumber g id) =
        (chordUnary i d).map fun t => (t.1, t.2.renumber g' id) := by
  rcases i with (ε | k) | ε
  · exact ⟨g, hg.involutive, chordSwitch_renumber hg.involutive (fun k hk => hg.lt hk) ε⟩
  · exact ⟨g, hg.involutive, chordSwitchLoop_renumber k d⟩
  · exact chordUnzip_renumber hd hg ε

/-! ### The operations with two inputs -/

variable {g₂ : ℕ → ℕ} {a b : Diagram Unit}

/-- The operations with two inputs commute with renumberings of the vertices of both inputs:
on the renumbered diagrams, with the edge renamed, they give the terms of the operation on the
diagrams, with the vertices renumbered. -/
theorem chordBinary_renumber (ha : IsChordDiagram a) (hb : IsChordDiagram b)
    (hg : ∀ k, g (g k) = k) (hlt : ∀ k < a.vertices.length, g k < a.vertices.length)
    (hg₂ : ∀ k, g₂ (g₂ k) = k) (hlt₂ : ∀ k < b.vertices.length, g₂ k < b.vertices.length)
    (j : Op₂) :
    ∃ G : ℕ → ℕ, (∀ k, G (G k) = k) ∧
      chordBinary (Sum.map (Sum.map (End.map id g id) id)
          (Sum.map id (Prod.map (Sum.map (End.map id g id) id) id)) j)
          (a.renumber g id) (b.renumber g₂ id) =
        (chordBinary j a b).map fun t => (t.1, t.2.renumber G id) := by
  refine ⟨_, juxtMap_involutive hg hlt hg₂ hlt₂, ?_⟩
  unfold chordBinary
  by_cases h : Fits j a b
  · rw [if_pos ((fits_renumber hg hg₂ j).2 h), if_pos h,
      glue_renumber ha.1.1 hb.1.1 hg hlt hg₂ hlt₂ j]
    rfl
  · rw [if_neg fun h' => h ((fits_renumber hg hg₂ j).1 h'), if_neg h]
    rfl

/-! ### The ends of an edge -/

/-- The edge at an end is the one listed with this end. -/
theorem strandAt_of_mem {d : Diagram Unit} (hd : d.HasSkeleton) {s : Strand} (hs : s ∈ d.strands)
    {e : End} (he : e = s.1 ∨ e = s.2.2) : d.strandAt e = some s := by
  have hp : decide (s.1 = e ∨ s.2.2 = e) = true := by
    rcases he with rfl | rfl <;> simp
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨s, hs, hp⟩ : (d.strandAt e).isSome)
  have htp : t.1 = e ∨ t.2.2 = e := of_decide_eq_true (List.find?_some (p := fun u : Strand =>
    decide (u.1 = e ∨ u.2.2 = e)) ht)
  have htm := List.mem_of_find?_eq_some ht
  refine ht.trans (congrArg some ?_)
  rcases he with rfl | rfl <;> rcases htp with h | h
  · exact List.inj_on_of_nodup_map hd.nodup_starts htm hs h
  · exact absurd (List.mem_map.2 ⟨t, htm, h⟩)
      (hd.not_mem_stops (List.mem_map.2 ⟨s, hs, rfl⟩))
  · exact absurd (List.mem_map.2 ⟨s, hs, rfl⟩)
      (hd.not_mem_stops (List.mem_map.2 ⟨t, htm, h⟩))
  · exact List.inj_on_of_nodup_map hd.nodup_stops htm hs h

/-- The two ends of an edge name the same switch. -/
theorem chordSwitch_either_end {d : Diagram Unit} (hd : d.HasSkeleton) {s : Strand}
    (hs : s ∈ d.strands) : chordSwitch s.1 d = chordSwitch s.2.2 d := by
  unfold chordSwitch switchWith Diagram.switch
  rw [strandAt_of_mem hd hs (Or.inl rfl), strandAt_of_mem hd hs (Or.inr rfl)]

/-- The two ends of an edge name the same unzip. -/
theorem chordUnzip_either_end {d : Diagram Unit} (hd : d.HasSkeleton) {s : Strand}
    (hs : s ∈ d.strands) : chordUnzip s.1 d = chordUnzip s.2.2 d := by
  obtain ⟨x, w, y⟩ := s
  have hx : ∀ e, e = x → d.strandFrom e = some (x, w, y) := by
    rintro e rfl
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1
      (strandFrom_isSome_iff.2 (List.mem_map.2 ⟨_, hs, rfl⟩))
    have h : t.1 = e := of_decide_eq_true (List.find?_some (p := fun u : Strand =>
      decide (u.1 = e)) ht)
    rw [ht, List.inj_on_of_nodup_map hd.nodup_starts (List.mem_of_find?_eq_some ht) hs h]
  have hy : ∀ e, e = y → d.strandFrom e = none ∧ d.strandInto e = some (x, w, y) := by
    rintro e rfl
    constructor
    · by_contra h
      exact hd.not_mem_stops (strandFrom_isSome_iff.1 (Option.isSome_iff_ne_none.2 h))
        (List.mem_map.2 ⟨_, hs, rfl⟩)
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1
        (isOut_iff.2 (List.mem_map.2 ⟨_, hs, rfl⟩) : (d.strandInto e).isSome)
      have h : t.2.2 = e := of_decide_eq_true (List.find?_some (p := fun u : Strand =>
        decide (u.2.2 = e)) ht)
      rw [ht, List.inj_on_of_nodup_map hd.nodup_stops (List.mem_of_find?_eq_some ht) hs h]
  have hF := hx x rfl
  obtain ⟨hN, hI⟩ := hy y rfl
  show chordUnzip x d = chordUnzip y d
  rcases x with i | ⟨v, l⟩ | c <;> rcases y with j | ⟨v', l'⟩ | c' <;>
    (try by_cases hl : l = 0) <;> (try by_cases hl' : l' = 0) <;>
    simp_all [chordUnzip, chordUnzipFrom, End.leg]

/-- Switching the signs of the vertices at the same end twice. -/
theorem flipAt_flipAt (e : End) (vs : List Bool) : SKTG.flipAt e (SKTG.flipAt e vs) = vs := by
  rcases e with i | ⟨v, l⟩ | c
  · rfl
  · show (if l = 0 then (if l = 0 then vs else vs.modify v not) else
      (if l = 0 then vs else vs.modify v not).modify v not) = vs
    split_ifs with h
    · rfl
    · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.getElem_modify]
      split_ifs <;> simp
  · rfl

/-- An edge switched twice: the sign of the first switch times the sign of the second is one
and the diagram is the one given. -/
theorem chordSwitch_twice {d : Diagram Unit} (hd : IsChordDiagram d) (ε : End) :
    ∀ t ∈ chordSwitch ε d, ∀ t' ∈ chordSwitch ε t.2, t.1 * t'.1 = 1 ∧ t'.2 = d := by
  cases hs : d.strandAt ε with
  | none =>
    unfold chordSwitch
    rw [hs]
    intro t ht t' ht'
    rw [List.mem_singleton] at ht
    subst ht
    rw [hs, List.mem_singleton] at ht'
    subst ht'
    exact ⟨rfl, rfl⟩
  | some s =>
    have hk : d.HasSkeleton := hd.1.1
    have hsm := List.mem_of_find?_eq_some hs
    have hp : s.1 = ε ∨ s.2.2 = ε := of_decide_eq_true (List.find?_some (p := fun u : Strand =>
      decide (u.1 = ε ∨ u.2.2 = ε)) hs)
    let r : Strand := (s.2.2, s.2.1.reverse, s.1)
    let d₁ : Diagram Unit := Diagram.mk d.ends (SKTG.flipAt s.2.2 (SKTG.flipAt s.1 d.vertices))
      d.caps (d.strands.map fun u => if u = s then r else u) d.loops d.chords
    have e1 : switchWith id ε d = d₁ := by
      unfold switchWith Diagram.switch
      rw [hs]
      exact congrArg (Diagram.mk d.ends _ d.caps (d.strands.map fun u => if u = s then r else u)
        d.loops) (eq_of_length_eq_unit (by simp))
    intro t ht t' ht'
    unfold chordSwitch at ht
    rw [hs] at ht
    simp only [List.mem_singleton] at ht
    subst ht
    rw [e1] at ht'
    have hsk : d₁.HasSkeleton :=
      (IsChordDiagram.setVertices (hd.switch ε) (by
        rw [length_flipAt, length_flipAt, (counts_switch id ε d).2.1]) :
          IsChordDiagram ((d.switch id ε).setVertices
            (SKTG.flipAt s.2.2 (SKTG.flipAt s.1 d.vertices)))).1.1
        |> fun h => by
          rw [← e1]
          unfold switchWith
          rw [hs]
          exact h
    have hm : r ∈ d₁.strands := List.mem_map.2 ⟨s, hsm, if_pos rfl⟩
    have hat : d₁.strandAt ε = some r :=
      strandAt_of_mem hsk hm (by rcases hp with h | h <;> simp [r, ← h])
    unfold chordSwitch at ht'
    simp only [hat, List.mem_singleton] at ht'
    subst ht'
    refine ⟨by simp [r, ← pow_add, ← two_mul, pow_mul], ?_⟩
    have hnot : r ∉ d.strands := fun h =>
      hk.not_mem_stops (List.mem_map.2 ⟨_, h, rfl⟩) (List.mem_map.2 ⟨s, hsm, rfl⟩)
    show switchWith id ε d₁ = d
    unfold switchWith Diagram.switch
    rw [hat]
    show Diagram.mk d.ends (SKTG.flipAt r.2.2 (SKTG.flipAt r.1
        (SKTG.flipAt s.2.2 (SKTG.flipAt s.1 d.vertices)))) d.caps
      ((d.strands.map fun u => if u = s then r else u).map
        fun u => if u = r then (r.2.2, r.2.1.reverse, r.1) else u) d.loops _ =
      Diagram.mk d.ends d.vertices d.caps d.strands d.loops d.chords
    have hv : SKTG.flipAt r.2.2 (SKTG.flipAt r.1
        (SKTG.flipAt s.2.2 (SKTG.flipAt s.1 d.vertices))) = d.vertices := by
      show SKTG.flipAt s.1 (SKTG.flipAt s.2.2
        (SKTG.flipAt s.2.2 (SKTG.flipAt s.1 d.vertices))) = d.vertices
      rw [flipAt_flipAt, flipAt_flipAt]
    have hl : ((d.strands.map fun u => if u = s then r else u).map
        fun u => if u = r then (r.2.2, r.2.1.reverse, r.1) else u) = d.strands := by
      rw [List.map_map]
      refine (List.map_congr_left fun u hu => ?_).trans (List.map_id _)
      simp only [Function.comp_apply, id]
      by_cases h : u = s
      · simp [h, r]
      · rw [if_neg h, if_neg fun (e : u = r) => hnot (by rw [← e]; exact hu)]
    rw [hv, hl]
    exact congrArg (Diagram.mk d.ends d.vertices d.caps d.strands d.loops)
      (eq_of_length_eq_unit (by simp [d₁, Diagram.chords, Diagram.mk]))

end WFoamB.ChordRel
