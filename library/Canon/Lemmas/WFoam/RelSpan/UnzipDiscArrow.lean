import Canon.Lemmas.WFoam.RelSpan.DiscGlue

/-!
# The unzip of a capped edge and the relations between arrows

The unzip of the capped edge that starts at the stem of a vertex
(`WFoamB.ArrowOp.discTerms`), on formal combinations of arrow diagrams, sends the relations TC,
4T and RI and the renumbering of the arrows into the linear span of the relations of arrow
diagrams on foam skeleta.

An arrow end moved next to another one, before it or after it, gives two diagrams whose
unzips differ by the sum of the same differences on the unzipped diagrams
(`WFoamB.ArrowSpace.opLin_discTerms_reattach_sub`): the terms in which the two ends lie on
different copies of the edge cancel.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The formal combination of two diagrams with the signs `1` and `-1`. -/
theorem formalSum_pair (x y : Diagram Unit) :
    ArrowRel.formalSum K [(1, x), (-1, y)] = Finsupp.single x 1 - Finsupp.single y 1 := by
  simp [ArrowRel.formalSum, sub_eq_add_neg]

/-- The formal combination of four diagrams with the signs `1`, `-1`, `1` and `-1`. -/
theorem formalSum_four (x y z u : Diagram Unit) :
    ArrowRel.formalSum K [(1, x), (-1, y), (1, z), (-1, u)] =
      (Finsupp.single x 1 - Finsupp.single y 1) + (Finsupp.single z 1 - Finsupp.single u 1) := by
  simp [ArrowRel.formalSum, sub_eq_add_neg, add_assoc]

variable {K}

/-- Moving the mark `m` next to a mark, and then next to the mark `m'`, moves it next to
`m'`. -/
theorem flatMap_reF_reF (m m' m'' : Mark) (β : Bool) (x : Mark) :
    (reF m m'' true x).flatMap (reF m m' β) = reF m m' β x := by
  by_cases h1 : x = m
  · subst h1
    rw [ArrowOp.reF_self, ArrowOp.reF_self]
    rfl
  · by_cases h2 : x = m''
    · subst h2
      rw [ArrowOp.reF_right h1]
      simp only [if_true, List.flatMap_cons, List.flatMap_nil, ArrowOp.reF_self,
        List.nil_append, List.append_nil]
    · rw [ArrowOp.reF_of_ne h1 h2, List.flatMap_singleton]

/-- Moving the mark `m` next to a mark, and then next to the mark `m'`, in a diagram. -/
theorem reattach_bindMarks_reF (Y : Diagram Unit) (m m' m'' : Mark) (β : Bool) :
    ArrowRel.reattach (Y.bindMarks (reF m m'' true)) m m' β = Y.bindMarks (reF m m' β) := by
  rw [reattach_eq, bindMarks_eq_reword, bindMarks_eq_reword, reword_reword, chords_reword,
    bindMarks_eq_reword]
  refine reword_congr (fun w _ => ?_) _
  rw [List.flatMap_assoc]
  exact List.flatMap_congr fun x _ => flatMap_reF_reF m m' m'' β x

/-- On a word without the mark `m'`, moving `m` before `m'` and after `m'` is the same. -/
theorem flatMap_reF_true_eq_false {m m' : Mark} {u : List Mark} (h : m' ∉ u) :
    u.flatMap (reF m m' true) = u.flatMap (reF m m' false) := by
  refine List.flatMap_congr fun x hx => ?_
  by_cases h1 : x = m
  · rw [h1, ArrowOp.reF_self, ArrowOp.reF_self]
  · rw [ArrowOp.reF_of_ne h1 (fun e : x = m' => h (e ▸ hx)),
      ArrowOp.reF_of_ne h1 (fun e : x = m' => h (e ▸ hx))]

variable (K)

/-- The unzip of a capped edge returns unchanged the diagrams in which an arrow end is moved
next to another one, when the edge cannot be unzipped. -/
theorem opLin_discTerms_reattach_of_not {v c : ℕ} {d : Diagram Unit} (hd : d.Valid)
    (hD : ¬DiscUnzippable v c d) {m m' : Mark} (hne : m ≠ m') (hm : m ≠ Mark.wen)
    (hm' : m' ≠ Mark.wen) (h1 : m ∈ d.marks) (h2 : m' ∈ d.marks) (β : Bool) :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single (ArrowRel.reattach d m m' β) 1) =
      Finsupp.single (ArrowRel.reattach d m m' β) 1 :=
  opLin_discTerms_single_of_not K (valid_reattach hd hne hm hm' h1 h2 β) fun h =>
    hD ((discUnzippable_reword (fun w => w.flatMap (reF m m' β)) d.chords v c d).1 h)

/-- An arrow end `m` moved next to another end `m'`, before it or after it, in a valid diagram
in which a capped edge can be unzipped: the difference of the unzips of the two diagrams is
the sum, over the distributions of the marks of the edge other than `m`, of the differences of
the two unzipped diagrams in which `m` is moved next to `m'`; and these diagrams are valid. -/
theorem opLin_discTerms_reattach_sub {v c : ℕ} {d : Diagram Unit} (hd : d.Valid)
    (hD : DiscUnzippable v c d) {w : List Mark}
    (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c)) {m m' : Mark}
    (hne : m ≠ m') (hm : m ≠ Mark.wen) (hm' : m' ≠ Mark.wen) (h1 : m ∈ d.marks)
    (h2 : m' ∈ d.marks) :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single (ArrowRel.reattach d m m' true) 1 -
          Finsupp.single (ArrowRel.reattach d m m' false) 1) =
        ArrowOp.splitSum (fun a b =>
          Finsupp.single ((discUnzipWith v c a b d).bindMarks (reF m m' true)) (1 : K) -
            Finsupp.single ((discUnzipWith v c a b d).bindMarks (reF m m' false)) 1)
          (w.flatMap (rmF m)) ∧
      ∀ p ∈ ArrowOp.splitWord (w.flatMap (rmF m)), ∀ β,
        ((discUnzipWith v c p.1 p.2 d).bindMarks (reF m m' β)).Valid := by
  have hv : ∀ β, (ArrowRel.reattach d m m' β).Valid := valid_reattach hd hne hm hm' h1 h2
  have hDβ : ∀ β, DiscUnzippable v c (ArrowRel.reattach d m m' β) := fun β =>
    (discUnzippable_reword (fun w => w.flatMap (reF m m' β)) d.chords v c d).2 hD
  have hsβ : ∀ β, (ArrowRel.reattach d m m' β).strandFrom (End.leg v 0) =
      some (End.leg v 0, w.flatMap (reF m m' β), End.cap c) := fun β => by
    rw [reattach_eq, bindMarks_eq_reword, strandFrom_reword, hs]
    rfl
  have hU : ∀ β a b, discUnzipWith v c (a.flatMap (reF m m' β)) (b.flatMap (reF m m' β))
      (ArrowRel.reattach d m m' β) = (discUnzipWith v c a b d).bindMarks (reF m m' β) :=
    fun β a b => by
      rw [reattach_eq, bindMarks_eq_reword,
        discUnzipWith_reword (fun w => w.flatMap (reF m m' β)) d.chords
          (fun _ _ => List.flatMap_append), bindMarks_eq_reword, chords_discUnzipWith]
  have hwm : w ∈ d.words :=
    List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, rfl⟩)
  refine ⟨?_, fun p hp β => ?_⟩
  · rw [map_sub, opLin_discTerms_single K (hv true) (hDβ true) (hsβ true),
      opLin_discTerms_single K (hv false) (hDβ false) (hsβ false),
      ArrowOp.splitSum_reF_sub hm hm' hne (fun β a b => Finsupp.single
        (discUnzipWith v c a b (ArrowRel.reattach d m m' β)) (1 : K))
        (hd.count_le_one hwm hm') ?_]
    · refine ArrowOp.splitSum_congr fun p _ => ?_
      simp only [hU]
    · intro hmw a b
      obtain ⟨-, x1, x2, -, hx1, hx2⟩ := exists_of_discUnzippable hD
      obtain ⟨k1, k2⟩ := hd.not_mem_of_mem_strandFrom hs hm' hmw
      have hx1β : ∀ β, (ArrowRel.reattach d m m' β).strandInto (End.leg v 1) =
          some (x1.1, x1.2.1.flatMap (reF m m' β), x1.2.2) := fun β => by
        rw [reattach_eq, bindMarks_eq_reword, strandInto_reword, hx1]
        rfl
      have hx2β : ∀ β, (ArrowRel.reattach d m m' β).strandInto (End.leg v 2) =
          some (x2.1, x2.2.1.flatMap (reF m m' β), x2.2.2) := fun β => by
        rw [reattach_eq, bindMarks_eq_reword, strandInto_reword, hx2]
        rfl
      have hne0 : ∀ {x : Strand} {l : Leg}, l ≠ 0 → d.strandInto (End.leg v l) = some x →
          x ∈ d.strands ∧ x.1 ≠ End.leg v 0 := fun {x l} hl hx => by
        have hxm : x ∈ d.strands := List.mem_of_find?_eq_some hx
        have e : x.2.2 = End.leg v l := by simpa using List.find?_some hx
        refine ⟨hxm, fun e0 => ?_⟩
        have := strandFrom_eq_some (sep2_of_valid hd) hxm e0
        rw [hs] at this
        rw [← Option.some.inj this] at e
        exact leg_ne_cap _ _ _ e.symm
      rw [discUnzipWith_eq (hv true).1 (hsβ true) (hx1β true) (hx2β true),
        discUnzipWith_eq (hv false).1 (hsβ false) (hx1β false) (hx2β false)]
      congr 1
      obtain ⟨-, heT, hvT, hcT, hchT, -⟩ := fields_bindMarks (reF m m' true) d
      obtain ⟨-, heF, hvF, hcF, hchF, -⟩ := fields_bindMarks (reF m m' false) d
      rw [← reattach_eq] at heT hvT hcT hchT heF hvF hcF hchF
      refine discGlue_congr (heT.trans heF.symm) (hvT.trans hvF.symm) (hcT.trans hcF.symm) ?_
        (hchT.trans hchF.symm) ?_ rfl ?_ rfl ?_
      · exact List.map_congr_left fun l hl => flatMap_reF_true_eq_false (k2 l hl)
      · change discRest v (d.strands.map fun s : Strand =>
            (s.1, s.2.1.flatMap (reF m m' true), s.2.2)) =
          discRest v (d.strands.map fun s : Strand =>
            (s.1, s.2.1.flatMap (reF m m' false), s.2.2))
        rw [discRest_map v (g := fun s : Strand => (s.1, s.2.1.flatMap (reF m m' true), s.2.2))
            (fun _ => ⟨rfl, rfl⟩),
          discRest_map v (g := fun s : Strand => (s.1, s.2.1.flatMap (reF m m' false), s.2.2))
            (fun _ => ⟨rfl, rfl⟩)]
        refine List.map_congr_left fun t ht => ?_
        unfold discRest at ht
        obtain ⟨htm, hp⟩ := List.mem_filter.1 ht
        have hp' := (of_decide_eq_true hp).1
        simp only [flatMap_reF_true_eq_false (k1 t htm hp')]
      · obtain ⟨hm1, hn1⟩ := hne0 (by decide : (1 : Leg) ≠ 0) hx1
        exact congrArg (· ++ a) (flatMap_reF_true_eq_false (k1 x1 hm1 hn1))
      · obtain ⟨hm2, hn2⟩ := hne0 (by decide : (2 : Leg) ≠ 0) hx2
        exact congrArg (· ++ b) (flatMap_reF_true_eq_false (k1 x2 hm2 hn2))
  · rw [← hU β]
    exact valid_discUnzipWith (hv β) (hDβ β) (hsβ β)
      (p := (p.1.flatMap (reF m m' β), p.2.flatMap (reF m m' β)))
      (ArrowOp.mem_splitWord_flatMap_reF hm hm' hne β hp)

/-- The unzip of a capped edge sends the relation TC into the span of the relations. -/
theorem opLin_discTerms_tcTerms_mem_span (v c : ℕ) {d : Diagram Unit} {a b : ℕ} (hd : d.Valid)
    (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b) :
    opLin K (ArrowOp.discTerms v c) (ArrowRel.formalSum K (ArrowRel.tcTerms d a b)) ∈
      Submodule.span K (ArrowRel K o) := by
  have hne : Mark.over a ≠ Mark.over b := fun h => hab (over_inj.1 h)
  have h1 := (hd.mem_marks ha).1
  have h2 := (hd.mem_marks hb).1
  have e : ArrowRel.formalSum K (ArrowRel.tcTerms d a b) =
      Finsupp.single (ArrowRel.reattach d (Mark.over a) (Mark.over b) true) 1 -
        Finsupp.single (ArrowRel.reattach d (Mark.over a) (Mark.over b) false) 1 :=
    formalSum_pair K _ _
  by_cases hD : DiscUnzippable v c d
  · obtain ⟨w, -, -, hs, -, -⟩ := exists_of_discUnzippable hD
    obtain ⟨hE, hV⟩ := opLin_discTerms_reattach_sub K hd hD hs hne (over_ne_wen a)
      (over_ne_wen b) h1 h2
    rw [e, hE]
    refine ArrowOp.splitSum_mem fun p hp => ?_
    have hch : ((discUnzipWith v c p.1 p.2 d).bindMarks
        (reF (Mark.over a) (Mark.over b) true)).chords = d.chords :=
      chords_discUnzipWith v c p.1 p.2 d
    have hr := formalSum_tcTerms_mem_span K o (hV p hp true) (a := a) (b := b)
      (by rw [hch]; exact ha) (by rw [hch]; exact hb) hab
    rw [show ArrowRel.formalSum K (ArrowRel.tcTerms _ a b) = _ from formalSum_pair K _ _,
      reattach_bindMarks_reF, reattach_bindMarks_reF] at hr
    exact hr
  · rw [e, map_sub,
      opLin_discTerms_reattach_of_not K hd hD hne (over_ne_wen a) (over_ne_wen b) h1 h2,
      opLin_discTerms_reattach_of_not K hd hD hne (over_ne_wen a) (over_ne_wen b) h1 h2, ← e]
    exact formalSum_tcTerms_mem_span K o hd ha hb hab

/-- The unzip of a capped edge sends the relation RI into the span of the relations. -/
theorem opLin_discTerms_riTerms_mem_span (v c : ℕ) {d : Diagram Unit} {a : ℕ} (hd : d.Valid)
    (ha : a < d.chords.length) :
    opLin K (ArrowOp.discTerms v c) (ArrowRel.formalSum K (ArrowRel.riTerms d a)) ∈
      Submodule.span K (ArrowRel K o) := by
  have hne : Mark.under a ≠ Mark.over a := under_ne_over a a
  have h1 := (hd.mem_marks ha).2
  have h2 := (hd.mem_marks ha).1
  have e : ArrowRel.formalSum K (ArrowRel.riTerms d a) =
      Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over a) true) 1 -
        Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over a) false) 1 :=
    formalSum_pair K _ _
  by_cases hD : DiscUnzippable v c d
  · obtain ⟨w, -, -, hs, -, -⟩ := exists_of_discUnzippable hD
    obtain ⟨hE, hV⟩ := opLin_discTerms_reattach_sub K hd hD hs hne (under_ne_wen a)
      (over_ne_wen a) h1 h2
    rw [e, hE]
    refine ArrowOp.splitSum_mem fun p hp => ?_
    have hch : ((discUnzipWith v c p.1 p.2 d).bindMarks
        (reF (Mark.under a) (Mark.over a) true)).chords = d.chords :=
      chords_discUnzipWith v c p.1 p.2 d
    have hr := formalSum_riTerms_mem_span K o (hV p hp true) (a := a) (by rw [hch]; exact ha)
    rw [show ArrowRel.formalSum K (ArrowRel.riTerms _ a) = _ from formalSum_pair K _ _,
      reattach_bindMarks_reF, reattach_bindMarks_reF] at hr
    exact hr
  · rw [e, map_sub,
      opLin_discTerms_reattach_of_not K hd hD hne (under_ne_wen a) (over_ne_wen a) h1 h2,
      opLin_discTerms_reattach_of_not K hd hD hne (under_ne_wen a) (over_ne_wen a) h1 h2, ← e]
    exact formalSum_riTerms_mem_span K o hd ha

/-- The unzip of a capped edge sends the relation 4T into the span of the relations. -/
theorem opLin_discTerms_fourTTerms_mem_span (v c : ℕ) {d : Diagram Unit} {a b : ℕ}
    (hd : d.Valid) (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b) :
    opLin K (ArrowOp.discTerms v c) (ArrowRel.formalSum K (ArrowRel.fourTTerms d a b)) ∈
      Submodule.span K (ArrowRel K o) := by
  have hne1 : Mark.under a ≠ Mark.over b := under_ne_over a b
  have hne2 : Mark.under a ≠ Mark.under b := fun h => hab (Sum.inr.inj (Sum.inl.inj h))
  have h1 := (hd.mem_marks ha).2
  have h2 := (hd.mem_marks hb).1
  have h3 := (hd.mem_marks hb).2
  have e : ArrowRel.formalSum K (ArrowRel.fourTTerms d a b) =
      (Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over b) true) 1 -
        Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.over b) false) 1) +
      (Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.under b) true) 1 -
        Finsupp.single (ArrowRel.reattach d (Mark.under a) (Mark.under b) false) 1) :=
    formalSum_four K _ _ _ _
  by_cases hD : DiscUnzippable v c d
  · obtain ⟨w, -, -, hs, -, -⟩ := exists_of_discUnzippable hD
    obtain ⟨hE1, hV⟩ := opLin_discTerms_reattach_sub K hd hD hs hne1 (under_ne_wen a)
      (over_ne_wen b) h1 h2
    obtain ⟨hE2, -⟩ := opLin_discTerms_reattach_sub K hd hD hs hne2 (under_ne_wen a)
      (under_ne_wen b) h1 h3
    rw [e, map_add, hE1, hE2, ← ArrowOp.splitSum_add]
    refine ArrowOp.splitSum_mem fun p hp => ?_
    have hch : ((discUnzipWith v c p.1 p.2 d).bindMarks
        (reF (Mark.under a) (Mark.over b) true)).chords = d.chords :=
      chords_discUnzipWith v c p.1 p.2 d
    have hr := formalSum_fourTTerms_mem_span K o (hV p hp true) (a := a) (b := b)
      (by rw [hch]; exact ha) (by rw [hch]; exact hb) hab
    rw [show ArrowRel.formalSum K (ArrowRel.fourTTerms _ a b) = _ from
        formalSum_four K _ _ _ _,
      reattach_bindMarks_reF, reattach_bindMarks_reF, reattach_bindMarks_reF,
      reattach_bindMarks_reF] at hr
    exact hr
  · rw [e, map_add, map_sub, map_sub,
      opLin_discTerms_reattach_of_not K hd hD hne1 (under_ne_wen a) (over_ne_wen b) h1 h2,
      opLin_discTerms_reattach_of_not K hd hD hne1 (under_ne_wen a) (over_ne_wen b) h1 h2,
      opLin_discTerms_reattach_of_not K hd hD hne2 (under_ne_wen a) (under_ne_wen b) h1 h3,
      opLin_discTerms_reattach_of_not K hd hD hne2 (under_ne_wen a) (under_ne_wen b) h1 h3,
      ← e]
    exact formalSum_fourTTerms_mem_span K o hd ha hb hab

/-- The unzip of a capped edge sends the difference of a diagram and a renumbering of its
arrows into the span of the relations. -/
theorem opLin_discTerms_rename_mem_span (v c : ℕ) {d : Diagram Unit} (f : ℕ → ℕ)
    (hd : d.Valid) (hd' : (d.mapMarks (Mark.map f)).Valid) :
    opLin K (ArrowOp.discTerms v c)
        (Finsupp.single d 1 - Finsupp.single (d.mapMarks (Mark.map f)) 1) ∈
      Submodule.span K (ArrowRel K o) := by
  by_cases hD : DiscUnzippable v c d
  · obtain ⟨w, -, -, hs, -, -⟩ := exists_of_discUnzippable hD
    have hD' : DiscUnzippable v c (d.mapMarks (Mark.map f)) :=
      (discUnzippable_reword (fun w => w.map (Mark.map f)) d.chords v c d).2 hD
    have hs' : (d.mapMarks (Mark.map f)).strandFrom (End.leg v 0) =
        some (End.leg v 0, w.map (Mark.map f), End.cap c) := by
      rw [mapMarks_eq_reword, strandFrom_reword, hs]
      rfl
    have hU : ∀ a b, discUnzipWith v c (a.map (Mark.map f)) (b.map (Mark.map f))
        (d.mapMarks (Mark.map f)) = (discUnzipWith v c a b d).mapMarks (Mark.map f) :=
      fun a b => by
        rw [mapMarks_eq_reword, discUnzipWith_reword (fun w => w.map (Mark.map f)) d.chords
          (fun _ _ => List.map_append), mapMarks_eq_reword, chords_discUnzipWith]
    rw [map_sub, opLin_discTerms_single K hd hD hs, opLin_discTerms_single K hd' hD' hs',
      ArrowOp.splitSum_map, ← ArrowOp.splitSum_sub]
    refine ArrowOp.splitSum_mem fun p hp => ?_
    simp only [hU]
    refine single_sub_single_mem_span_of_rename K o (valid_discUnzipWith hd hD hs hp) f ?_
    rw [← hU]
    exact valid_discUnzipWith hd' hD' hs' (p := (p.1.map (Mark.map f), p.2.map (Mark.map f)))
      (by rw [ArrowOp.splitWord_map]; exact List.mem_map_of_mem hp)
  · have hD' : ¬DiscUnzippable v c (d.mapMarks (Mark.map f)) := fun h =>
      hD ((discUnzippable_reword (fun w => w.map (Mark.map f)) d.chords v c d).1 h)
    rw [map_sub, opLin_discTerms_single_of_not K hd hD, opLin_discTerms_single_of_not K hd' hD']
    exact single_sub_single_mem_span_of_rename K o hd f hd'

end ArrowSpace

end WFoamB
