import Canon.Lemmas.WFoam.ArrowFlowRel

/-!
# Valid representatives of arrow diagrams and the weights of the parts of a diagram

The relations of arrow diagrams and the operations on them only involve valid diagrams, so
the subspace divided out in the space of arrow diagrams consists of combinations of valid
diagrams (`ArrowFlow.ideal_le_validSpan`). Hence every formal combination of diagrams that
represents an arrow diagram on a foam skeleton is a combination of valid diagrams
(`ArrowFlow.valid_of_mk_mem_part`).

Removing some of the arrows of a valid diagram gives a valid diagram of the same class
(`ArrowFlow.valid_removeChords`, `ArrowFlow.cls_removeChords`), and the weight of a valid
diagram is the product of the weights of the two diagrams obtained by keeping the arrows of
a set and by removing them (`ArrowFlow.V_removeChords_mul`). So the weights see the
coproduct of arrow diagrams, which distributes the arrows of a diagram between two copies of
its skeleton, as a product.
-/

namespace WFoamB

open Diagram

namespace ArrowFlow

variable {K : Type*} [Field K]

/-! ### Combinations of valid diagrams -/

/-- The formal combinations of valid diagrams. -/
noncomputable def validSpan (K : Type*) [Field K] : Submodule K (Diagram Unit →₀ K) :=
  Finsupp.supported K K {d | d.Valid}

/-- A formal combination of diagrams is a combination of valid diagrams exactly when every
diagram that occurs in it is valid. -/
theorem mem_validSpan {x : Diagram Unit →₀ K} : x ∈ validSpan K ↔ ∀ d ∈ x.support, d.Valid := by
  unfold validSpan
  rw [Finsupp.mem_supported]
  exact Iff.rfl

/-- A multiple of a valid diagram is a combination of valid diagrams. -/
theorem single_mem_validSpan {d : Diagram Unit} (hd : d.Valid) (c : K) :
    Finsupp.single d c ∈ validSpan K :=
  Finsupp.single_mem_supported K c hd

/-- A formal sum of valid diagrams with integer coefficients is a combination of valid
diagrams. -/
theorem formalSum_mem_validSpan {ts : List (ℤ × Diagram Unit)} (h : ∀ t ∈ ts, t.2.Valid) :
    ArrowRel.formalSum K ts ∈ validSpan K := by
  unfold ArrowRel.formalSum
  refine list_sum_mem fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact single_mem_validSpan (h t ht) _

/-- A linear map given by terms that are valid diagrams takes its values in the combinations
of valid diagrams. -/
theorem termLin_mem_validSpan {ts : Diagram Unit → List (ℤ × Diagram Unit)}
    (h : ∀ d, ∀ t ∈ ts d, t.2.Valid) (x : Diagram Unit →₀ K) : termLin K ts x ∈ validSpan K := by
  unfold termLin
  rw [Finsupp.linearCombination_apply]
  exact Submodule.finsuppSum_mem K _ _ _ fun d _ =>
    Submodule.smul_mem _ _ (formalSum_mem_validSpan (h d))

/-- Every auxiliary operation takes its values in the combinations of valid diagrams. -/
theorem auxLin_mem_validSpan (i : (End ⊕ End ⊕ End) ⊕ Unit) (x : Diagram Unit →₀ K) :
    ArrowSpace.auxLin K i x ∈ validSpan K := by
  rw [auxLin_eq]
  refine termLin_mem_validSpan (fun d t ht => ?_) x
  by_cases hd : d.Valid
  · rw [if_pos hd] at ht
    exact ArrowOp.valid_of_mem_aux hd i ht
  · rw [if_neg hd] at ht
    exact absurd ht List.not_mem_nil

/-- Every wiring diagram takes its values in the combinations of valid diagrams. -/
theorem rewireLin_mem_validSpan {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) (x : Diagram Unit →₀ K) :
    ArrowSpace.rewireLin K W x ∈ validSpan K := by
  rw [rewireLin_eq]
  refine termLin_mem_validSpan (fun d t ht => ?_) x
  by_cases hd : d.Valid
  · rw [if_pos hd, List.mem_singleton] at ht
    rw [ht]
    exact hd.rewire W
  · rw [if_neg hd] at ht
    exact absurd ht List.not_mem_nil

/-- The combinations of valid diagrams are stable under disjoint union with a diagram on
either side, under the action of every wiring diagram and under every auxiliary operation. -/
theorem stable_validSpan : ArrowSpace.Stable K (validSpan K) := by
  refine ⟨fun a x _ => ?_, fun a x _ => ?_, fun ins out W x _ => rewireLin_mem_validSpan W x,
    fun i x _ => auxLin_mem_validSpan i x⟩
  · rw [juxtLin_single]
    refine termLin_mem_validSpan (fun b t ht => ?_) x
    by_cases hab : a.Valid ∧ b.Valid
    · rw [if_pos hab, List.mem_singleton] at ht
      rw [ht]
      exact (valid_juxt_iff_right hab.1 b).2 hab.2
    · rw [if_neg hab] at ht
      exact absurd ht List.not_mem_nil
  · change (ArrowSpace.juxtLin K).flip (Finsupp.single a 1) x ∈ validSpan K
    rw [juxtLin_flip_single]
    refine termLin_mem_validSpan (fun b t ht => ?_) x
    by_cases hab : b.Valid ∧ a.Valid
    · rw [if_pos hab, List.mem_singleton] at ht
      rw [ht]
      exact (valid_juxt_iff_right hab.1 a).2 hab.2
    · rw [if_neg hab] at ht
      exact absurd ht List.not_mem_nil

/-! ### The relations are combinations of valid diagrams -/

/-- In a valid diagram every arrow end that occurs, occurs once. -/
theorem count_marks_of_valid {σ : Type} {d : Diagram σ} (hd : d.Valid) {m : Mark}
    (hm : m ≠ Mark.wen) (hmem : m ∈ d.marks) : d.marks.count m = 1 := by
  have h1 : (d.marks.filter fun x => x ≠ Mark.wen).count m = d.marks.count m :=
    List.count_filter (by simpa using hm)
  have hnd : (d.marks.filter fun x => x ≠ Mark.wen).Nodup :=
    hd.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  have h2 := List.nodup_iff_count_le_one.1 hnd m
  have h3 := List.count_pos_iff.2 hmem
  omega

/-- The tail of every arrow of a valid diagram is one of its marks. -/
theorem over_mem_marks {d : Diagram Unit} (hd : d.Valid) {a : ℕ} (ha : a < d.chords.length) :
    Mark.over a ∈ d.marks :=
  List.mem_of_mem_filter (hd.2.mem_iff.2 (List.mem_flatMap.2
    ⟨a, List.mem_range.2 ha, List.mem_cons_self⟩))

/-- The head of every arrow of a valid diagram is one of its marks. -/
theorem under_mem_marks {d : Diagram Unit} (hd : d.Valid) {a : ℕ} (ha : a < d.chords.length) :
    Mark.under a ∈ d.marks :=
  List.mem_of_mem_filter (hd.2.mem_iff.2 (List.mem_flatMap.2
    ⟨a, List.mem_range.2 ha, List.mem_cons_of_mem _ List.mem_cons_self⟩))

/-- The number of occurrences of a mark in a word in which the mark `m` has been moved next
to the mark `m'`. -/
theorem count_flatMap_reF {m m' : Mark} (hne : m ≠ m') (b : Bool) (x : Mark) (l : List Mark) :
    (l.flatMap (reF m m' b)).count x = if x = m then l.count m' else l.count x := by
  induction l with
  | nil => simp
  | cons e t ih =>
    rw [List.flatMap_cons, List.count_append, ih]
    unfold reF
    by_cases h1 : e = m
    · subst h1
      by_cases hx : x = e
      · subst hx
        simp [hne]
      · simp [hx, Ne.symm hx]
    · by_cases h2 : e = m'
      · subst h2
        by_cases hx : x = m
        · subst hx
          cases b <;> simp [h1, Ne.symm h1] <;> omega
        · by_cases hx' : x = e
          · subst hx'
            cases b <;> simp [h1, Ne.symm h1] <;> omega
          · cases b <;> simp [h1, hx, Ne.symm hx, Ne.symm hx']
      · by_cases hx : x = m
        · subst hx
          simp [h1, h2]
        · by_cases hx' : x = e
          · subst hx'
            simp [h1, h2]
            omega
          · simp [h1, h2, hx, Ne.symm hx']

/-- Moving a mark that occurs once next to another mark that occurs once keeps the marks of a
word up to order. -/
theorem flatMap_reF_perm {l : List Mark} {m m' : Mark} (hne : m ≠ m') (h1 : l.count m = 1)
    (h2 : l.count m' = 1) (b : Bool) : (l.flatMap (reF m m' b)).Perm l := by
  rw [List.perm_iff_count]
  intro x
  rw [count_flatMap_reF hne]
  by_cases hx : x = m
  · rw [if_pos hx, hx, h1, h2]
  · rw [if_neg hx]

/-- In a valid diagram, an arrow end moved next to another arrow end gives a valid diagram. -/
theorem valid_reattach {d : Diagram Unit} (hd : d.Valid) {m m' : Mark} (hne : m ≠ m')
    (hm : m ≠ Mark.wen) (hm' : m' ≠ Mark.wen) (h1 : m ∈ d.marks) (h2 : m' ∈ d.marks)
    (b : Bool) : (ArrowRel.reattach d m m' b).Valid := by
  refine (valid_congr (d := d) (d' := ArrowRel.reattach d m m' b) ?_ rfl ?_ rfl).2 hd
  · rw [reattach_eq, strandEnds_bindMarks]
  · rw [reattach_eq, marks_bindMarks]
    exact flatMap_reF_perm hne (count_marks_of_valid hd hm h1) (count_marks_of_valid hd hm' h2) b

/-- Removing a mark from a word: the other marks are kept in their order. -/
theorem flatMap_rmF (m : Mark) (l : List Mark) :
    l.flatMap (rmF m) = l.filter fun e => decide (e ≠ m) := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons, ih]
    unfold rmF
    by_cases h : e = m
    · simp [h]
    · simp [h]

/-- A mark that occurs once in a word, followed by the other marks of the word, gives the marks
of the word up to order. -/
theorem cons_filter_ne_perm {l : List Mark} {m : Mark} (h : l.count m = 1) :
    (m :: l.filter fun e => decide (e ≠ m)).Perm l := by
  rw [List.perm_iff_count]
  intro x
  by_cases hx : x = m
  · subst hx
    rw [List.count_cons_self, List.count_eq_zero.2 (fun hmem => by
      simpa using (List.mem_filter.1 hmem).2), h]
  · rw [List.count_cons_of_ne (Ne.symm hx), List.count_filter (by simpa using hx)]

/-- In a valid diagram, an arrow end taken from its place and put next to an end of the
skeleton gives a valid diagram. -/
theorem valid_insertAt_rmF {d : Diagram Unit} (hd : d.Valid) {m : Mark} (hm : m ≠ Mark.wen)
    (hmem : m ∈ d.marks) {ε : End} (hε : ∃ s ∈ d.strands, s.1 = ε ∨ s.2.2 = ε) :
    (insertAt ε m (d.bindMarks (rmF m))).Valid := by
  obtain ⟨s₀, hs₀, h0, hR⟩ := exists_strand_at hd hε
  have hmarks : (insertAt ε m (d.bindMarks (rmF m))).marks.Perm
      (m :: (d.bindMarks (rmF m)).marks) := by
    refine marks_insertAt_perm (x := rmS m s₀) (R := (d.strands.erase s₀).map (rmS m)) m
      ((List.perm_cons_erase hs₀).map (rmS m)) h0 fun t ht => ?_
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact hR t' ht'
  refine (valid_congr (d := d) (d' := insertAt ε m (d.bindMarks (rmF m))) ?_ rfl ?_ rfl).2 hd
  · have h : (insertAt ε m (d.bindMarks (rmF m))).strandEnds =
        (d.bindMarks (rmF m)).strandEnds := by
      change List.flatMap _ (List.map (insS ε m) _) = List.flatMap _ _
      rw [List.flatMap_map]
      exact List.flatMap_congr fun s _ => by rw [insS_fst, insS_snd]
    rw [h, strandEnds_bindMarks]
  · refine hmarks.trans ?_
    rw [marks_bindMarks, flatMap_rmF]
    exact cons_filter_ne_perm (count_marks_of_valid hd hm hmem)

/-- Exchanging two neighbouring marks in the words of a valid diagram gives a valid diagram. -/
theorem valid_mapWords_swapAdj {d : Diagram Unit} (hd : d.Valid) (x y : Mark) :
    (d.mapWords (swapAdj x y)).Valid := by
  refine (valid_congr (d := d) (d' := d.mapWords (swapAdj x y)) ?_ rfl ?_ rfl).2 hd
  · change endsOf (d.strands.map _) = endsOf d.strands
    exact endsOf_map id _ d.strands |>.trans (List.map_id _)
  · exact marks_mapWords_perm (fun w => swapAdj_perm _ _ w) d

/-- The tail and the head of two arrows are different marks. -/
theorem over_ne_under (a b : ℕ) : Mark.over a ≠ Mark.under b := fun h => by
  have := Sum.inl.inj h
  cases this

/-- Every relation of arrow diagrams is a combination of valid diagrams. -/
theorem rel_subset_validSpan (K : Type*) [Field K] (o : Bool) :
    ArrowRel K o ⊆ (validSpan K : Set (Diagram Unit →₀ K)) := by
  have ho : ∀ {a b : ℕ}, a ≠ b → Mark.over a ≠ Mark.over b := fun hab h =>
    hab (Sum.inl.inj (Sum.inl.inj h))
  have hu : ∀ {a b : ℕ}, a ≠ b → Mark.under a ≠ Mark.under b := fun hab h =>
    hab (Sum.inr.inj (Sum.inl.inj h))
  intro r hr
  rw [SetLike.mem_coe]
  unfold ArrowRel at hr
  rcases hr with (((((hr | hr) | hr) | hr) | hr) | hr) | hr
  · obtain ⟨d, d', hd, hd', -, rfl⟩ := hr
    exact Submodule.sub_mem _ (single_mem_validSpan hd 1) (single_mem_validSpan hd' 1)
  · obtain ⟨d, a, b, hd, ha, hb, hab, h⟩ := hr
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    rcases h with rfl | rfl
    · refine formalSum_mem_validSpan fun t ht => ?_
      unfold ArrowRel.tcTerms at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact valid_reattach hd (ho hab) (over_ne_wen a) (over_ne_wen b) (over_mem_marks hd ha')
          (over_mem_marks hd hb') true
      · exact valid_reattach hd (ho hab) (over_ne_wen a) (over_ne_wen b) (over_mem_marks hd ha')
          (over_mem_marks hd hb') false
    · refine formalSum_mem_validSpan fun t ht => ?_
      unfold ArrowRel.fourTTerms at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact valid_reattach hd (over_ne_under b a).symm (under_ne_wen a) (over_ne_wen b)
          (under_mem_marks hd ha') (over_mem_marks hd hb') true
      · exact valid_reattach hd (over_ne_under b a).symm (under_ne_wen a) (over_ne_wen b)
          (under_mem_marks hd ha') (over_mem_marks hd hb') false
      · exact valid_reattach hd (hu hab) (under_ne_wen a) (under_ne_wen b)
          (under_mem_marks hd ha') (under_mem_marks hd hb') true
      · exact valid_reattach hd (hu hab) (under_ne_wen a) (under_ne_wen b)
          (under_mem_marks hd ha') (under_mem_marks hd hb') false
  · obtain ⟨-, d, a, hd, ha, rfl⟩ := hr
    have ha' := Finset.mem_range.1 ha
    refine formalSum_mem_validSpan fun t ht => ?_
    unfold ArrowRel.riTerms at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact valid_reattach hd (over_ne_under a a).symm (under_ne_wen a) (over_ne_wen a)
        (under_mem_marks hd ha') (over_mem_marks hd ha') true
    · exact valid_reattach hd (over_ne_under a a).symm (under_ne_wen a) (over_ne_wen a)
        (under_mem_marks hd ha') (over_mem_marks hd ha') false
  · obtain ⟨d, v, m, hd, hv, hmem, hm, rfl⟩ := hr
    refine formalSum_mem_validSpan fun t ht => ?_
    unfold ArrowRel.viTerms at ht
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
    exact valid_insertAt_rmF hd hm hmem (hd.exists_strand_leg (Finset.mem_range.1 hv) l)
  · obtain ⟨d, k, a, hd, hk, ha, rfl⟩ := hr
    exact single_mem_validSpan (valid_insertAt_rmF hd (under_ne_wen a)
      (under_mem_marks hd (Finset.mem_range.1 ha))
      (hd.exists_strand_cap (Finset.mem_range.1 hk))) 1
  · obtain ⟨-, d, d', hd, hd', -, rfl⟩ := hr
    exact Submodule.sub_mem _ (single_mem_validSpan hd 1) (single_mem_validSpan hd' 1)
  · obtain ⟨-, d, d', hd, hmem, rfl⟩ := hr
    refine Submodule.add_mem _ (single_mem_validSpan hd 1) (single_mem_validSpan ?_ 1)
    unfold ArrowRel.wenTailMoves at hmem
    obtain ⟨c, -, hsome⟩ := List.mem_filterMap.1 hmem
    by_cases hb : Before Mark.wen (Mark.over c) d
    · rw [if_pos hb] at hsome
      cases hsome
      exact valid_mapWords_swapAdj hd _ _
    · rw [if_neg hb] at hsome
      cases hsome

/-- The subspace that is divided out in the space of arrow diagrams consists of combinations
of valid diagrams. -/
theorem ideal_le_validSpan (o : Bool) : ArrowSpace.ideal K o ≤ validSpan K :=
  sInf_le ⟨rel_subset_validSpan K o, stable_validSpan⟩

/-- Every formal combination of arrow diagrams on a skeleton, in a family of subspaces
generated from valid diagrams by the operations, is a combination of valid diagrams. -/
theorem combOn_le_validSpan {S γ κ : Type} (k : γ → S) (G : γ → Diagram Bool)
    (W : (Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) → List S → S)
    (U : κ → S → S) (a : κ → (End ⊕ End ⊕ End) ⊕ Unit)
    (hG : ∀ g, ((G g).mapChords fun _ => ()).Valid) (s : S) (m : ℕ) :
    ArrowSpace.combOn K k G W U a s m ≤ validSpan K := fun _ hx =>
  ArrowSpace.mem_combOn_iff.1 hx (fun _ _ => validSpan K)
    (fun g => single_mem_validSpan (hG g) 1)
    (fun D _ _ _ _ => rewireLin_mem_validSpan D.2.2 _)
    (fun i _ _ _ _ => auxLin_mem_validSpan (a i) _)

/-- The generators of the foams, with their crossings turned into arrows, are valid diagrams. -/
theorem valid_foamGen (g : (Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) ⊕ Unit) :
    ((foamGen g).mapChords fun _ => ()).Valid := by
  revert g
  decide

/-- **Every representative of an arrow diagram on a foam skeleton is a combination of valid
diagrams**: if the class of a formal combination of diagrams lies in the space of arrow
diagrams on a skeleton, then every diagram that occurs in the combination is valid. -/
theorem valid_of_mk_mem_part (o : Bool) (s : (foamSig o).Kind) (m : ℕ) {y : Diagram Unit →₀ K}
    (h : ArrowSpace.mk K o y ∈ ArrowSpace.part K o s m) : ∀ d ∈ y.support, d.Valid := by
  rw [← mem_validSpan]
  have key : ∀ C : Submodule K (Diagram Unit →₀ K), C ≤ validSpan K →
      ArrowSpace.mk K o y ∈ C.map (ArrowSpace.mk K o) → y ∈ validSpan K := by
    intro C hC hy
    obtain ⟨y', hy', he⟩ := hy
    have h1 : y - y' ∈ ArrowSpace.ideal K o := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      exact sub_eq_zero.2 he.symm
    have h2 := Submodule.add_mem _ (ideal_le_validSpan o h1) (hC hy')
    rwa [sub_add_cancel] at h2
  cases o
  · exact key _ (combOn_le_validSpan _ _ _ _ _ valid_foamGen s m) h
  · exact key _ (combOn_le_validSpan _ _ _ _ _ (fun g => valid_foamGen (Sum.inl g)) s m) h

/-! ### Removing arrows from a diagram -/

/-- Removing arrows from a valid diagram leaves a valid diagram. -/
theorem valid_removeChords {d : Diagram Unit} (hd : d.Valid) (cs : List ℕ) :
    (removeChords cs d).Valid := by
  rw [valid_iff]
  refine ⟨?_, hasChords_removeChords (w := []) hd.2 fun x hx => absurd hx List.not_mem_nil⟩
  unfold HasSkeleton
  rw [strandEnds_removeChords]
  exact hd.1

/-- Removing the arrows listed in `cs` removes their ends from the words of the strands and
renames the other arrows; the result has a closed component if and only if the diagram has
one. -/
theorem removeChords_strands (cs : List ℕ) (d : Diagram Unit) : ∃ f : ℕ → ℕ,
    (removeChords cs d).strands = d.strands.map (fun s =>
      (s.1, (s.2.1.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c)).map (Mark.map f),
        s.2.2)) ∧
    ((removeChords cs d).loops = [] ↔ d.loops = []) := by
  unfold removeChords
  obtain ⟨f, h1, h2⟩ := compact_strands
    ((d.setStrands (d.strands.map fun s =>
      (s.1, s.2.1.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c), s.2.2))).setLoops
      (d.loops.map fun w => w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c)))
  refine ⟨f, ?_, ?_⟩
  · rw [h1]
    change List.map _ (List.map _ d.strands) = _
    rw [List.map_map]
    rfl
  · rw [h2]
    change List.map _ (List.map _ d.loops) = [] ↔ _
    rw [List.map_eq_nil_iff, List.map_eq_nil_iff]

/-- The ends of the arrows that are not removed and the wens keep the number of wens of a
word. -/
theorem wenCount_filter_chord (cs : List ℕ) (f : ℕ → ℕ) (w : List Mark) :
    wenCount ((w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c)).map (Mark.map f)) =
      wenCount w := by
  rw [wenCount_map, wenCount_filter _ (decide_eq_true fun c _ e => by cases e)]

/-- Removing arrows from a diagram does not change its class. -/
theorem cls_removeChords (cs : List ℕ) (d : Diagram Unit) :
    cls K (removeChords cs d) = cls K d := by
  obtain ⟨f, hf, -⟩ := removeChords_strands cs d
  exact cls_eq_of_words (strands_eq_map_id d) hf rfl rfl rfl fun w => by
    rw [wenCount_filter_chord, id]

/-- The weight of a word is the product of the weights of two words that share its arrow ends
between them and both keep its wens. -/
theorem wordWt_filter_mul (Γ : K) (p q : Mark → Bool) (hp : p Mark.wen = true)
    (hq : q Mark.wen = true) : ∀ (w : List Mark) (Φ : K),
    (∀ x ∈ w, x ≠ Mark.wen → p x = !q x) →
      wordWt Φ Γ (w.filter p) * wordWt Φ Γ (w.filter q) = wordWt Φ Γ w
  | [], Φ, _ => by simp
  | m :: t, Φ, h => by
    have ht : ∀ x ∈ t, x ≠ Mark.wen → p x = !q x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · have hm := h _ List.mem_cons_self (over_ne_wen c)
      cases hqc : q (Mark.over c)
      · rw [hqc] at hm
        rw [List.filter_cons_of_pos (by simpa using hm), List.filter_cons_of_neg (by simp [hqc]),
          wordWt_over, wordWt_over, mul_assoc, wordWt_filter_mul Γ p q hp hq t Φ ht]
      · rw [hqc] at hm
        rw [List.filter_cons_of_neg (by simpa using hm), List.filter_cons_of_pos hqc,
          wordWt_over, wordWt_over, mul_left_comm, wordWt_filter_mul Γ p q hp hq t Φ ht]
    · have hm := h _ List.mem_cons_self (under_ne_wen c)
      cases hqc : q (Mark.under c)
      · rw [hqc] at hm
        rw [List.filter_cons_of_pos (by simpa using hm), List.filter_cons_of_neg (by simp [hqc]),
          wordWt_under, wordWt_under, mul_assoc, wordWt_filter_mul Γ p q hp hq t Φ ht]
      · rw [hqc] at hm
        rw [List.filter_cons_of_neg (by simpa using hm), List.filter_cons_of_pos hqc,
          wordWt_under, wordWt_under, mul_left_comm, wordWt_filter_mul Γ p q hp hq t Φ ht]
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hq, wordWt_wen, wordWt_wen,
        wordWt_wen, wordWt_filter_mul Γ p q hp hq t (-Φ) ht]

open Classical in
/-- The weight of a diagram with the strands, as seen by flows, of a second diagram: the
conditions on the flow can be read on the second diagram. -/
theorem V_eq_ite_of_keys {θ : End → K × K} {d d' : Diagram Unit} (hv : d'.Valid ↔ d.Valid)
    (hn : d'.vertices.length = d.vertices.length) (hc : d'.caps = d.caps)
    (hl : d'.loops = [] ↔ d.loops = [])
    (hk : d'.strands.map (key K d'.vertices) = d.strands.map (key K d.vertices)) :
    V θ d' = if d.Valid ∧ d.caps = 0 ∧ d.loops = [] ∧ KirL θ d.vertices.length d.strands ∧
      SFlow θ d.vertices d.strands then SWt θ d'.vertices d'.strands else 0 := by
  have hf : SFlow θ d'.vertices d'.strands ↔ SFlow θ d.vertices d.strands := by
    rw [sflow_iff_keys, sflow_iff_keys, hk]
  have hkir : KirL θ d'.vertices.length d'.strands ↔ KirL θ d.vertices.length d.strands := by
    unfold KirL
    rw [hn, stops_eq_keys (K := K) d'.vertices, stops_eq_keys (K := K) d.vertices, hk]
  unfold V
  exact if_congr (by rw [hv, hc, hl, hkir, hf]) rfl rfl

/-- **The weights are multiplicative for the coproduct.** If the arrows of a valid diagram
are shared between two lists, every arrow in exactly one of them, then the weight of the
diagram is the product of the weights of the two diagrams obtained by removing the arrows of
the one list and of the other. -/
theorem V_removeChords_mul (θ : End → K × K) {d : Diagram Unit} (hd : d.Valid) (cs cs' : List ℕ)
    (h : ∀ c < d.chords.length, (c ∈ cs ↔ c ∉ cs')) :
    V θ (removeChords cs d) * V θ (removeChords cs' d) = V θ d := by
  classical
  obtain ⟨f, hf, hlf⟩ := removeChords_strands cs d
  obtain ⟨g, hg, hlg⟩ := removeChords_strands cs' d
  have hkey : ∀ (cs : List ℕ) (f : ℕ → ℕ),
      (removeChords cs d).strands = d.strands.map (fun s =>
        (s.1, (s.2.1.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c)).map (Mark.map f),
          s.2.2)) →
      (removeChords cs d).strands.map (key K (removeChords cs d).vertices) =
        d.strands.map (key K d.vertices) := by
    intro cs f hf
    rw [hf]
    refine (keys_eq_of_words (K := K) (L := d.strands) (f₁ := id) (f₂ := fun w =>
      (w.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c)).map (Mark.map f)) d.vertices
      fun w => ?_).trans ?_
    · rw [wenCount_filter_chord, id]
    · rw [← strands_eq_map_id d]
  rw [V_eq_ite_of_keys (d := d) ⟨fun _ => hd, fun _ => valid_removeChords hd cs⟩ rfl rfl hlf
      (hkey cs f hf),
    V_eq_ite_of_keys (d := d) ⟨fun _ => hd, fun _ => valid_removeChords hd cs'⟩ rfl rfl hlg
      (hkey cs' g hg)]
  unfold V
  by_cases hC : d.Valid ∧ d.caps = 0 ∧ d.loops = [] ∧ KirL θ d.vertices.length d.strands ∧
      SFlow θ d.vertices d.strands
  · rw [if_pos hC, if_pos hC, if_pos hC, hf, hg]
    change SWt θ d.vertices _ * SWt θ d.vertices _ = _
    unfold SWt
    rw [List.map_map, List.map_map, ← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    change wordWt _ _ (List.map _ _) * wordWt _ _ (List.map _ _) = _
    rw [wordWt_map, wordWt_map]
    refine wordWt_filter_mul _ _ _ (decide_eq_true fun c _ e => by cases e)
      (decide_eq_true fun c _ e => by cases e) _ _ fun x hx hxw => ?_
    have hxm : x ∈ d.marks :=
      List.mem_flatten.2 ⟨s.2.1, List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩), hx⟩
    have hxf : x ∈ (List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c] :=
      hd.2.mem_iff.1 (List.mem_filter.2 ⟨hxm, by simpa using hxw⟩)
    obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 hxf
    have hc' := h c (List.mem_range.1 hc)
    have hch : x.chord = some c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
      rcases hxc with rfl | rfl <;> rfl
    have h1 : (∀ c₁ ∈ cs, x.chord ≠ some c₁) ↔ c ∉ cs := by
      rw [hch]
      exact ⟨fun H hcc => H c hcc rfl, fun H c₁ hc₁ e => H (by cases e; exact hc₁)⟩
    have h2 : (∀ c₁ ∈ cs', x.chord ≠ some c₁) ↔ c ∉ cs' := by
      rw [hch]
      exact ⟨fun H hcc => H c hcc rfl, fun H c₁ hc₁ e => H (by cases e; exact hc₁)⟩
    by_cases hcs : c ∈ cs
    · rw [decide_eq_false (fun H => h1.1 H hcs), decide_eq_true (h2.2 (hc'.1 hcs))]
      rfl
    · rw [decide_eq_true (h1.2 hcs), decide_eq_false (fun H => h2.1 H (by
        by_contra hn
        exact hcs (hc'.2 hn)))]
      rfl
  · rw [if_neg hC, if_neg hC, if_neg hC, mul_zero]

end ArrowFlow

end WFoamB
