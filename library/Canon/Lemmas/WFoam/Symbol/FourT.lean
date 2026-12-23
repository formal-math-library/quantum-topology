import Canon.Lemmas.WFoam.Symbol.Relations

/-!
# The relation 4T on singular foams

The relation 4T holds for singular foams modulo those with one more singular crossing
(`WFoamB.IsFoamData.altClass_fourT_mem`). It comes from the move R3: the two sides of R3 on the
arrow `b`, the arrow `a` and a new arrow that starts next to the tail of `a` differ, when their
three crossings are made singular, by minus the sum of the four terms.
-/

namespace WFoamB

open Diagram

namespace Diagram

/-- One side of R3 over the arrow `b`: the arrow `a` ends next to the tail of `b`, on the side
given by `β`, and a new arrow, numbered last, starts next to the tail of `a` and ends next to
the head of `b`, on the same side. -/
def triangle (a b : ℕ) (β : Bool) (d : Diagram Unit) : Diagram Bool :=
  d.reword (fun w => w.flatMap fun z =>
    if z = Mark.over a then
      (if β then [Mark.over a, Mark.over d.chords.length]
        else [Mark.over d.chords.length, Mark.over a])
    else if z = Mark.under a then []
    else if z = Mark.over b then
      (if β then [Mark.under a, Mark.over b] else [Mark.over b, Mark.under a])
    else if z = Mark.under b then
      (if β then [Mark.under d.chords.length, Mark.under b]
        else [Mark.under b, Mark.under d.chords.length])
    else [z]) (List.replicate (d.chords.length + 1) true)

variable {d : Diagram Unit} {a b : ℕ}

/-- Both sides of R3 are valid. -/
theorem Valid.triangle (hd : d.Valid) (ha : a < d.chords.length) (hb : b < d.chords.length)
    (hab : a ≠ b) (β : Bool) : (d.triangle a b β).Valid := by
  have hoo : Mark.over a ≠ Mark.over b := fun e => hab (Sum.inl.inj (Sum.inl.inj e))
  have huu : Mark.under a ≠ Mark.under b := fun e => hab (Sum.inr.inj (Sum.inl.inj e))
  refine hd.reword_flatMap (k := 1) [Mark.over a, Mark.under a, Mark.over b, Mark.under b]
    ?_ ?_ ?_ ?_ ?_ (List.length_replicate ..)
  · simp [hoo, huu, ArrowFlow.over_ne_under, (ArrowFlow.over_ne_under b a).symm]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [⟨a, ha, Or.inl rfl⟩, ⟨a, ha, Or.inr rfl⟩, ⟨b, hb, Or.inl rfl⟩, ⟨b, hb, Or.inr rfl⟩]
  · simp [(over_ne_wen _).symm, (under_ne_wen _).symm]
  · intro z _ hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  · refine List.perm_iff_count.2 fun z => ?_
    simp only [List.flatMap_cons, List.flatMap_nil, if_true, hoo.symm, huu.symm,
      ArrowFlow.over_ne_under, (ArrowFlow.over_ne_under _ _).symm, if_false, List.append_nil,
      List.range_one, Nat.add_zero]
    cases β <;>
    · simp only [Bool.false_eq_true, if_false, if_true, List.count_append, List.count_cons,
        List.count_nil]
      omega

/-- The two sides of R3 have no more wens than the diagram. -/
theorem wen_mem_triangle {β : Bool} (h : Mark.wen ∈ (d.triangle a b β).marks) :
    Mark.wen ∈ d.marks := by
  refine wen_mem_reword_flatMap (fun z hz => ?_) h
  split_ifs <;> simp [(over_ne_wen _).symm, (under_ne_wen _).symm, Ne.symm hz]

/-- Without the new chord, a diagram with words replaced and all chords positive is the diagram
with the words replaced by their kept letters. -/
theorem kept_range_replicate (d : Diagram Unit) {g g' : Mark → List Mark}
    (h : ∀ z ∈ d.marks, Mark.keep (Finset.range d.chords.length) (g z) = g' z) :
    (d.reword (fun w => w.flatMap g) (List.replicate (d.chords.length + 1) true)).kept
        (Finset.range d.chords.length) =
      (d.reword (fun w => w.flatMap g') d.chords).mapChords fun _ => true := by
  rw [kept_reword_flatMap, reword_flatMap_congr h, List.replicate_succ', keptAttrs_concat,
    if_neg (by simp), List.append_nil,
    keptAttrs_eq_self fun k hk => Finset.mem_range.2 (by simpa using hk)]
  rw [← List.map_const' (l := d.chords) (b := true)]
  rfl

/-- Without the new arrow a side of R3 is a term of 4T at the tail of `b`. -/
theorem kept_triangle (hd : d.Valid) (ha : a < d.chords.length) (hb : b < d.chords.length)
    (hab : a ≠ b) (β : Bool) :
    (d.triangle a b β).kept (Finset.range d.chords.length) =
      (ArrowRel.reattach d (Mark.under a) (Mark.over b) β).mapChords fun _ => true := by
  refine kept_range_replicate d fun z hz => ?_
  rw [Mark.keep_range]
  rcases hd.mark_lt hz with rfl | ⟨k, hk, rfl | rfl⟩
  · simp [(over_ne_wen _).symm, (under_ne_wen _).symm]
  · by_cases h1 : k = a
    · subst h1
      have : ¬ Mark.over k = Mark.over b := fun e => hab (Sum.inl.inj (Sum.inl.inj e))
      cases β <;> simp [ArrowFlow.over_ne_under, hk, this]
    · have h1' : ¬ Mark.over k = Mark.over a := fun e => h1 (Sum.inl.inj (Sum.inl.inj e))
      by_cases h2 : k = b
      · subst h2
        cases β <;> simp [h1', ArrowFlow.over_ne_under, hk, ha]
      · have h2' : ¬ Mark.over k = Mark.over b := fun e => h2 (Sum.inl.inj (Sum.inl.inj e))
        simp [h1', h2', ArrowFlow.over_ne_under, hk]
  · by_cases h1 : k = a
    · subst h1
      simp [(ArrowFlow.over_ne_under _ _).symm]
    · have h1' : ¬ Mark.under k = Mark.under a := fun e => h1 (Sum.inr.inj (Sum.inl.inj e))
      by_cases h2 : k = b
      · subst h2
        cases β <;> simp [h1', (ArrowFlow.over_ne_under _ _).symm, hk]
      · have h2' : ¬ Mark.under k = Mark.under b := fun e => h2 (Sum.inr.inj (Sum.inl.inj e))
        simp [h1', h2', (ArrowFlow.over_ne_under _ _).symm, hk]

/-- With the new arrow in place of `a` a side of R3 is a term of 4T at the head of `b`. -/
theorem kept_swapChords_triangle (hd : d.Valid) (ha : a < d.chords.length)
    (hb : b < d.chords.length) (hab : a ≠ b) (β : Bool) :
    ((d.triangle a b β).swapChords a d.chords.length).kept (Finset.range d.chords.length) =
      (ArrowRel.reattach d (Mark.under a) (Mark.under b) β).mapChords fun _ => true := by
  have hl : ((List.range (List.replicate (d.chords.length + 1) true).length).filterMap fun i =>
      (List.replicate (d.chords.length + 1) true)[if i = a then d.chords.length else
        if i = d.chords.length then a else i]?) = List.replicate (d.chords.length + 1) true := by
    refine List.ext_getElem? fun i => ?_
    rw [getElem?_filterMap_swap (by simp; omega) (by simp), List.getElem?_replicate,
      List.getElem?_replicate]
    refine if_congr ?_ rfl rfl
    split_ifs <;> omega
  rw [triangle, swapChords_reword_flatMap, hl]
  refine kept_range_replicate d fun z hz => ?_
  rw [Mark.keep_range]
  rcases hd.mark_lt hz with rfl | ⟨k, hk, rfl | rfl⟩
  · simp [(over_ne_wen _).symm, (under_ne_wen _).symm, Mark.map]
  · by_cases h1 : k = a
    · subst h1
      cases β <;> simp [ArrowFlow.over_ne_under, Mark.map, hk, hk.ne']
    · have h1' : ¬ Mark.over k = Mark.over a := fun e => h1 (Sum.inl.inj (Sum.inl.inj e))
      by_cases h2 : k = b
      · subst h2
        cases β <;> simp [h1', ArrowFlow.over_ne_under, Mark.map, h1, hk.ne, hk]
      · have h2' : ¬ Mark.over k = Mark.over b := fun e => h2 (Sum.inl.inj (Sum.inl.inj e))
        simp [h1', h2', ArrowFlow.over_ne_under, Mark.map, h1, hk.ne, hk]
  · by_cases h1 : k = a
    · subst h1
      simp [(ArrowFlow.over_ne_under _ _).symm]
    · have h1' : ¬ Mark.under k = Mark.under a := fun e => h1 (Sum.inr.inj (Sum.inl.inj e))
      by_cases h2 : k = b
      · subst h2
        cases β <;>
          simp [h1', (ArrowFlow.over_ne_under _ _).symm, Mark.map, h1, hk.ne, hk, ha, ha.ne']
      · have h2' : ¬ Mark.under k = Mark.under b := fun e => h2 (Sum.inr.inj (Sum.inl.inj e))
        simp [h1', h2', (ArrowFlow.over_ne_under _ _).symm, Mark.map, h1, hk.ne, hk]

/-- All crossings of a diagram with some of the crossings of a positive diagram are positive. -/
theorem sgn_kept_replicate (d : Diagram Unit) (φ : List Mark → List Mark) (m : ℕ)
    (S : Finset ℕ) (i : ℕ) : sgn ((d.reword φ (List.replicate m true)).kept S) i = true := by
  unfold sgn
  rw [List.getD_eq_getElem?_getD, chords_kept, chords_reword]
  cases h : (keptAttrs S (List.replicate m true))[i]? with
  | none => rfl
  | some x =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? h)
    obtain ⟨hy', -⟩ := List.mem_filter.1 hy
    exact List.eq_of_mem_replicate (List.fst_mem_of_mem_zipIdx hy')

end Diagram

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {A : Diagram Bool → Prop}
  {K : Type*} [Field K]

/-- Keeping the two arrows that start together on both sides of R3 gives one class, by R3 when
`b` is kept and by OC when it is not. -/
theorem classOf_kept_triangle (hM : ∀ a b, ORel a b → M a b) {d : Diagram Unit} (hd : d.Valid)
    {a b : ℕ} (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b)
    {S : Finset ℕ} (haS : a ∈ S) (hnS : d.chords.length ∈ S) :
    classOf M u ((d.triangle a b true).kept S) = classOf M u ((d.triangle a b false).kept S) := by
  set n := d.chords.length with hn
  have hpos : (d.triangle a b true).Valid := hd.triangle ha hb hab true
  have hneg : (d.triangle a b false).Valid := hd.triangle ha hb hab false
  have hoo : ¬ Mark.over b = Mark.over a := fun e => hab (Sum.inl.inj (Sum.inl.inj e)).symm
  have huu : ¬ Mark.under b = Mark.under a := fun e => hab (Sum.inr.inj (Sum.inl.inj e)).symm
  have hadj : Before (Mark.over a) (Mark.over n) (d.triangle a b true) :=
    before_reword_flatMap (hd.mem_marks ha).1 (by rw [if_pos rfl, if_pos rfl])
  have hbo : Before (Mark.under a) (Mark.over b) (d.triangle a b true) :=
    before_reword_flatMap (hd.mem_marks hb).1 (by
      rw [if_neg hoo, if_neg (ArrowFlow.over_ne_under b a), if_pos rfl, if_pos rfl])
  have hbu : Before (Mark.under n) (Mark.under b) (d.triangle a b true) :=
    before_reword_flatMap (hd.mem_marks hb).2 (by
      rw [if_neg (ArrowFlow.over_ne_under a b).symm, if_neg huu,
        if_neg (ArrowFlow.over_ne_under b b).symm, if_pos rfl, if_pos rfl])
  have hwa : ∀ m ∈ [Mark.over a, Mark.under a], Mark.within S m = true := by simp [haS]
  have hwn : ∀ m ∈ [Mark.over n, Mark.under n], Mark.within S m = true := by simp [hnS]
  have hlt : ∀ k ∈ S, k < n + 1 → rank S k ∈ crossings ((d.triangle a b true).kept S) :=
    fun k hk hkn => List.mem_range.2 (by
      rw [chords_kept, length_keptAttrs]
      exact rank_lt_rank hk (hkn.trans_eq (List.length_replicate ..).symm))
  have hsg : ∀ i, sgn ((d.triangle a b true).kept S) i = true := sgn_kept_replicate _ _ _ S
  by_cases hbS : b ∈ S
  · have e : d.triangle a b false = (((d.triangle a b true).swapMarks (Mark.over a)
        (Mark.over n)).swapMarks (Mark.under a) (Mark.over b)).swapMarks (Mark.under n)
          (Mark.under b) := by
      unfold Diagram.triangle
      rw [← hn, swapMarks_reword_flatMap, swapMarks_reword_flatMap, swapMarks_reword_flatMap]
      refine reword_flatMap_congr fun z hz => ?_
      have hzn : ¬ z = Mark.over n ∧ ¬ z = Mark.under n :=
        ⟨fun e => lt_irrefl n (hd.chord_lt (c := n) hz (by rw [e]; rfl)),
          fun e => lt_irrefl n (hd.chord_lt (c := n) hz (by rw [e]; rfl))⟩
      have hnn : ∀ k, k < n → ¬ Mark.over k = Mark.over n ∧ ¬ Mark.over n = Mark.over k ∧
          ¬ Mark.under k = Mark.under n ∧ ¬ Mark.under n = Mark.under k := fun k hk =>
        ⟨fun e => hk.ne (Sum.inl.inj (Sum.inl.inj e)),
          fun e => hk.ne (Sum.inl.inj (Sum.inl.inj e)).symm,
          fun e => hk.ne (Sum.inr.inj (Sum.inl.inj e)),
          fun e => hk.ne (Sum.inr.inj (Sum.inl.inj e)).symm⟩
      obtain ⟨h1, h2, h3, h4⟩ := hnn a ha
      obtain ⟨h5, h6, h7, h8⟩ := hnn b hb
      by_cases z1 : z = Mark.over a
      · subst z1
        simp [h2, h6, ArrowFlow.over_ne_under, Ne.symm (show _ ≠ _ from hoo)]
      · by_cases z2 : z = Mark.under a
        · subst z2
          simp [(ArrowFlow.over_ne_under _ _).symm]
        · by_cases z3 : z = Mark.over b
          · subst z3
            simp [z1, z2, h5, h3, ArrowFlow.over_ne_under,
              (ArrowFlow.over_ne_under _ _).symm, Ne.symm (show _ ≠ _ from huu)]
          · by_cases z4 : z = Mark.under b
            · subst z4
              simp [z1, z2, z3, h7, h4, (ArrowFlow.over_ne_under _ _).symm]
            · simp [z1, z2, z3, z4, hzn.1, hzn.2]
    have hwb : ∀ m ∈ [Mark.over b, Mark.under b], Mark.within S m = true := by simp [hbS]
    refine classOf_eq (Cong.of M u (hM _ _ ⟨hpos.kept S, hneg.kept S,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rank S a, hlt a haS (by omega),
        rank S n, hlt n hnS (by omega), rank S b, hlt b hbS (by omega), ?_, ?_, ?_, ?_, ?_, ?_,
        ?_⟩))))⟩))
    · exact fun e => hab (rank_injOn S haS hbS e)
    · exact Or.inl (hadj.kept (hwa _ (by simp)) (hwn _ (by simp)))
    · exact Or.inl (hbo.kept (hwa _ (by simp)) (hwb _ (by simp)))
    · exact Or.inl (hbu.kept (hwn _ (by simp)) (hwb _ (by simp)))
    · exact iff_of_true ((hsg _).trans (hsg _).symm) (iff_of_true
        (hbo.kept (hwa _ (by simp)) (hwb _ (by simp)))
        (hbu.kept (hwn _ (by simp)) (hwb _ (by simp))))
    · exact iff_of_true ((hsg _).trans (hsg _).symm) (iff_of_true
        (hadj.kept (hwa _ (by simp)) (hwn _ (by simp)))
        (hbo.kept (hwa _ (by simp)) (hwb _ (by simp))))
    · rw [e, kept_swapMarks _ (hwn _ (by simp)) (hwb _ (by simp)),
        kept_swapMarks _ (hwa _ (by simp)) (hwb _ (by simp)),
        kept_swapMarks _ (hwa _ (by simp)) (hwn _ (by simp))]
      rfl
  · have e : ((d.triangle a b true).swapMarks (Mark.over a) (Mark.over n)).kept S =
        (d.triangle a b false).kept S := by
      unfold Diagram.triangle
      rw [← hn, swapMarks_reword_flatMap, kept_reword_flatMap, kept_reword_flatMap]
      refine reword_flatMap_congr fun z hz => ?_
      have hzn : ¬ z = Mark.over n := fun e => lt_irrefl n (hd.chord_lt (c := n) hz (by rw [e]; rfl))
      have h2 : ¬ Mark.over n = Mark.over a := fun e => ha.ne (Sum.inl.inj (Sum.inl.inj e)).symm
      by_cases z1 : z = Mark.over a
      · subst z1
        simp [h2]
      · by_cases z2 : z = Mark.under a
        · subst z2
          simp [(ArrowFlow.over_ne_under _ _).symm]
        · by_cases z3 : z = Mark.over b
          · subst z3
            have h5 : ¬ Mark.over b = Mark.over n := hzn
            simp [z1, z2, h5, (ArrowFlow.over_ne_under _ _).symm, Mark.keep, hbS, haS]
          · by_cases z4 : z = Mark.under b
            · subst z4
              simp [z1, z2, z3, (ArrowFlow.over_ne_under _ _).symm, Mark.keep, hbS, hnS]
            · simp [z1, z2, z3, z4, hzn]
    refine classOf_eq (Cong.of M u (hM _ _ ⟨hpos.kept S, hneg.kept S,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rank S a, hlt a haS (by omega),
        rank S n, hlt n hnS (by omega), ?_, ?_⟩))))))⟩))
    · exact Or.inl (hadj.kept (hwa _ (by simp)) (hwn _ (by simp)))
    · rw [← e, kept_swapMarks _ (hwa _ (by simp)) (hwn _ (by simp))]
      rfl

/-- 4T, modulo the singular foams with one more singular crossing. -/
theorem IsFoamData.altClass_fourT_mem (h : IsFoamData M u G A) {d : Diagram Unit} {a b : ℕ}
    (hd : d.Valid) (hA : A (d.mapChords fun _ => true)) (ha : a < d.chords.length)
    (hb : b < d.chords.length) (hab : a ≠ b) :
    (altClass K M u ((ArrowRel.reattach d (Mark.under a) (Mark.over b) true).mapChords
          fun _ => true) -
        altClass K M u ((ArrowRel.reattach d (Mark.under a) (Mark.over b) false).mapChords
          fun _ => true)) +
      (altClass K M u ((ArrowRel.reattach d (Mark.under a) (Mark.under b) true).mapChords
          fun _ => true) -
        altClass K M u ((ArrowRel.reattach d (Mark.under a) (Mark.under b) false).mapChords
          fun _ => true)) ∈ singPart K M u A (d.chords.length + 1) := by
  set n := d.chords.length with hn
  set U := (Finset.range n).erase a with hU
  have hv : ∀ β, (d.triangle a b β).Valid := hd.triangle ha hb hab
  have hlen : ∀ β, (d.triangle a b β).chords.length = n + 1 := fun β => List.length_replicate ..
  have h1 : insert a U = Finset.range n := Finset.insert_erase (Finset.mem_range.2 ha)
  have haU : a ∉ U := Finset.notMem_erase _ _
  have hnU : n ∉ U := fun hk => by simp [hU] at hk
  have hrange : insert a (insert n U) = Finset.range (n + 1) := by
    rw [Finset.insert_comm, h1, Finset.range_add_one]
  have e1 : ∀ β, altSum K (keptClass K M u (d.triangle a b β)) (insert a U) =
      altClass K M u ((ArrowRel.reattach d (Mark.under a) (Mark.over b) β).mapChords
        fun _ => true) := fun β => by
    rw [h1, ← altClass_kept (by rw [hlen]; exact Finset.range_subset_range.2 n.le_succ),
      kept_triangle hd ha hb hab]
  have e2 : ∀ β, altSum K (keptClass K M u (d.triangle a b β)) (insert n U) =
      altClass K M u ((ArrowRel.reattach d (Mark.under a) (Mark.under b) β).mapChords
        fun _ => true) := fun β => by
    have hv' : ((d.triangle a b β).swapChords a n).Valid :=
      (hv β).swapChords (by rw [hlen]; omega) (by rw [hlen]; omega)
    have himg : (insert n U).image (fun i => if i = a then n else if i = n then a else i) =
        Finset.range n := by
      rw [Finset.image_insert, if_neg ha.ne', if_pos rfl,
        Finset.image_congr (g := id) fun i hi => ?_, Finset.image_id, h1]
      have hi' := Finset.mem_coe.1 hi
      rw [if_neg fun e : i = a => haU (e ▸ hi'), if_neg fun e : i = n => hnU (e ▸ hi'), id]
    rw [← kept_swapChords_triangle hd ha hb hab, altClass_kept (by
      rw [show ((d.triangle a b β).swapChords a n).chords.length = n + 1 from
        (length_filterMap_swap (by rw [hlen]; omega) (by rw [hlen]; omega)).trans (hlen β)]
      exact Finset.range_subset_range.2 n.le_succ), ← himg]
    refine (altSum_keptClass_relabel h.orel (hv β) hv' (fun k hk => ?_) ?_).symm
    · rw [getElem?_filterMap_swap (by rw [hlen]; omega) (by rw [hlen]; omega)]
      congr 1
      split_ifs <;> omega
    · rw [hlen, ← hrange]
      exact Finset.subset_insert _ _
  have hkey : altClass K M u (d.triangle a b true) - altClass K M u (d.triangle a b false) =
      -((altSum K (keptClass K M u (d.triangle a b true)) (insert a U) -
          altSum K (keptClass K M u (d.triangle a b false)) (insert a U)) +
        (altSum K (keptClass K M u (d.triangle a b true)) (insert n U) -
          altSum K (keptClass K M u (d.triangle a b false)) (insert n U))) := by
    rw [altClass, altClass, hlen, hlen, ← hrange, ← altSum_sub, ← altSum_sub, ← altSum_sub]
    refine altSum_insert_insert_eq ha.ne haU hnU fun S hS => ?_
    have haS : a ∉ S := fun h' => haU (hS h')
    have hnS : n ∉ S := fun h' => hnU (hS h')
    have e : (d.triangle a b true).kept S = (d.triangle a b false).kept S := by
      unfold Diagram.triangle
      rw [← hn, kept_reword_flatMap, kept_reword_flatMap]
      refine reword_flatMap_congr fun z _ => ?_
      split_ifs <;> simp [Mark.keep, List.filter_cons, haS, hnS]
    unfold keptClass
    rw [classOf_kept_triangle h.orel hd ha hb hab (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), sub_self, e, sub_self]
  rw [← e1, ← e1, ← e2, ← e2]
  have hmem := Submodule.neg_mem _ (Submodule.sub_mem _
    (altClass_mem_singPart (K := K) (M := M) (u := u) (hv true)
      (h.adm_mono _ _ hA wen_mem_triangle) (hlen true).ge)
    (altClass_mem_singPart (hv false) (h.adm_mono _ _ hA wen_mem_triangle) (hlen false).ge))
  rwa [hkey, neg_neg] at hmem

end WFoamB
