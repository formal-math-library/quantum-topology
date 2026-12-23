import Canon.Lemmas.WFoam.RelSpan.EdgeGlue
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscWen

/-!
# The unzip of an edge between two vertices and the wen relations on the words

The unzip of an edge from the stem of a vertex to the stem of another vertex
(`WFoamB.ArrowOp.edgeTerms`) sends into the span of the relations of arrow diagrams the
relations that change the words of a diagram: FR for a head and for a tail
(`WFoamB.ArrowSpace.opLin_edgeTerms_swapAdj_under_mem_span`,
`WFoamB.ArrowSpace.opLin_edgeTerms_swapAdj_over_mem_span`) and W²
(`WFoamB.ArrowSpace.opLin_edgeTerms_dropWens_mem_span`).

A wen of the unzipped edge goes to both copies, so a wen that stands immediately before an
arrow end stands immediately before it in every glued diagram, and moving it across the arrow
end commutes with the gluing (`WFoamB.Diagram.edgeGlue_mapWords_swapAdj`): joining two edges
at an end commutes with the move as soon as the arrow end occurs once
(`WFoamB.Diagram.fuse_mapWords_swapAdj`). Two neighbouring wens are neighbours on both copies,
and the glued diagrams of the two sides of W² agree once their wens are cancelled.
-/

namespace WFoamB

open Diagram

namespace ArrowOp

/-- The exchange of two neighbouring letters `x`, `y` of a word made of two words: the two
words are changed separately, as soon as `y` occurs at most once and, if it occurs in the
second word, stands there immediately after `x`. -/
theorem swapAdj_append_of_count_le_one {x y : Mark} {u z : List Mark} (hc : (u ++ z).count y ≤ 1)
    (hz : y ∈ z → [x, y] <:+: z) :
    swapAdj x y (u ++ z) = swapAdj x y u ++ swapAdj x y z := by
  rw [List.count_append] at hc
  by_cases hyz : y ∈ z
  · have hyu : y ∉ u := fun h => by
      have h1 := List.count_pos_iff.2 h
      have h2 := List.count_pos_iff.2 hyz
      omega
    rcases OneArrow.swapAdj_cases x y z with ⟨hn, -⟩ | ⟨p, r, hw, he⟩
    · exact absurd (hz hyz) hn
    · have hyp : y ∉ p := fun h => by
        have h1 := List.count_pos_iff.2 h
        have h2 : 0 < (x :: y :: r).count y :=
          List.count_pos_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hw, List.count_append] at hc
        omega
      rw [ArrowFlow.swapAdj_of_not_mem x y u hyu, he, hw, ← List.append_assoc,
        Mark.swapAdj_append_of_not_mem (u ++ p)
          (fun h => (List.mem_append.1 h).elim hyu hyp) r, List.append_assoc]
  · rw [ArrowFlow.swapAdj_of_not_mem x y z hyz]
    exact swapAdj_append_right x y u z hyz

end ArrowOp

namespace Diagram

variable {σ : Type}

/-! ### Joining two edges and the words -/

/-- Every word of a diagram is a part of a word of the diagram with two edges joined at an
end. -/
theorem exists_infix_words_fuse (ε : End) {d : Diagram σ} {w : List Mark} (hw : w ∈ d.words) :
    ∃ w' ∈ (fuse ε d).words, w <:+: w' := by
  cases hx : d.strandInto ε with
  | none =>
    rw [fuse_of_strandInto_eq_none hx]
    exact ⟨w, hw, List.infix_rfl⟩
  | some x =>
    cases hy : d.strandFrom ε with
    | none =>
      rw [fuse_of_strandFrom_eq_none hy]
      exact ⟨w, hw, List.infix_rfl⟩
    | some y =>
      unfold words at hw
      rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
        by_cases hxy : x = y
        · subst hxy
          rw [fuse_of_eq hx hy]
          unfold words
          by_cases hsx : s = x
          · subst hsx
            exact ⟨s.2.1, List.mem_append_right _ List.mem_cons_self, List.infix_rfl⟩
          · exact ⟨s.2.1, List.mem_append_left _ (List.mem_map.2
              ⟨s, (List.mem_erase_of_ne hsx).2 hs, rfl⟩), List.infix_rfl⟩
        · rw [fuse_of_ne hx hy hxy]
          unfold words
          by_cases hsx : s = x
          · subst hsx
            exact ⟨s.2.1 ++ y.2.1, List.mem_append_left _ (List.mem_map.2
              ⟨_, List.mem_cons_self, rfl⟩), (List.prefix_append _ _).isInfix⟩
          · by_cases hsy : s = y
            · subst hsy
              exact ⟨x.2.1 ++ s.2.1, List.mem_append_left _ (List.mem_map.2
                ⟨_, List.mem_cons_self, rfl⟩), (List.suffix_append _ _).isInfix⟩
            · exact ⟨s.2.1, List.mem_append_left _ (List.mem_map.2 ⟨s, List.mem_cons_of_mem _
                ((List.mem_erase_of_ne hsy).2 ((List.mem_erase_of_ne hsx).2 hs)), rfl⟩),
                List.infix_rfl⟩
      · by_cases hxy : x = y
        · subst hxy
          rw [fuse_of_eq hx hy]
          exact ⟨w, List.mem_append_right _ (List.mem_cons_of_mem _ hw), List.infix_rfl⟩
        · rw [fuse_of_ne hx hy hxy]
          exact ⟨w, List.mem_append_right _ hw, List.infix_rfl⟩

/-- Two marks that are consecutive on an edge or a closed component stay so when two edges
are joined at an end. -/
theorem Before.fuse {d : Diagram σ} {x y : Mark} (h : Before x y d) (ε : End) :
    Before x y (Diagram.fuse ε d) := by
  obtain ⟨w, hw, hxy⟩ := h
  obtain ⟨w', hw', hww'⟩ := exists_infix_words_fuse ε hw
  exact ⟨w', hw', hxy.trans hww'⟩

/-- Two marks that are consecutive on an edge or a closed component stay so when edges are
joined at the ends of a list. -/
theorem Before.foldr_fuse {d : Diagram σ} {x y : Mark} (h : Before x y d) (εs : List End) :
    Before x y (εs.foldr Diagram.fuse d) := by
  induction εs with
  | nil => exact h
  | cons ε εs ih => exact ih.fuse ε

/-- The words of a diagram, those of two different edges first. -/
private theorem exists_words_perm {d : Diagram σ} {x y : Strand} (hx : x ∈ d.strands)
    (hy : y ∈ d.strands) (hxy : x ≠ y) :
    ∃ R : List (List Mark), d.words.Perm (x.2.1 :: y.2.1 :: R) := by
  have hy' : y ∈ d.strands.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).2 hy
  have hp : d.strands.Perm (x :: y :: (d.strands.erase x).erase y) :=
    (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x)
  exact ⟨((d.strands.erase x).erase y).map (fun s => s.2.1) ++ d.loops,
    (hp.map _).append_right d.loops⟩

/-- Moving a wen across the arrow end `m` that follows it changes separately the words of two
different edges of a diagram in which `m` occurs once. -/
private theorem swapAdj_append_of_before {d : Diagram σ} {m : Mark}
    (hc : d.marks.count m ≤ 1) (hb : Before Mark.wen m d) {x y : Strand} (hx : x ∈ d.strands)
    (hy : y ∈ d.strands) (hxy : x ≠ y) :
    swapAdj Mark.wen m (x.2.1 ++ y.2.1) =
      swapAdj Mark.wen m x.2.1 ++ swapAdj Mark.wen m y.2.1 := by
  obtain ⟨R, hR⟩ := exists_words_perm hx hy hxy
  have hcount : d.marks.count m = x.2.1.count m + (y.2.1.count m + R.flatten.count m) := by
    unfold marks
    rw [hR.flatten.count_eq m, List.flatten_cons, List.flatten_cons, List.count_append,
      List.count_append]
  refine ArrowOp.swapAdj_append_of_count_le_one (by rw [List.count_append]; omega) fun hmy => ?_
  obtain ⟨w, hw, hin⟩ := hb
  have hmw : m ∈ w := hin.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hy1 := List.count_pos_iff.2 hmy
  rcases List.mem_cons.1 (hR.mem_iff.1 hw) with e | h'
  · have hx1 := List.count_pos_iff.2 (e ▸ hmw)
    omega
  rcases List.mem_cons.1 h' with e | h'
  · exact e ▸ hin
  · have hR1 := List.count_pos_iff.2 (List.mem_flatten.2 ⟨w, h', hmw⟩)
    omega

/-- Joining two edges at an end commutes with moving a wen across the arrow end `m` that
follows it, in a diagram in which `m` occurs once. -/
theorem fuse_mapWords_swapAdj (ε : End) {d : Diagram σ} {m : Mark} (hc : d.marks.count m ≤ 1)
    (hb : Before Mark.wen m d) :
    fuse ε (d.mapWords (swapAdj Mark.wen m)) = (fuse ε d).mapWords (swapAdj Mark.wen m) := by
  have hjoin : ∀ x y : Strand, d.strandInto ε = some x → d.strandFrom ε = some y → x ≠ y →
      ((x.1, swapAdj Mark.wen m x.2.1 ++ swapAdj Mark.wen m y.2.1, y.2.2) : Strand) =
        (x.1, swapAdj Mark.wen m (x.2.1 ++ y.2.1), y.2.2) := fun x y hx hy hxy =>
    Prod.ext rfl (Prod.ext (swapAdj_append_of_before hc hb (List.mem_of_find?_eq_some hx)
      (List.mem_of_find?_eq_some hy) hxy).symm rfl)
  have h := edit_fuse_edit (g := fun s => (s.1, swapAdj Mark.wen m s.2.1, s.2.2)) (g' := id)
    (g'' := fun s => (s.1, swapAdj Mark.wen m s.2.1, s.2.2)) (G := swapAdj Mark.wen m)
    (G' := id) (G'' := swapAdj Mark.wen m) (ε := ε) (d := d) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) hjoin (fun _ _ _ => rfl)
  rw [mapWords_eq_edit, mapWords_eq_edit, ← h]
  exact (edit_eq_self (fun _ _ => rfl) (fun _ _ => rfl)).symm

/-- Joining edges at the ends of a list commutes with moving a wen across the arrow end `m`
that follows it, in a diagram in which `m` occurs once. -/
theorem foldr_fuse_mapWords_swapAdj (εs : List End) {d : Diagram σ} {m : Mark}
    (hc : d.marks.count m ≤ 1) (hb : Before Mark.wen m d) :
    εs.foldr fuse (d.mapWords (swapAdj Mark.wen m)) =
      (εs.foldr fuse d).mapWords (swapAdj Mark.wen m) := by
  induction εs with
  | nil => rfl
  | cons ε εs ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    exact fuse_mapWords_swapAdj ε
      (((marks_foldr_fuse_perm εs d).count_eq m).trans_le hc) (hb.foldr_fuse εs)

/-! ### The gluing of the two copies of an edge and the words -/

/-- Two marks that are consecutive on one of the two copies of an unzipped edge, or in the
rest of the diagram, are consecutive in the glued diagram. -/
theorem before_edgeGlue (v v' : ℕ) {wi wo : List Mark} {Z : Diagram σ} {x y : Mark}
    (h : [x, y] <:+: wi ∨ [x, y] <:+: wo ∨ Before x y Z) :
    Before x y (edgePre v v' wi wo Z) ∧ Before x y (edgeGlue v v' wi wo Z) := by
  have hpre : Before x y (edgePre v v' wi wo Z) := by
    rcases h with h | h | ⟨w, hw, h⟩
    · exact ⟨wi, List.mem_cons_self, h⟩
    · exact ⟨wo, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
    · exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw), h⟩
  refine ⟨hpre, ?_⟩
  obtain ⟨w, hw, hin⟩ := hpre.foldr_fuse (edgeLegs v v')
  refine ⟨w, ?_, hin⟩
  unfold edgeGlue
  change w ∈ (((edgeLegs v v').foldr fuse (edgePre v v' wi wo Z)).mapEnds
    (End.map id (shiftDown [v, v']) id)).words
  rw [words_mapEnds]
  exact hw

/-- The gluing of the two copies of an unzipped edge commutes with moving a wen across the
arrow end `m` that follows it, as soon as `m` occurs once on the two copies and in the rest
of the diagram. -/
theorem edgeGlue_mapWords_swapAdj (v v' : ℕ) {wi wo : List Mark} {Z : Diagram σ} {m : Mark}
    (hc : (wi ++ (wo ++ Z.marks)).count m ≤ 1)
    (hb : Before Mark.wen m (edgePre v v' wi wo Z)) :
    edgeGlue v v' (swapAdj Mark.wen m wi) (swapAdj Mark.wen m wo)
        (Z.mapWords (swapAdj Mark.wen m)) =
      (edgeGlue v v' wi wo Z).mapWords (swapAdj Mark.wen m) := by
  have e := foldr_fuse_mapWords_swapAdj (edgeLegs v v') (d := edgePre v v' wi wo Z) hc hb
  unfold edgeGlue
  change (((edgeLegs v v').foldr fuse ((edgePre v v' wi wo Z).mapWords
    (swapAdj Mark.wen m))).mapEnds (End.map id (shiftDown [v, v']) id)).setVertices _ = _
  rw [e, ← mapWords_mapEnds]
  rfl

/-- The rest of a diagram without the edge that starts at a stem has the chords of the
diagram. -/
theorem chords_edgeRest (v : ℕ) (d : Diagram σ) : (edgeRest v d).chords = d.chords := by
  unfold edgeRest
  split <;> rfl

/-- Two marks that are consecutive in a diagram, the second of them not on the edge that
starts at the stem of the vertex `v`, are consecutive in the rest of the diagram. -/
theorem before_edgeRest {d : Diagram σ} {v : ℕ} {x y : Mark} (hb : Before x y d)
    (hy : y ∉ edgeWord v d) : Before x y (edgeRest v d) := by
  obtain ⟨w, hw, hin⟩ := hb
  unfold edgeRest
  unfold edgeWord at hy
  split
  · next s hs =>
    rw [hs] at hy
    refine ⟨w, ?_, hin⟩
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw
      have hts : t ≠ s := fun e =>
        hy (e ▸ hin.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      exact List.mem_append_left _ (List.mem_map.2 ⟨t, (List.mem_erase_of_ne hts).2 ht, rfl⟩)
    · exact List.mem_append_right _ hw
  · exact ⟨w, hw, hin⟩

end Diagram

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- The unzip of an edge between two vertices and a wen moved across the arrow end `m` that
follows it: the terms of the unzips of the two diagrams correspond one to one, and
corresponding terms differ by the same move. So a combination of the two diagrams is sent into
a subspace that holds the same combination for every valid diagram with the same arrows in
which the wen stands immediately before `m`. -/
theorem opLin_edgeTerms_swapAdj_mem_of (v v' : ℕ) {m : Mark} (hm : m ≠ Mark.wen) (ε : K)
    {s : Submodule K (Diagram Unit →₀ K)} {d : Diagram Unit} (hd : d.Valid)
    (hb : Before Mark.wen m d)
    (hrel : ∀ X : Diagram Unit, X.Valid → X.chords = d.chords → Before Mark.wen m X →
      Finsupp.single X (1 : K) + ε • Finsupp.single (X.mapWords (swapAdj Mark.wen m)) 1 ∈ s) :
    opLin K (ArrowOp.edgeTerms v v') (Finsupp.single d 1) +
      ε • opLin K (ArrowOp.edgeTerms v v')
        (Finsupp.single (d.mapWords (swapAdj Mark.wen m)) 1) ∈ s := by
  have hd' : (d.mapWords (swapAdj Mark.wen m)).Valid := ArrowFlow.valid_mapWords_swapAdj hd _ _
  by_cases hu : EdgeUnzippable v v' d
  swap
  · have hu' : ¬EdgeUnzippable v v' (d.mapWords (swapAdj Mark.wen m)) := fun h =>
      hu ((edgeUnzippable_reword _ _ (wenCount_swapAdj _ _) v v' d).1 h)
    rw [opLin_edgeTerms_single_of_not K hd hu, opLin_edgeTerms_single_of_not K hd' hu']
    exact hrel d hd rfl hb
  have hu' : EdgeUnzippable v v' (d.mapWords (swapAdj Mark.wen m)) :=
    (edgeUnzippable_reword _ _ (wenCount_swapAdj _ _) v v' d).2 hu
  have hR : edgeRest v (d.mapWords (swapAdj Mark.wen m)) =
      (edgeRest v d).mapWords (swapAdj Mark.wen m) := by
    rw [mapWords_eq_reword, edgeRest_reword, mapWords_eq_reword, chords_edgeRest]
  have hW : edgeWord v (d.mapWords (swapAdj Mark.wen m)) =
      swapAdj Mark.wen m (edgeWord v d) := edgeWord_reword rfl d.chords v d
  rw [opLin_edgeTerms_single K hd hu, opLin_edgeTerms_single K hd' hu', hR, hW,
    ArrowOp.smul_splitSum]
  obtain ⟨w, hwd⟩ : ∃ w, edgeWord v d = w := ⟨_, rfl⟩
  have key : ∀ {a b : List Mark}, (a, b) ∈ ArrowOp.splitWord w →
      ([Mark.wen, m] <:+: a ∨ [Mark.wen, m] <:+: b ∨ Before Mark.wen m (edgeRest v d)) →
      Finsupp.single (edgeGlue v v' a b (edgeRest v d)) (1 : K) +
        ε • Finsupp.single (edgeGlue v v' (swapAdj Mark.wen m a) (swapAdj Mark.wen m b)
          ((edgeRest v d).mapWords (swapAdj Mark.wen m))) 1 ∈ s := by
    intro a b hab hB
    have hX := valid_edgeGlue hd hu (wi := a) (wo := b)
      (by rw [hwd]; exact ArrowOp.splitWord_filter_perm hab)
    have hc : (a ++ (b ++ (edgeRest v d).marks)).count m ≤ 1 := by
      rw [← (marks_edgeGlue_perm v v' a b (edgeRest v d)).count_eq m]
      by_cases hmX : m ∈ (edgeGlue v v' a b (edgeRest v d)).marks
      · exact (ArrowFlow.count_marks_of_valid hX hm hmX).le
      · rw [List.count_eq_zero.2 hmX]
        exact Nat.zero_le 1
    obtain ⟨hpre, hglue⟩ := before_edgeGlue v v' hB
    rw [edgeGlue_mapWords_swapAdj v v' hc hpre]
    exact hrel _ hX ((chords_edgeGlue v v' a b _).trans (chords_edgeRest v d)) hglue
  rw [hwd]
  by_cases hmw : m ∈ w
  · have hwords : w ∈ d.words := by
      obtain ⟨-, -, -, -, -, w₀, hs, -⟩ := hu
      have e : edgeWord v d = w₀ := by
        unfold edgeWord
        rw [hs]
      rw [← hwd, e]
      exact List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, rfl⟩)
    obtain ⟨w', hw', hin⟩ := hb
    have hww : w' = w :=
      hd.eq_of_mem_words hw' hwords hm (hin.subset (List.mem_cons_of_mem _ List.mem_cons_self))
        hmw
    subst hww
    rcases OneArrow.swapAdj_cases Mark.wen m w' with ⟨hn, -⟩ | ⟨x, y, hw, he⟩
    · exact absurd hin hn
    have hcount := hd.count_le_one hwords hm
    rw [hw, List.count_append, List.count_cons_of_ne (Ne.symm hm), List.count_cons_self]
      at hcount
    have hmx : m ∉ x := fun h => by
      have := List.count_pos_iff.2 h
      omega
    have hmy : m ∉ y := fun h => by
      have := List.count_pos_iff.2 h
      omega
    rw [he]
    subst hw
    refine ArrowOp.splitSum_add_mem_of_swap hm (fun p hp q hq => ?_) (fun p hp q hq => ?_)
    · have hmp1 : m ∉ p.1 := fun h => hmx ((ArrowOp.mem_of_mem_splitWord hp m).1 (Or.inl h))
      have hmp2 : m ∉ p.2 := fun h => hmx ((ArrowOp.mem_of_mem_splitWord hp m).1 (Or.inr h))
      have hmq2 : m ∉ q.2 := fun h => hmy ((ArrowOp.mem_of_mem_splitWord hq m).1 (Or.inr h))
      have hmem : (p.1 ++ Mark.wen :: m :: q.1, p.2 ++ Mark.wen :: q.2) ∈
          ArrowOp.splitWord (x ++ Mark.wen :: m :: y) :=
        ArrowOp.mem_splitWord_append hp (ArrowOp.mem_splitWord_cons_wen.2
          ⟨(m :: q.1, q.2), (ArrowOp.mem_splitWord_cons_of_ne hm).2 ⟨q, hq, Or.inl rfl⟩, rfl⟩)
      have h := key hmem (Or.inl ⟨p.1, q.1, by simp⟩)
      rw [Mark.swapAdj_append_of_not_mem p.1 hmp1 q.1,
        ArrowFlow.swapAdj_of_not_mem Mark.wen m (p.2 ++ Mark.wen :: q.2) fun h =>
          (List.mem_append.1 h).elim hmp2 fun h' => (List.mem_cons.1 h').elim hm hmq2] at h
      exact h
    · have hmp1 : m ∉ p.1 := fun h => hmx ((ArrowOp.mem_of_mem_splitWord hp m).1 (Or.inl h))
      have hmp2 : m ∉ p.2 := fun h => hmx ((ArrowOp.mem_of_mem_splitWord hp m).1 (Or.inr h))
      have hmq1 : m ∉ q.1 := fun h => hmy ((ArrowOp.mem_of_mem_splitWord hq m).1 (Or.inl h))
      have hmem : (p.1 ++ Mark.wen :: q.1, p.2 ++ Mark.wen :: m :: q.2) ∈
          ArrowOp.splitWord (x ++ Mark.wen :: m :: y) :=
        ArrowOp.mem_splitWord_append hp (ArrowOp.mem_splitWord_cons_wen.2
          ⟨(q.1, m :: q.2), (ArrowOp.mem_splitWord_cons_of_ne hm).2 ⟨q, hq, Or.inr rfl⟩, rfl⟩)
      have h := key hmem (Or.inr (Or.inl ⟨p.2, q.2, by simp⟩))
      rw [Mark.swapAdj_append_of_not_mem p.2 hmp2 q.2,
        ArrowFlow.swapAdj_of_not_mem Mark.wen m (p.1 ++ Mark.wen :: q.1) fun h =>
          (List.mem_append.1 h).elim hmp1 fun h' => (List.mem_cons.1 h').elim hm hmq1] at h
      exact h
  · rw [ArrowFlow.swapAdj_of_not_mem _ _ w hmw, ← ArrowOp.splitSum_add]
    refine ArrowOp.splitSum_mem fun p hp => ?_
    have hmp1 : m ∉ p.1 := fun h => hmw ((ArrowOp.mem_of_mem_splitWord hp m).1 (Or.inl h))
    have hmp2 : m ∉ p.2 := fun h => hmw ((ArrowOp.mem_of_mem_splitWord hp m).1 (Or.inr h))
    have h := key hp (Or.inr (Or.inr (before_edgeRest hb (by rw [hwd]; exact hmw))))
    rw [ArrowFlow.swapAdj_of_not_mem _ _ p.1 hmp1, ArrowFlow.swapAdj_of_not_mem _ _ p.2 hmp2]
      at h
    exact h

/-- The unzip of an edge between two vertices sends the relation FR for a head, a wen moved
past the head of an arrow, into the span of the relations of arrow diagrams. -/
theorem opLin_edgeTerms_swapAdj_under_mem_span (v v' : ℕ) {d : Diagram Unit} {a : ℕ}
    (hd : d.Valid) (ha : a < d.chords.length) :
    opLin K (ArrowOp.edgeTerms v v') (Finsupp.single d 1 -
      Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.under a))) 1) ∈
        Submodule.span K (ArrowRel K false) := by
  by_cases hb : Before Mark.wen (Mark.under a) d
  · have h := opLin_edgeTerms_swapAdj_mem_of K v v' (under_ne_wen a) (-1 : K)
      (s := Submodule.span K (ArrowRel K false)) hd hb fun X hX hch _ => by
        rw [neg_one_smul, ← sub_eq_add_neg]
        exact single_sub_single_swapAdj_under_mem_span K hX (by rw [hch]; exact ha)
    rw [map_sub, sub_eq_add_neg, ← neg_one_smul K]
    exact h
  · have e : d.mapWords (swapAdj Mark.wen (Mark.under a)) = d := mapWords_eq_self fun w hw => by
      rcases OneArrow.swapAdj_cases Mark.wen (Mark.under a) w with ⟨-, e⟩ | ⟨p, r, hw', -⟩
      · exact e
      · exact absurd ⟨w, hw, p, r, by rw [hw']; simp⟩ hb
    rw [e, sub_self, map_zero]
    exact Submodule.zero_mem _

/-- The unzip of an edge between two vertices sends the relation FR for a tail, a wen moved
past the tail of an arrow with a change of sign, into the span of the relations of arrow
diagrams. -/
theorem opLin_edgeTerms_swapAdj_over_mem_span (v v' : ℕ) {d : Diagram Unit} {a : ℕ}
    (hd : d.Valid) (ha : a < d.chords.length) (hb : Before Mark.wen (Mark.over a) d) :
    opLin K (ArrowOp.edgeTerms v v') (Finsupp.single d 1 +
      Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.over a))) 1) ∈
        Submodule.span K (ArrowRel K false) := by
  have h := opLin_edgeTerms_swapAdj_mem_of K v v' (over_ne_wen a) (1 : K)
    (s := Submodule.span K (ArrowRel K false)) hd hb fun X hX hch hbX => by
      rw [one_smul]
      exact single_add_single_swapAdj_over_mem_span K hX (by rw [hch]; exact ha) hbX
  rw [one_smul] at h
  rw [map_add]
  exact h

/-- The unzip of an edge between two vertices sends the relation W², two neighbouring wens
removed from every word, into the span of the relations of arrow diagrams. -/
theorem opLin_edgeTerms_dropWens_mem_span (v v' : ℕ) {d : Diagram Unit} (hd : d.Valid)
    (hd' : (d.mapWords dropWens).Valid) :
    opLin K (ArrowOp.edgeTerms v v') (Finsupp.single d 1 -
      Finsupp.single (d.mapWords dropWens) 1) ∈ Submodule.span K (ArrowRel K false) := by
  rw [map_sub]
  have hiff : EdgeUnzippable v v' d ↔ EdgeUnzippable v v' (d.mapWords dropWens) :=
    ParityEq.edgeUnzippable_iff hd.1 hd'.1
      (parityEq_of_wenSame (wenSame_mapWords d _ wenCount_dropWens) rfl rfl) v v'
  by_cases hu : EdgeUnzippable v v' d
  swap
  · rw [opLin_edgeTerms_single_of_not K hd hu,
      opLin_edgeTerms_single_of_not K hd' fun h => hu (hiff.2 h)]
    exact single_sub_single_dropWens_mem_span K hd
  have hu' := hiff.1 hu
  have hR : edgeRest v (d.mapWords dropWens) = (edgeRest v d).mapWords dropWens := by
    rw [mapWords_eq_reword, edgeRest_reword, mapWords_eq_reword, chords_edgeRest]
  have hW : edgeWord v (d.mapWords dropWens) = dropWens (edgeWord v d) :=
    edgeWord_reword rfl d.chords v d
  have hcancel : ((edgeRest v d).mapWords dropWens).mapWords Mark.cancelWens =
      (edgeRest v d).mapWords Mark.cancelWens := by
    rw [mapWords_mapWords]
    exact mapWords_congr fun w _ => by
      have h := Mark.cancelWens_dropWens_append w []
      rwa [List.append_nil, List.append_nil] at h
  have key : ∀ {a b a' b' : List Mark}, (edgeGlue v v' a b (edgeRest v d)).Valid →
      (edgeGlue v v' a' b' ((edgeRest v d).mapWords dropWens)).Valid →
      Mark.cancelWens a' = Mark.cancelWens a → Mark.cancelWens b' = Mark.cancelWens b →
      Finsupp.single (edgeGlue v v' a b (edgeRest v d)) (1 : K) -
        Finsupp.single (edgeGlue v v' a' b' ((edgeRest v d).mapWords dropWens)) 1 ∈
          Submodule.span K (ArrowRel K false) := fun {a b a' b'} hX hY ha hb =>
    single_sub_single_mem_span_of_cancelWens_eq K hX hY (by
      rw [mapWords_cancelWens_edgeGlue, mapWords_cancelWens_edgeGlue v v' a' b', ha, hb,
        hcancel])
  rw [opLin_edgeTerms_single K hd hu, opLin_edgeTerms_single K hd' hu', hR, hW]
  rcases OneArrow.dropWens_cases (edgeWord v d) with e | ⟨x, y, hw, e⟩
  · rw [e, ← ArrowOp.splitSum_sub]
    refine ArrowOp.splitSum_mem fun p hp => ?_
    have hX := valid_edgeGlue hd hu (ArrowOp.splitWord_filter_perm hp)
    have hY := valid_edgeGlue hd' hu' (wi := p.1) (wo := p.2)
      (by rw [hW, e]; exact ArrowOp.splitWord_filter_perm hp)
    rw [hR] at hY
    exact key hX hY rfl rfl
  · rw [e, hw]
    refine ArrowOp.splitSum_sub_mem_of_dropWens fun p hp q hq => ?_
    have hmem : (p.1 ++ Mark.wen :: Mark.wen :: q.1, p.2 ++ Mark.wen :: Mark.wen :: q.2) ∈
        ArrowOp.splitWord (x ++ Mark.wen :: Mark.wen :: y) :=
      ArrowOp.mem_splitWord_append hp (ArrowOp.mem_splitWord_cons_wen.2
        ⟨(Mark.wen :: q.1, Mark.wen :: q.2), ArrowOp.mem_splitWord_cons_wen.2 ⟨q, hq, rfl⟩,
          rfl⟩)
    have hX := valid_edgeGlue hd hu (wi := p.1 ++ Mark.wen :: Mark.wen :: q.1)
      (wo := p.2 ++ Mark.wen :: Mark.wen :: q.2)
      (by rw [hw]; exact ArrowOp.splitWord_filter_perm hmem)
    have hY := valid_edgeGlue hd' hu' (wi := p.1 ++ q.1) (wo := p.2 ++ q.2)
      (by rw [hW, e]; exact ArrowOp.splitWord_filter_perm (ArrowOp.mem_splitWord_append hp hq))
    rw [hR] at hY
    exact key hX hY (Mark.cancelWensAux_append_wen_wen p.1 false q.1).symm
      (Mark.cancelWensAux_append_wen_wen p.2 false q.2).symm

end ArrowSpace

end WFoamB
