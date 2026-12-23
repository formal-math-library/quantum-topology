import Canon.Lemmas.WFoam.RelSpan.DiscGlue
import Canon.Lemmas.WFoam.RelSpan.UnzipDiscEdit
import Canon.Lemmas.WFoam.RelSpan.Frame

/-!
# The unzip of a capped edge and the wen relations on the words

The unzip of a capped edge that starts at the stem of a vertex
(`WFoamB.ArrowOp.discTerms`) sends into the span of the relations of arrow diagrams the
relations that change the words of a diagram: FR for a head and for a tail
(`WFoamB.ArrowSpace.opLin_discTerms_swapAdj_under_mem_span`,
`WFoamB.ArrowSpace.opLin_discTerms_swapAdj_over_mem_span`) and W²
(`WFoamB.ArrowSpace.opLin_discTerms_dropWens_mem_span`).

A wen of the unzipped edge goes to both copies, so a wen that stands immediately before an
arrow end of the edge stands immediately before it on the copy that receives the arrow end,
and two neighbouring wens of the edge are neighbours on both copies. Hence the terms of the
unzip of the two diagrams of such a relation correspond one to one, and corresponding terms
differ by the same relation, or by wens that cancel.
-/

namespace WFoamB

open Diagram

namespace ArrowOp

variable {M : Type*}

/-- The exchange of two neighbouring letters `x`, `y` of a word followed by a word without the
letter `y`. -/
theorem swapAdj_append_right (x y : Mark) :
    ∀ u z : List Mark, y ∉ z → swapAdj x y (u ++ z) = swapAdj x y u ++ z
  | [], z, h => ArrowFlow.swapAdj_of_not_mem x y z h
  | [_], [], _ => rfl
  | [a], b :: t, h => by
    have hb : b ≠ y := fun e => h (e ▸ List.mem_cons_self)
    change swapAdj x y (a :: b :: t) = a :: b :: t
    unfold swapAdj
    rw [if_neg fun hh => hb hh.2, ArrowFlow.swapAdj_of_not_mem x y (b :: t) h]
  | a :: b :: t, z, h => by
    have ih := swapAdj_append_right x y (b :: t) z h
    change swapAdj x y (a :: b :: (t ++ z)) = swapAdj x y (a :: b :: t) ++ z
    unfold swapAdj
    by_cases hab : a = x ∧ b = y
    · rw [if_pos hab, if_pos hab]
      rfl
    · rw [if_neg hab, if_neg hab, List.cons_append, ← ih]
      rfl

/-- A distribution of the first part of a word followed by a distribution of the second part
is a distribution of the word. -/
theorem mem_splitWord_append {l r : List Mark} {p q : List Mark × List Mark}
    (hp : p ∈ splitWord l) (hq : q ∈ splitWord r) :
    (p.1 ++ q.1, p.2 ++ q.2) ∈ splitWord (l ++ r) := by
  rw [splitWord_append, List.mem_flatMap]
  exact ⟨q, hq, List.mem_map.2 ⟨p, hp, rfl⟩⟩

/-- A wen immediately before an arrow end of a word and the same two marks exchanged: the sum
of the two sums over the distributions lies in an additive subgroup as soon as the sums of the
corresponding terms do. -/
theorem splitSum_add_mem_of_swap [AddCommGroup M] {S : Type*} [SetLike S M]
    [AddSubgroupClass S M] {s : S} {m : Mark} (hm : m ≠ Mark.wen)
    {F F' : List Mark → List Mark → M} {x y : List Mark}
    (h1 : ∀ p ∈ splitWord x, ∀ q ∈ splitWord y,
      F (p.1 ++ Mark.wen :: m :: q.1) (p.2 ++ Mark.wen :: q.2) +
        F' (p.1 ++ m :: Mark.wen :: q.1) (p.2 ++ Mark.wen :: q.2) ∈ s)
    (h2 : ∀ p ∈ splitWord x, ∀ q ∈ splitWord y,
      F (p.1 ++ Mark.wen :: q.1) (p.2 ++ Mark.wen :: m :: q.2) +
        F' (p.1 ++ Mark.wen :: q.1) (p.2 ++ m :: Mark.wen :: q.2) ∈ s) :
    splitSum F (x ++ Mark.wen :: m :: y) + splitSum F' (x ++ m :: Mark.wen :: y) ∈ s := by
  rw [splitSum_append, splitSum_append, ← splitSum_add]
  refine splitSum_mem fun p hp => ?_
  rw [splitSum_cons_wen, splitSum_cons hm, splitSum_cons hm, splitSum_cons_wen,
    splitSum_cons_wen, add_add_add_comm, ← splitSum_add, ← splitSum_add]
  exact add_mem (splitSum_mem fun q hq => h1 p hp q hq) (splitSum_mem fun q hq => h2 p hp q hq)

/-- Two neighbouring wens of a word removed: the difference of the two sums over the
distributions lies in an additive subgroup as soon as the differences of the corresponding
terms do. -/
theorem splitSum_sub_mem_of_dropWens [AddCommGroup M] {S : Type*} [SetLike S M]
    [AddSubgroupClass S M] {s : S} {F F' : List Mark → List Mark → M} {x y : List Mark}
    (h : ∀ p ∈ splitWord x, ∀ q ∈ splitWord y,
      F (p.1 ++ Mark.wen :: Mark.wen :: q.1) (p.2 ++ Mark.wen :: Mark.wen :: q.2) -
        F' (p.1 ++ q.1) (p.2 ++ q.2) ∈ s) :
    splitSum F (x ++ Mark.wen :: Mark.wen :: y) - splitSum F' (x ++ y) ∈ s := by
  rw [splitSum_append, splitSum_append, ← splitSum_sub]
  refine splitSum_mem fun p hp => ?_
  rw [splitSum_cons_wen, splitSum_cons_wen, ← splitSum_sub]
  exact splitSum_mem fun q hq => h p hp q hq

end ArrowOp

namespace Mark

/-- Removing the first two neighbouring wens of the first part of a word does not change the
word with its wens cancelled. -/
theorem cancelWens_dropWens_append (u z : List Mark) :
    cancelWens (dropWens u ++ z) = cancelWens (u ++ z) := by
  rcases OneArrow.dropWens_cases u with e | ⟨p, r, hu, e⟩
  · rw [e]
  · rw [e, hu, List.append_assoc, List.append_assoc]
    exact (cancelWensAux_append_wen_wen p false (r ++ z)).symm

/-- Two neighbouring wens in the second part of a word do not change the word with its wens
cancelled. -/
private theorem cancelWens_append_wen_wen (u a b : List Mark) :
    cancelWens (u ++ (a ++ Mark.wen :: Mark.wen :: b)) = cancelWens (u ++ (a ++ b)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact cancelWensAux_append_wen_wen (u ++ a) false b

end Mark

namespace ArrowFlow

variable {d : Diagram Unit} {v c : ℕ} {w u₁ u₂ : List Mark} {a₁ a₂ : End}

/-- The strand that stopped at the inner leg of the vertex, continued by the first copy of the
unzipped capped edge, is a strand of the unzipped diagram. -/
theorem inner_mem_strands_discUnzipWith (hd : d.Valid)
    (hS : (End.leg v 0, w, End.cap c) ∈ d.strands) (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands)
    (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands) (wi wo : List Mark) :
    (dRho v a₁, u₁ ++ wi, End.cap c) ∈ (discUnzipWith v c wi wo d).strands := by
  rw [discUnzipWith_eq hd hS h1 h2 wi wo]
  exact List.mem_map.2 ⟨(a₁, u₁ ++ wi, End.cap c),
    List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

/-- The strand that stopped at the outer leg of the vertex, continued by the second copy of the
unzipped capped edge up to the new cap, is a strand of the unzipped diagram. -/
theorem outer_mem_strands_discUnzipWith (hd : d.Valid)
    (hS : (End.leg v 0, w, End.cap c) ∈ d.strands) (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands)
    (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands) (wi wo : List Mark) :
    (dRho v a₂, u₂ ++ wo, End.cap d.caps) ∈ (discUnzipWith v c wi wo d).strands := by
  rw [discUnzipWith_eq hd hS h1 h2 wi wo]
  exact List.mem_map.2 ⟨(a₂, u₂ ++ wo, End.cap d.caps), List.mem_cons_self, rfl⟩

/-- A strand away from the vertex of an unzipped capped edge is a strand of the unzipped
diagram, with its vertices renumbered. -/
theorem smap_mem_strands_discUnzipWith (hd : d.Valid)
    (hS : (End.leg v 0, w, End.cap c) ∈ d.strands) (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands)
    (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands) (wi wo : List Mark) {s : Strand}
    (hs : s ∈ d.strands) (h0 : s ≠ (End.leg v 0, w, End.cap c))
    (hs1 : s ≠ (a₁, u₁, End.leg v 1)) (hs2 : s ≠ (a₂, u₂, End.leg v 2)) :
    smap (dRho v) s ∈ (discUnzipWith v c wi wo d).strands := by
  rw [discUnzipWith_eq hd hS h1 h2 wi wo]
  exact List.mem_map.2 ⟨s, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    ((List.mem_erase_of_ne hs2).2 ((List.mem_erase_of_ne hs1).2
      ((List.mem_erase_of_ne h0).2 hs)))), rfl⟩

/-- The unzip of a capped edge keeps the closed components. -/
theorem loops_discUnzipWith (hd : d.Valid) (hS : (End.leg v 0, w, End.cap c) ∈ d.strands)
    (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands) (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands)
    (wi wo : List Mark) : (discUnzipWith v c wi wo d).loops = d.loops := by
  rw [discUnzipWith_eq hd hS h1 h2 wi wo]
  rfl

/-- Two marks that are neighbours on one of the two copies of an unzipped capped edge,
continued backwards by the strand that it continues, are neighbours in the unzipped
diagram. -/
theorem before_discUnzipWith_of_infix (hd : d.Valid)
    (hS : (End.leg v 0, w, End.cap c) ∈ d.strands) (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands)
    (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands) (wi wo : List Mark) {x y : Mark}
    (h : [x, y] <:+: u₁ ++ wi ∨ [x, y] <:+: u₂ ++ wo) :
    Before x y (discUnzipWith v c wi wo d) := by
  rcases h with h | h
  · exact ⟨u₁ ++ wi, List.mem_append_left _ (List.mem_map.2
      ⟨_, inner_mem_strands_discUnzipWith hd hS h1 h2 wi wo, rfl⟩), h⟩
  · exact ⟨u₂ ++ wo, List.mem_append_left _ (List.mem_map.2
      ⟨_, outer_mem_strands_discUnzipWith hd hS h1 h2 wi wo, rfl⟩), h⟩

/-- Two marks that are neighbours in a valid diagram, the second of them not on the capped
edge that is unzipped, are neighbours in the unzipped diagram. -/
theorem before_discUnzipWith (hd : d.Valid) (hS : (End.leg v 0, w, End.cap c) ∈ d.strands)
    (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands) (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands)
    (wi wo : List Mark) {x y : Mark} (hb : Before x y d) (hy : y ∉ w) :
    Before x y (discUnzipWith v c wi wo d) := by
  obtain ⟨w', hw', hin⟩ := hb
  rcases List.mem_append.1 hw' with hw' | hw'
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw'
    by_cases h0 : s = (End.leg v 0, w, End.cap c)
    · subst h0
      exact absurd (hin.subset (List.mem_cons_of_mem _ List.mem_cons_self)) hy
    by_cases hs1 : s = (a₁, u₁, End.leg v 1)
    · subst hs1
      exact before_discUnzipWith_of_infix hd hS h1 h2 wi wo
        (Or.inl (hin.trans (List.infix_append' [] u₁ wi)))
    by_cases hs2 : s = (a₂, u₂, End.leg v 2)
    · subst hs2
      exact before_discUnzipWith_of_infix hd hS h1 h2 wi wo
        (Or.inr (hin.trans (List.infix_append' [] u₂ wo)))
    exact ⟨s.2.1, List.mem_append_left _ (List.mem_map.2
      ⟨_, smap_mem_strands_discUnzipWith hd hS h1 h2 wi wo hs h0 hs1 hs2, rfl⟩), hin⟩
  · refine ⟨w', List.mem_append_right _ ?_, hin⟩
    rw [loops_discUnzipWith hd hS h1 h2 wi wo]
    exact hw'

/-- The unzip of a capped edge commutes with a change of the words of a valid diagram that
changes the words of the two continued strands at the place of the words of the strands that
stopped at the vertex. -/
theorem discUnzipWith_mapWords (hd : d.Valid) {f : List Mark → List Mark}
    (hd' : (d.mapWords f).Valid) (hS : (End.leg v 0, w, End.cap c) ∈ d.strands)
    (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands) (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands)
    {wi wo wi' wo' : List Mark} (hi : f (u₁ ++ wi) = f u₁ ++ wi')
    (ho : f (u₂ ++ wo) = f u₂ ++ wo') :
    discUnzipWith v c wi' wo' (d.mapWords f) = (discUnzipWith v c wi wo d).mapWords f :=
  discUnzipWith_edit (E := fun s => (s.1, f s.2.1, s.2.2))
    (E' := fun s => (s.1, f s.2.1, s.2.2)) (φ := f) hd (fun _ => ⟨rfl, rfl⟩) hd' hS h1 h2
    (fun _ _ _ _ _ => rfl) (Prod.ext rfl (Prod.ext hi rfl)) (Prod.ext rfl (Prod.ext ho rfl))

/-- The unzips of a capped edge of a valid diagram and of the diagram with its strands changed
one by one agree after a change `g` of all words, as soon as `g` does not see the change of
the strands and of the closed components and gives the same words on the two copies of the
edge, continued backwards. -/
theorem mapWords_discUnzipWith_edit (hd : d.Valid) {E : Strand → Strand}
    (hE : ∀ s, (E s).1 = s.1 ∧ (E s).2.2 = s.2.2) {φ : List Mark → List Mark}
    (hd' : (d.edit E φ).Valid) (hS : (End.leg v 0, w, End.cap c) ∈ d.strands)
    (h1 : (a₁, u₁, End.leg v 1) ∈ d.strands) (h2 : (a₂, u₂, End.leg v 2) ∈ d.strands)
    {g : List Mark → List Mark} {wi wo wi' wo' : List Mark}
    (hrest : ∀ s ∈ d.strands, g (E s).2.1 = g s.2.1) (hloops : ∀ l ∈ d.loops, g (φ l) = g l)
    (hi : g ((E (a₁, u₁, End.leg v 1)).2.1 ++ wi') = g (u₁ ++ wi))
    (ho : g ((E (a₂, u₂, End.leg v 2)).2.1 ++ wo') = g (u₂ ++ wo)) :
    (discUnzipWith v c wi' wo' (d.edit E φ)).mapWords g =
      (discUnzipWith v c wi wo d).mapWords g := by
  rw [discUnzipWith_edit_eq hd hE hd' hS h1 h2, discUnzipWith_eq hd hS h1 h2]
  have hr : ∀ s ∈ ((d.strands.erase (End.leg v 0, w, End.cap c)).erase
      (a₁, u₁, End.leg v 1)).erase (a₂, u₂, End.leg v 2),
      ((fun s : Strand => (s.1, g s.2.1, s.2.2)) ∘ smap (dRho v) ∘ E) s =
        ((fun s : Strand => (s.1, g s.2.1, s.2.2)) ∘ smap (dRho v)) s := by
    intro s hs
    have hs' := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hs))
    exact Prod.ext (congrArg (dRho v) (hE s).1)
      (Prod.ext (hrest s hs') (congrArg (dRho v) (hE s).2))
  change Diagram.mk d.ends (d.vertices.eraseIdx v) (d.caps + 1)
      ((((a₂, (E (a₂, u₂, End.leg v 2)).2.1 ++ wo', End.cap d.caps) ::
        (a₁, (E (a₁, u₁, End.leg v 1)).2.1 ++ wi', End.cap c) ::
        (((d.strands.erase (End.leg v 0, w, End.cap c)).erase (a₁, u₁, End.leg v 1)).erase
          (a₂, u₂, End.leg v 2)).map E).map (smap (dRho v))).map
            fun s : Strand => (s.1, g s.2.1, s.2.2))
      ((d.loops.map φ).map g) d.chords =
    Diagram.mk d.ends (d.vertices.eraseIdx v) (d.caps + 1)
      ((((a₂, u₂ ++ wo, End.cap d.caps) :: (a₁, u₁ ++ wi, End.cap c) ::
        ((d.strands.erase (End.leg v 0, w, End.cap c)).erase (a₁, u₁, End.leg v 1)).erase
          (a₂, u₂, End.leg v 2)).map (smap (dRho v))).map
            fun s : Strand => (s.1, g s.2.1, s.2.2))
      (d.loops.map g) d.chords
  have hl : (d.loops.map φ).map g = d.loops.map g := by
    rw [List.map_map]
    exact List.map_congr_left hloops
  have eL : List.map (((fun s : Strand => (s.1, g s.2.1, s.2.2)) ∘ smap (dRho v)) ∘ E)
      (((d.strands.erase (End.leg v 0, w, End.cap c)).erase (a₁, u₁, End.leg v 1)).erase
        (a₂, u₂, End.leg v 2)) =
      List.map ((fun s : Strand => (s.1, g s.2.1, s.2.2)) ∘ smap (dRho v))
        (((d.strands.erase (End.leg v 0, w, End.cap c)).erase (a₁, u₁, End.leg v 1)).erase
          (a₂, u₂, End.leg v 2)) := List.map_congr_left hr
  rw [hl, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    List.map_cons, List.map_cons, List.map_cons, List.map_map, List.map_map, List.map_map, eL]
  simp only [smap, hi, ho]

end ArrowFlow

namespace ArrowSpace

variable (K : Type*) [Field K]

/-- The unzip of a capped edge and a wen moved across the arrow end `m` that follows it: the
terms of the unzips of the two diagrams correspond one to one, and corresponding terms differ
by the same move. So a combination of the two diagrams is sent into a subspace that holds the
same combination for every valid diagram with the same arrows in which the wen stands
immediately before `m`. -/
theorem opLin_discTerms_swapAdj_mem_of (v c : ℕ) {m : Mark} (hm : m ≠ Mark.wen) (ε : K)
    {s : Submodule K (Diagram Unit →₀ K)} {d : Diagram Unit} (hd : d.Valid)
    (hb : Before Mark.wen m d)
    (hrel : ∀ X : Diagram Unit, X.Valid → X.chords = d.chords → Before Mark.wen m X →
      Finsupp.single X (1 : K) + ε • Finsupp.single (X.mapWords (swapAdj Mark.wen m)) 1 ∈ s) :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single d 1) +
      ε • opLin K (ArrowOp.discTerms v c)
        (Finsupp.single (d.mapWords (swapAdj Mark.wen m)) 1) ∈ s := by
  have hd' : (d.mapWords (swapAdj Mark.wen m)).Valid := ArrowFlow.valid_mapWords_swapAdj hd _ _
  by_cases hD : DiscUnzippable v c d
  swap
  · have hD' : ¬DiscUnzippable v c (d.mapWords (swapAdj Mark.wen m)) := fun h =>
      hD ((discUnzippable_reword _ _ v c d).1 h)
    rw [opLin_discTerms_single_of_not K hd hD, opLin_discTerms_single_of_not K hd' hD']
    exact hrel d hd rfl hb
  obtain ⟨w, x1, x2, hs, hx1, hx2⟩ := exists_of_discUnzippable hD
  obtain ⟨a₁, u₁, b₁⟩ := x1
  obtain ⟨a₂, u₂, b₂⟩ := x2
  have hS := (ArrowFlow.strandFrom_some hs).1
  obtain ⟨h1, e1⟩ := ArrowFlow.strandInto_some hx1
  obtain ⟨h2, e2⟩ := ArrowFlow.strandInto_some hx2
  have e1' : b₁ = End.leg v 1 := e1
  have e2' : b₂ = End.leg v 2 := e2
  subst e1' e2'
  have hD' : DiscUnzippable v c (d.mapWords (swapAdj Mark.wen m)) :=
    (discUnzippable_reword _ _ v c d).2 hD
  have hs' : (d.mapWords (swapAdj Mark.wen m)).strandFrom (End.leg v 0) =
      some (End.leg v 0, swapAdj Mark.wen m w, End.cap c) := by
    have h := strandFrom_edit (swapAdj Mark.wen m)
      (E := fun s : Strand => (s.1, swapAdj Mark.wen m s.2.1, s.2.2)) (fun s => ⟨rfl, rfl⟩) d
      (End.leg v 0)
    rw [hs] at h
    exact h
  have hch : ∀ wi wo, (discUnzipWith v c wi wo d).chords = d.chords := fun wi wo =>
    chords_discUnzipWith v c wi wo d
  rw [opLin_discTerms_single K hd hD hs, opLin_discTerms_single K hd' hD' hs',
    ArrowOp.smul_splitSum]
  by_cases hmw : m ∈ w
  · have hwords : w ∈ d.words := List.mem_append_left _ (List.mem_map.2 ⟨_, hS, rfl⟩)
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
    have hne1 : ((a₁, u₁, End.leg v 1) : Strand) ≠ (End.leg v 0, w', End.cap c) := fun h =>
      leg_ne_cap v 1 c (congrArg (fun s : Strand => s.2.2) h)
    have hne2 : ((a₂, u₂, End.leg v 2) : Strand) ≠ (End.leg v 0, w', End.cap c) := fun h =>
      leg_ne_cap v 2 c (congrArg (fun s : Strand => s.2.2) h)
    have hm1 : m ∉ u₁ :=
      (hd.not_mem_of_mem_strand hS hm hmw).1 _ ((List.mem_erase_of_ne hne1).2 h1)
    have hm2 : m ∉ u₂ :=
      (hd.not_mem_of_mem_strand hS hm hmw).1 _ ((List.mem_erase_of_ne hne2).2 h2)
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
      have hi : swapAdj Mark.wen m (u₁ ++ (p.1 ++ Mark.wen :: m :: q.1)) =
          swapAdj Mark.wen m u₁ ++ (p.1 ++ m :: Mark.wen :: q.1) := by
        rw [ArrowFlow.swapAdj_of_not_mem _ _ u₁ hm1, ← List.append_assoc,
          Mark.swapAdj_append_of_not_mem (u₁ ++ p.1)
            (fun h => (List.mem_append.1 h).elim hm1 hmp1) q.1, List.append_assoc]
      have ho : swapAdj Mark.wen m (u₂ ++ (p.2 ++ Mark.wen :: q.2)) =
          swapAdj Mark.wen m u₂ ++ (p.2 ++ Mark.wen :: q.2) :=
        ArrowOp.swapAdj_append_right _ _ u₂ _ fun h =>
          (List.mem_append.1 h).elim hmp2 fun h' =>
            (List.mem_cons.1 h').elim hm hmq2
      change Finsupp.single (discUnzipWith v c (p.1 ++ Mark.wen :: m :: q.1)
          (p.2 ++ Mark.wen :: q.2) d) (1 : K) +
        ε • Finsupp.single (discUnzipWith v c (p.1 ++ m :: Mark.wen :: q.1)
          (p.2 ++ Mark.wen :: q.2) (d.mapWords (swapAdj Mark.wen m))) 1 ∈ s
      rw [ArrowFlow.discUnzipWith_mapWords hd hd' hS h1 h2 hi ho]
      have hX := valid_discUnzipWith hd hD hs hmem
      exact hrel _ hX (hch _ _) (ArrowFlow.before_discUnzipWith_of_infix hd hS h1 h2 _ _
        (Or.inl ⟨u₁ ++ p.1, q.1, by simp⟩))
    · have hmp1 : m ∉ p.1 := fun h => hmx ((ArrowOp.mem_of_mem_splitWord hp m).1 (Or.inl h))
      have hmp2 : m ∉ p.2 := fun h => hmx ((ArrowOp.mem_of_mem_splitWord hp m).1 (Or.inr h))
      have hmq1 : m ∉ q.1 := fun h => hmy ((ArrowOp.mem_of_mem_splitWord hq m).1 (Or.inl h))
      have hmem : (p.1 ++ Mark.wen :: q.1, p.2 ++ Mark.wen :: m :: q.2) ∈
          ArrowOp.splitWord (x ++ Mark.wen :: m :: y) :=
        ArrowOp.mem_splitWord_append hp (ArrowOp.mem_splitWord_cons_wen.2
          ⟨(q.1, m :: q.2), (ArrowOp.mem_splitWord_cons_of_ne hm).2 ⟨q, hq, Or.inr rfl⟩, rfl⟩)
      have hi : swapAdj Mark.wen m (u₁ ++ (p.1 ++ Mark.wen :: q.1)) =
          swapAdj Mark.wen m u₁ ++ (p.1 ++ Mark.wen :: q.1) :=
        ArrowOp.swapAdj_append_right _ _ u₁ _ fun h =>
          (List.mem_append.1 h).elim hmp1 fun h' =>
            (List.mem_cons.1 h').elim hm hmq1
      have ho : swapAdj Mark.wen m (u₂ ++ (p.2 ++ Mark.wen :: m :: q.2)) =
          swapAdj Mark.wen m u₂ ++ (p.2 ++ m :: Mark.wen :: q.2) := by
        rw [ArrowFlow.swapAdj_of_not_mem _ _ u₂ hm2, ← List.append_assoc,
          Mark.swapAdj_append_of_not_mem (u₂ ++ p.2)
            (fun h => (List.mem_append.1 h).elim hm2 hmp2) q.2, List.append_assoc]
      change Finsupp.single (discUnzipWith v c (p.1 ++ Mark.wen :: q.1)
          (p.2 ++ Mark.wen :: m :: q.2) d) (1 : K) +
        ε • Finsupp.single (discUnzipWith v c (p.1 ++ Mark.wen :: q.1)
          (p.2 ++ m :: Mark.wen :: q.2) (d.mapWords (swapAdj Mark.wen m))) 1 ∈ s
      rw [ArrowFlow.discUnzipWith_mapWords hd hd' hS h1 h2 hi ho]
      have hX := valid_discUnzipWith hd hD hs hmem
      exact hrel _ hX (hch _ _) (ArrowFlow.before_discUnzipWith_of_infix hd hS h1 h2 _ _
        (Or.inr ⟨u₂ ++ p.2, q.2, by simp⟩))
  · rw [ArrowFlow.swapAdj_of_not_mem _ _ w hmw, ← ArrowOp.splitSum_add]
    refine ArrowOp.splitSum_mem fun p hp => ?_
    have hmp1 : m ∉ p.1 := fun h => hmw ((ArrowOp.mem_of_mem_splitWord hp m).1 (Or.inl h))
    have hmp2 : m ∉ p.2 := fun h => hmw ((ArrowOp.mem_of_mem_splitWord hp m).1 (Or.inr h))
    change Finsupp.single (discUnzipWith v c p.1 p.2 d) (1 : K) +
      ε • Finsupp.single (discUnzipWith v c p.1 p.2 (d.mapWords (swapAdj Mark.wen m))) 1 ∈ s
    rw [ArrowFlow.discUnzipWith_mapWords hd hd' hS h1 h2
      (ArrowOp.swapAdj_append_right _ _ u₁ p.1 hmp1)
      (ArrowOp.swapAdj_append_right _ _ u₂ p.2 hmp2)]
    have hX := valid_discUnzipWith hd hD hs hp
    exact hrel _ hX (hch _ _) (ArrowFlow.before_discUnzipWith hd hS h1 h2 _ _ hb hmw)

/-- The unzip of a capped edge sends the relation FR for a head, a wen moved past the head of
an arrow, into the span of the relations of arrow diagrams. -/
theorem opLin_discTerms_swapAdj_under_mem_span (v c : ℕ) {d : Diagram Unit} {a : ℕ}
    (hd : d.Valid) (ha : a < d.chords.length) :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single d 1 -
      Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.under a))) 1) ∈
        Submodule.span K (ArrowRel K false) := by
  by_cases hb : Before Mark.wen (Mark.under a) d
  · have h := opLin_discTerms_swapAdj_mem_of K v c (under_ne_wen a) (-1 : K)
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

/-- The unzip of a capped edge sends the relation FR for a tail, a wen moved past the tail of
an arrow with a change of sign, into the span of the relations of arrow diagrams. -/
theorem opLin_discTerms_swapAdj_over_mem_span (v c : ℕ) {d : Diagram Unit} {a : ℕ}
    (hd : d.Valid) (ha : a < d.chords.length) (hb : Before Mark.wen (Mark.over a) d) :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single d 1 +
      Finsupp.single (d.mapWords (swapAdj Mark.wen (Mark.over a))) 1) ∈
        Submodule.span K (ArrowRel K false) := by
  have h := opLin_discTerms_swapAdj_mem_of K v c (over_ne_wen a) (1 : K)
    (s := Submodule.span K (ArrowRel K false)) hd hb fun X hX hch hbX => by
      rw [one_smul]
      exact single_add_single_swapAdj_over_mem_span K hX (by rw [hch]; exact ha) hbX
  rw [one_smul] at h
  rw [map_add]
  exact h

/-- The unzip of a capped edge sends the relation W², two neighbouring wens removed from every
word, into the span of the relations of arrow diagrams. -/
theorem opLin_discTerms_dropWens_mem_span (v c : ℕ) {d : Diagram Unit} (hd : d.Valid)
    (hd' : (d.mapWords dropWens).Valid) :
    opLin K (ArrowOp.discTerms v c) (Finsupp.single d 1 -
      Finsupp.single (d.mapWords dropWens) 1) ∈ Submodule.span K (ArrowRel K false) := by
  rw [map_sub]
  by_cases hD : DiscUnzippable v c d
  swap
  · have hD' : ¬DiscUnzippable v c (d.mapWords dropWens) := fun h =>
      hD ((discUnzippable_reword _ _ v c d).1 h)
    rw [opLin_discTerms_single_of_not K hd hD, opLin_discTerms_single_of_not K hd' hD']
    exact single_sub_single_dropWens_mem_span K hd
  obtain ⟨w, x1, x2, hs, hx1, hx2⟩ := exists_of_discUnzippable hD
  obtain ⟨a₁, u₁, b₁⟩ := x1
  obtain ⟨a₂, u₂, b₂⟩ := x2
  have hS := (ArrowFlow.strandFrom_some hs).1
  obtain ⟨h1, e1⟩ := ArrowFlow.strandInto_some hx1
  obtain ⟨h2, e2⟩ := ArrowFlow.strandInto_some hx2
  have e1' : b₁ = End.leg v 1 := e1
  have e2' : b₂ = End.leg v 2 := e2
  subst e1' e2'
  have hD' : DiscUnzippable v c (d.mapWords dropWens) := (discUnzippable_reword _ _ v c d).2 hD
  have hs' : (d.mapWords dropWens).strandFrom (End.leg v 0) =
      some (End.leg v 0, dropWens w, End.cap c) := by
    have h := strandFrom_edit dropWens
      (E := fun s : Strand => (s.1, dropWens s.2.1, s.2.2)) (fun s => ⟨rfl, rfl⟩) d
      (End.leg v 0)
    rw [hs] at h
    exact h
  have key : ∀ {wi wo wi' wo' : List Mark}, (discUnzipWith v c wi wo d).Valid →
      (discUnzipWith v c wi' wo' (d.mapWords dropWens)).Valid →
      Mark.cancelWens (dropWens u₁ ++ wi') = Mark.cancelWens (u₁ ++ wi) →
      Mark.cancelWens (dropWens u₂ ++ wo') = Mark.cancelWens (u₂ ++ wo) →
      Finsupp.single (discUnzipWith v c wi wo d) (1 : K) -
        Finsupp.single (discUnzipWith v c wi' wo' (d.mapWords dropWens)) 1 ∈
          Submodule.span K (ArrowRel K false) := fun hX hY hi ho =>
    single_sub_single_mem_span_of_cancelWens_eq K hX hY
      (ArrowFlow.mapWords_discUnzipWith_edit (E := fun s => (s.1, dropWens s.2.1, s.2.2))
        (φ := dropWens) hd (fun _ => ⟨rfl, rfl⟩) hd' hS h1 h2
        (fun s _ => by
          have h := Mark.cancelWens_dropWens_append s.2.1 []
          rwa [List.append_nil, List.append_nil] at h)
        (fun l _ => by
          have h := Mark.cancelWens_dropWens_append l []
          rwa [List.append_nil, List.append_nil] at h) hi ho).symm
  rw [opLin_discTerms_single K hd hD hs, opLin_discTerms_single K hd' hD' hs']
  rcases OneArrow.dropWens_cases w with e | ⟨x, y, hw, e⟩
  · rw [e] at hs' ⊢
    rw [← ArrowOp.splitSum_sub]
    refine ArrowOp.splitSum_mem fun p hp => ?_
    have hX := valid_discUnzipWith hd hD hs hp
    have hY := valid_discUnzipWith hd' hD' hs' hp
    exact key hX hY (Mark.cancelWens_dropWens_append u₁ p.1)
      (Mark.cancelWens_dropWens_append u₂ p.2)
  · rw [e] at hs' ⊢
    subst hw
    refine ArrowOp.splitSum_sub_mem_of_dropWens fun p hp q hq => ?_
    have hmem : (p.1 ++ Mark.wen :: Mark.wen :: q.1, p.2 ++ Mark.wen :: Mark.wen :: q.2) ∈
        ArrowOp.splitWord (x ++ Mark.wen :: Mark.wen :: y) :=
      ArrowOp.mem_splitWord_append hp (ArrowOp.mem_splitWord_cons_wen.2
        ⟨(Mark.wen :: q.1, Mark.wen :: q.2), ArrowOp.mem_splitWord_cons_wen.2 ⟨q, hq, rfl⟩,
          rfl⟩)
    have hX := valid_discUnzipWith hd hD hs hmem
    have hY := valid_discUnzipWith hd' hD' hs' (ArrowOp.mem_splitWord_append hp hq)
    exact key hX hY
      ((Mark.cancelWens_dropWens_append u₁ _).trans
        (Mark.cancelWens_append_wen_wen u₁ p.1 q.1).symm)
      ((Mark.cancelWens_dropWens_append u₂ _).trans
        (Mark.cancelWens_append_wen_wen u₂ p.2 q.2).symm)

end ArrowSpace

end WFoamB
