import Canon.Lemmas.WFoam.SKTG.OneChordSteps

/-!
# Families that agree on the two twisted bubbles agree on every diagram with one chord

A chord between two places of a graph is made from the chord of the twisted bubble: cut the graph
at the two places, insert the bubble at the new edge and unzip twice. The two places lie on two
edges, on one edge, on an edge and a closed component, on two closed components or on one.

## Main results

* `WFoamB.SKTG.forall_isOn_agreeing`: agreement on all diagrams with one chord.
* `WFoamB.SKTG.eq_of_twistDiagram`: intertwining families with one value on a graph of every
  skeleton agree once they do on the twisted bubbles.
-/

namespace WFoamB

open Diagram ChordRel

namespace SKTG

/-- The two orders of two letters. -/
theorem eq_of_pair_perm {α : Type*} {x y p q : α} (h : [x, y].Perm [p, q]) :
    (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  rcases List.mem_cons.1 (h.subset (List.mem_cons_self ..)) with rfl | hx
  · exact Or.inl ⟨rfl, List.singleton_perm_singleton.1 h.cons_inv⟩
  · obtain rfl := List.mem_singleton.1 hx
    exact Or.inr ⟨rfl, List.singleton_perm_singleton.1 (h.trans (List.Perm.swap ..)).cons_inv⟩

/-- The ways to share the two ends of one chord among words that are not empty. -/
theorem words_of_flatten_perm : ∀ {W : List (List Mark)}, (∀ w ∈ W, w ≠ []) →
    W.flatten.Perm [Mark.over 0, Mark.under 0] →
    W = [[Mark.over 0, Mark.under 0]] ∨ W = [[Mark.under 0, Mark.over 0]] ∨
      W = [[Mark.over 0], [Mark.under 0]] ∨ W = [[Mark.under 0], [Mark.over 0]]
  | [], _, h => by simp at h
  | [[]], hne, _ | [] :: _ :: _, hne, _ => absurd rfl (hne [] (List.mem_cons_self ..))
  | [[x]], _, h | (x :: y :: z :: _) :: _, _, h => by simpa using h.length_eq
  | [[x, y]], _, h => by
    rcases eq_of_pair_perm (show [x, y].Perm _ by simpa using h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      <;> simp
  | (x :: w) :: [] :: _, hne, _ =>
    absurd rfl (hne [] (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  | (x :: y :: []) :: (z :: w) :: _, _, h => by simpa using h.length_eq
  | [x] :: (y :: z :: _) :: _, _, h => by simpa using h.length_eq
  | [[x], [y]], _, h => by
    rcases eq_of_pair_perm (show [x, y].Perm _ by simpa using h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      <;> simp
  | [x] :: [y] :: (z :: w) :: _, _, h => by simpa using h.length_eq
  | [x] :: [y] :: [] :: _, hne, _ => absurd rfl (hne [] (by simp))

/-- A graph cut at two places has a skeleton. -/
theorem hasSkeleton_cut {k : ℕ} {vs : List Bool} {R : List Strand} {a c : End}
    {loops : List (List Mark)}
    (h : (a :: c :: endsOf R).Perm
      (skelEnds k vs.length 0 ++ [End.leg (vs.length + 1) 1, End.leg (vs.length + 1) 2])) :
    (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a c R) loops
      ([] : List Unit)).HasSkeleton := by
  show (endsOf _).Perm (skelEnds k (vs ++ [true, false]).length 0)
  rw [List.length_append, show [true, false].length = 1 + 1 from rfl, ← Nat.add_assoc,
    skelEnds_succ, skelEnds_succ]
  rw [List.perm_iff_count] at h ⊢
  intro x
  have := h x
  simp only [cutStrands, endsOf_cons, strands_mk, List.count_cons, List.count_append,
    List.count_nil] at this ⊢
  omega

/-- The ends of the other edges of a skeleton. -/
theorem mem_of_perm_append {P S : List End} {rest : List Strand} (h : (P ++ endsOf rest).Perm S)
    {s : Strand} (hs : s ∈ rest) : s.1 ∈ S ∧ s.2.2 ∈ S :=
  ⟨h.subset (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, by simp⟩)),
    h.subset (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, by simp⟩))⟩

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
  {U : Op₁ × Kind → W →ₗ[K] W} {B : Sym₂ → W →ₗ[K] W →ₗ[K] W}
  {F G : ∀ α, sKTG.Obj α → ℕ → W} {m : ℕ}
  {Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
variable (hZ : IsHomomorphicExpansionU K Z) (hF0 : Intertwines U B F 0) (hF : Intertwines U B F m)
  (hG : Intertwines U B G m) (h0 : ∀ α (x y : sKTG.Obj α), F α x 0 = F α y 0)
  (hm : ∀ j < m, ∀ α x, F α x j = G α x j) (hz : ∀ α x, F α x 0 = G α x 0)
  (hgen : ∀ g : Diagram Unit, IsGraph g → g.caps = 0 → Mark.wen ∉ g.marks →
    (g.ends = 1 ∨ g.ends = 2) → ∃ s : sKTGSig.Kind, (Quot.mk _ g : Skeleton) = s.1)
  (htw : ∀ (α : sKTGSig.Kind) (x : sKTG.Obj α) (up : Bool),
    x.1 = Quot.mk _ (twistDiagram up) → F α x m = G α x m)

include hZ hF0 hF hG h0 hm hz hgen htw

/-- A chord glued into a graph with empty words is good. -/
theorem goodChord_cut {k : ℕ} {vs : List Bool} {R : List Strand} {a c : End}
    {loops : List (List Mark)} (hk : k = 1 ∨ k = 2) (hR : ∀ s ∈ R, s.2.1 = [])
    (hl : ∀ w ∈ loops, w = [])
    (h : (a :: c :: endsOf R).Perm
      (skelEnds k vs.length 0 ++ [End.leg (vs.length + 1) 1, End.leg (vs.length + 1) 2]))
    (hout : ∀ l : Leg, l = 1 ∨ l = 2 → End.leg (vs.length + 1) l = a ∨
      End.leg (vs.length + 1) l = c ∨ ∃ s ∈ R, s.1 = End.leg (vs.length + 1) l) :
    GoodChord Z F G m (reglue vs.length
      (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a c R) loops [])) := by
  have hh := hasSkeleton_cut (loops := loops) h
  have hmk : (Diagram.mk k (vs ++ [true, false]) 0 (cutStrands vs.length a c R) loops
      ([] : List Unit)).marks = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    rcases Diagram.mem_marks.1 hx with ⟨s, hs, hx⟩ | ⟨w, hw, hx⟩
    · simp only [cutStrands, strands_mk, List.mem_cons] at hs
      rcases hs with rfl | rfl | rfl | hs
      all_goals first
        | simp at hx
        | simp [hR s hs] at hx
    · simp [hl w hw] at hx
  obtain ⟨s, hs⟩ := hgen _ ⟨⟨hh, by simp [hmk]⟩, rfl⟩ rfl (by simp [hmk]) hk
  exact goodChord_reglue hZ hF0 hF hG h0 hm hz (goodChord_twistChord hZ htw) hh hout hs

section Forms

variable {k : ℕ} {vs : List Bool} {rest : List Strand} {loops : List (List Mark)} {a b c e : End}
  (hk : k = 1 ∨ k = 2) (hrw : ∀ s ∈ rest, s.2.1 = []) (hlw : ∀ w ∈ loops, w = [])

include hk hrw hlw

/-- A chord between two edges is good. -/
theorem goodChord_two_edges
    (h : ([a, b, c, e] ++ endsOf rest).Perm (skelEnds k vs.length 0)) :
    GoodChord Z F G m (Diagram.mk k vs 0
      ((a, [Mark.over 0], b) :: (c, [Mark.under 0], e) :: rest) loops [()]) := by
  have hcut : (a :: c :: endsOf ((End.leg (vs.length + 1) 1, [], b) ::
      (End.leg (vs.length + 1) 2, [], e) :: rest)).Perm
      (skelEnds k vs.length 0 ++ [End.leg (vs.length + 1) 1, End.leg (vs.length + 1) 2]) := by
    rw [List.perm_iff_count] at h ⊢
    intro x
    have := h x
    simp only [endsOf_cons, List.count_cons, List.count_append, List.count_nil] at this ⊢
    omega
  rw [← reglue_two_edges (fun s hs => mem_of_perm_append h hs) (h.subset (by simp))
    (h.subset (by simp)) (h.subset (by simp)) (h.subset (by simp)) (hasSkeleton_cut hcut)]
  exact goodChord_cut hZ hF0 hF hG h0 hm hz hgen htw hk (by simpa using hrw) hlw hcut
    (by rintro l (rfl | rfl) <;> simp)

/-- A chord on one edge is good. -/
theorem goodChord_one_edge
    (h : ([a, b] ++ endsOf rest).Perm (skelEnds k vs.length 0)) :
    GoodChord Z F G m (Diagram.mk k vs 0
      ((a, [Mark.over 0, Mark.under 0], b) :: rest) loops [()]) := by
  have hcut : (a :: End.leg (vs.length + 1) 1 ::
      endsOf ((End.leg (vs.length + 1) 2, [], b) :: rest)).Perm
      (skelEnds k vs.length 0 ++ [End.leg (vs.length + 1) 1, End.leg (vs.length + 1) 2]) := by
    rw [List.perm_iff_count] at h ⊢
    intro x
    have := h x
    simp only [endsOf_cons, List.count_cons, List.count_append, List.count_nil] at this ⊢
    omega
  rw [← reglue_one_edge (fun s hs => mem_of_perm_append h hs) (h.subset (by simp))
    (h.subset (by simp)) (hasSkeleton_cut hcut)]
  exact goodChord_cut hZ hF0 hF hG h0 hm hz hgen htw hk (by simpa using hrw) hlw hcut
    (by rintro l (rfl | rfl) <;> simp)

/-- A chord between an edge and a closed component is good. -/
theorem goodChord_edge_loop
    (h : ([a, b] ++ endsOf rest).Perm (skelEnds k vs.length 0)) :
    GoodChord Z F G m (Diagram.mk k vs 0
      ((a, [Mark.over 0], b) :: rest) ([Mark.under 0] :: loops) [()]) := by
  have hcut : (a :: End.leg (vs.length + 1) 2 ::
      endsOf ((End.leg (vs.length + 1) 1, [], b) :: rest)).Perm
      (skelEnds k vs.length 0 ++ [End.leg (vs.length + 1) 1, End.leg (vs.length + 1) 2]) := by
    rw [List.perm_iff_count] at h ⊢
    intro x
    have := h x
    simp only [endsOf_cons, List.count_cons, List.count_append, List.count_nil] at this ⊢
    omega
  rw [← reglue_edge_loop (fun s hs => mem_of_perm_append h hs) (h.subset (by simp))
    (h.subset (by simp)) (hasSkeleton_cut hcut)]
  exact goodChord_cut hZ hF0 hF hG h0 hm hz hgen htw hk (by simpa using hrw) hlw hcut
    (by rintro l (rfl | rfl) <;> simp)

/-- A chord between two closed components is good. -/
theorem goodChord_two_loops
    (h : ([] ++ endsOf rest).Perm (skelEnds k vs.length 0)) :
    GoodChord Z F G m (Diagram.mk k vs 0
      rest ([Mark.over 0] :: [Mark.under 0] :: loops) [()]) := by
  have hcut : (End.leg (vs.length + 1) 1 :: End.leg (vs.length + 1) 2 :: endsOf rest).Perm
      (skelEnds k vs.length 0 ++ [End.leg (vs.length + 1) 1, End.leg (vs.length + 1) 2]) := by
    rw [List.perm_iff_count] at h ⊢
    intro x
    have := h x
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢
    omega
  rw [← reglue_two_loops (fun s hs => mem_of_perm_append h hs) (hasSkeleton_cut hcut)]
  exact goodChord_cut hZ hF0 hF hG h0 hm hz hgen htw hk (by simpa using hrw) hlw hcut
    (by rintro l (rfl | rfl) <;> simp)

/-- A chord on one closed component is good. -/
theorem goodChord_one_loop
    (h : ([] ++ endsOf rest).Perm (skelEnds k vs.length 0)) :
    GoodChord Z F G m (Diagram.mk k vs 0
      rest ([Mark.under 0, Mark.over 0] :: loops) [()]) := by
  have hcut : (End.leg (vs.length + 1) 2 :: End.leg (vs.length + 1) 1 :: endsOf rest).Perm
      (skelEnds k vs.length 0 ++ [End.leg (vs.length + 1) 1, End.leg (vs.length + 1) 2]) := by
    rw [List.perm_iff_count] at h ⊢
    intro x
    have := h x
    simp only [List.count_cons, List.count_append, List.count_nil] at this ⊢
    omega
  rw [← reglue_one_loop (fun s hs => mem_of_perm_append h hs) (hasSkeleton_cut hcut)]
  exact goodChord_cut hZ hF0 hF hG h0 hm hz hgen htw hk (by simpa using hrw) hlw hcut
    (by rintro l (rfl | rfl) <;> simp)

end Forms

/-- A diagram with one chord whose first end comes first is good. -/
theorem goodChord_of_first {k : ℕ} {vs : List Bool} {S M P : List Strand}
    {L ML PL : List (List Mark)} (hk : k = 1 ∨ k = 2) (hS : S.Perm (M ++ P))
    (hP : ∀ s ∈ P, s.2.1 = []) (hL : L.Perm (ML ++ PL)) (hPL : ∀ w ∈ PL, w = [])
    (hE : (endsOf S).Perm (skelEnds k vs.length 0))
    (hW : M.map (fun s => s.2.1) ++ ML = [[Mark.over 0, Mark.under 0]] ∨
      M.map (fun s => s.2.1) ++ ML = [[Mark.over 0], [Mark.under 0]]) :
    GoodChord Z F G m (Diagram.mk k vs 0 S L [()]) := by
  obtain ⟨s, hs⟩ := hgen strandGraph ⟨by decide, rfl⟩ rfl (by decide) (Or.inr rfl)
  have fin : ∀ {L₁ : List (List Mark)}, L₁.Perm L →
      GoodChord Z F G m (Diagram.mk k vs 0 (M ++ P) L₁ [()]) →
      GoodChord Z F G m (Diagram.mk k vs 0 S L [()]) := fun hL₁ h =>
    (goodChord_loops_perm hZ hF0 hF hG h0 hm hz hs hL₁ h).of_relisted
      ⟨rfl, rfl, rfl, rfl, hS, rfl⟩
  have hE' := (hS.flatMap_right _).symm.trans hE
  rcases M with _ | ⟨⟨a, w, b⟩, _ | ⟨⟨c, w', e⟩, _ | ⟨r, M⟩⟩⟩
  · rcases hW with hW | hW <;> obtain rfl : ML = _ := hW
    · refine fin hL.symm ((goodChord_one_loop hZ hF0 hF hG h0 hm hz hgen htw hk hP hPL
        hE').of_relisted ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, ?_⟩)
      simp only [loops_mk, List.singleton_append, List.map_id']
      exact congrArg (· :: _) (Cycle.coe_eq_coe.2 ⟨1, rfl⟩)
    · exact fin hL.symm (goodChord_two_loops hZ hF0 hF hG h0 hm hz hgen htw hk hP hPL hE')
  · rcases hW with hW | hW <;> simp at hW <;> obtain ⟨rfl, rfl⟩ := hW
    · exact fin hL.symm (goodChord_one_edge hZ hF0 hF hG h0 hm hz hgen htw hk hP hPL hE')
    · exact fin hL.symm (goodChord_edge_loop hZ hF0 hF hG h0 hm hz hgen htw hk hP hPL hE')
  · rcases hW with hW | hW <;> simp at hW
    obtain ⟨rfl, rfl, rfl⟩ := hW
    exact fin hL.symm (goodChord_two_edges hZ hF0 hF hG h0 hm hz hgen htw hk hP hPL hE')
  · rcases hW with hW | hW <;> simp at hW

/-- **The families agree on every diagram with one chord.** -/
theorem forall_isOn_agreeing (t : sKTGSig.Kind) (d : Diagram Unit) (hd : ChordSpace.IsOn t d)
    (h1 : d.chords.length = 1) : ChordSpace.of K d ∈ Agreeing Z F G m t := by
  refine GoodChord.mem ?_ hd
  obtain ⟨⟨⟨hsk, hch⟩, hcap, hwen, hk⟩, -⟩ := hd
  have hc : d.chords = [()] := List.eq_replicate_iff.2 ⟨h1, fun _ _ => rfl⟩
  have he : Diagram.mk d.ends d.vertices 0 d.strands d.loops [()] = d := by
    have h := mk_eta d
    rwa [hcap, hc] at h
  have hE : (endsOf d.strands).Perm (skelEnds d.ends d.vertices.length 0) := by
    have h : d.strandEnds.Perm d.skeletonEnds := hsk
    rwa [skeletonEnds_eq, hcap] at h
  have hfl : (d.words.filter fun w => decide (w ≠ [])).flatten = d.marks := by
    unfold Diagram.marks
    induction d.words with
    | nil => rfl
    | cons w l ih => cases w <;> simp_all
  have hm2 : d.marks.Perm [Mark.over 0, Mark.under 0] := by
    have h : (d.marks.filter fun x => x ≠ Mark.wen).Perm
        ((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]) := hch
    rwa [h1, List.filter_eq_self.2 fun x hx =>
      decide_eq_true (ne_of_mem_of_not_mem hx hwen)] at h
  have hW := words_of_flatten_perm (W := d.words.filter fun w => decide (w ≠ []))
    (fun w hw => of_decide_eq_true (List.mem_filter.1 hw).2) (hfl ▸ hm2)
  have hWe : d.words.filter (fun w => decide (w ≠ [])) =
      (d.strands.filter fun s => decide (s.2.1 ≠ [])).map (fun s => s.2.1) ++
        d.loops.filter (fun w => decide (w ≠ [])) := by
    simp [Diagram.words, List.filter_map, Function.comp_def]
  rw [hWe] at hW
  have hS := (List.filter_append_perm (fun s : Strand => decide (s.2.1 ≠ [])) d.strands).symm
  have hL := (List.filter_append_perm (fun w : List Mark => decide (w ≠ [])) d.loops).symm
  have hP : ∀ s ∈ d.strands.filter (fun s => !decide (s.2.1 ≠ [])), s.2.1 = [] :=
    fun s hs => by simpa using (List.mem_filter.1 hs).2
  have hPL : ∀ w ∈ d.loops.filter (fun w => !decide (w ≠ [])), w = [] :=
    fun w hw => by simpa using (List.mem_filter.1 hw).2
  generalize d.strands.filter (fun s => decide (s.2.1 ≠ [])) = M at hW hS
  generalize d.strands.filter (fun s => !decide (s.2.1 ≠ [])) = P at hP hS
  generalize d.loops.filter (fun w => decide (w ≠ [])) = ML at hW hL
  generalize d.loops.filter (fun w => !decide (w ≠ [])) = PL at hPL hL
  have first : ∀ h, GoodChord Z F G m (Diagram.mk d.ends d.vertices 0 d.strands d.loops [()]) :=
    fun h => goodChord_of_first hZ hF0 hF hG h0 hm hz hgen htw hk hS hP hL hPL hE h
  let σ : Mark → Mark := fun z =>
    if z = Mark.over 0 then Mark.under 0 else if z = Mark.under 0 then Mark.over 0 else z
  have second : ((M.map fun s => (s.1, s.2.1.map σ, s.2.2)).map (fun s => s.2.1) ++
        ML.map (List.map σ) = [[Mark.over 0, Mark.under 0]] ∨
      (M.map fun s => (s.1, s.2.1.map σ, s.2.2)).map (fun s => s.2.1) ++
        ML.map (List.map σ) = [[Mark.over 0], [Mark.under 0]]) → GoodChord Z F G m d := fun h => by
    have hX := goodChord_of_first hZ hF0 hF hG h0 hm hz hgen htw hk
      (S := d.strands.map fun s => (s.1, s.2.1.map σ, s.2.2)) (vs := d.vertices)
      (P := P.map fun s => (s.1, s.2.1.map σ, s.2.2)) (L := d.loops.map (List.map σ))
      (PL := PL.map (List.map σ))
      (by simpa using hS.map fun s : Strand => (s.1, s.2.1.map σ, s.2.2))
      (by intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; simp [hP y hy])
      (by simpa using hL.map (List.map σ))
      (by intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; simp [hPL y hy])
      (by simpa [endsOf, List.flatMap_map] using hE) h
    refine hX.of_rewritten (Or.inr (Or.inr ⟨0, ?_⟩)) ⟨⟨hsk, hch⟩, hcap, hwen, hk⟩
    have hσ : ∀ z, σ (σ z) = z := fun z => by
      simp only [σ]
      split_ifs <;> simp_all
    conv_lhs => rw [← he]
    show _ = Diagram.mapMarks σ _
    simp [mapMarks, List.map_map, Function.comp_def, hσ]
  have hc2 : (M.map fun s => (s.1, s.2.1.map σ, s.2.2)).map (fun s => s.2.1) ++
      ML.map (List.map σ) = (M.map (fun s => s.2.1) ++ ML).map (List.map σ) := by
    simp [List.map_map, Function.comp_def]
  rcases hW with h | h | h | h
  · exact he ▸ first (Or.inl h)
  · exact second (Or.inl (by rw [hc2, h]; simp [σ]))
  · exact he ▸ first (Or.inr h)
  · exact second (Or.inr (by rw [hc2, h]; simp [σ]))

omit hF0 hF hG hm htw in
include hZ h0 hz hgen in
/-- **Two families of values agree** when one intertwines the operations in every degree and, in
every degree below which they agree, the other does and they agree on the two twisted bubbles and
on one graph of every skeleton. -/
theorem eq_of_twistDiagram (hF : ∀ k, Intertwines U B F k)
    (h : ∀ k, (∀ l < k, ∀ α x, F α x l = G α x l) → Intertwines U B G k ∧
      (∀ (α : sKTGSig.Kind) (x : sKTG.Obj α) (up : Bool),
        x.1 = Quot.mk _ (twistDiagram up) → F α x k = G α x k) ∧
      ∀ α, ∃ y : sKTG.Obj α, F α y k = G α y k)
    (k : ℕ) (α : sKTGSig.Kind) (x : sKTG.Obj α) : F α x k = G α x k :=
  eq_of_forall_agreeing hZ h0 hz hF (fun k hk =>
    have hh := h k hk
    ⟨hh.1, forall_isOn_agreeing hZ (hF 0) (hF k) hh.1 h0 hk hz hgen hh.2.1, hh.2.2⟩) k α x

end SKTG

end WFoamB
