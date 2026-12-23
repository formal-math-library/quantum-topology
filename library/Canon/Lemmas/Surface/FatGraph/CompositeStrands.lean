/-
The strands and junctions of a composite of fat maps.
-/
import Canon.Lemmas.Surface.FatGraph.BlowUpMap
import Canon.Lemmas.Surface.FatGraph.Composition

/-!
# Strands of composites

A fat map `p` is the lexicographic composite of `g` after `f` when its word is the image of the
word of `f` and its strands are ordered first by the strands of `g` below them and then by those
of `f`.

* `Surface.FatGraph.FatMap.IsLexComp`: this property.
* `Surface.FatGraph.FatMap.IsLexComp.lift`: the strand over a pair of strands.
* `Surface.FatGraph.FatMap.IsLexComp.junction_lift`: junctions between strands over different
  strands of `g` are those of `g`.
* `Surface.FatGraph.FatMap.IsLexComp.wordImage_junction`: the image of a junction of `f` at a
  marked vertex.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H K : FatGraph}

namespace FatMap

/-- The map `p` is `g` after `f`, with the strands ordered first by the strands of `g` and then
by those of `f`. -/
structure IsLexComp (p : FatMap G K) (g : FatMap H K) (f : FatMap G H) : Prop where
  /-- The word is the image of the word. -/
  word_eq : ∀ d, p.word d = g.wordImage (f.word d)
  /-- The order is lexicographic. -/
  lt_iff : ∀ (s s' : f.Strands) (t t' : g.Strands) (x x' : p.Strands),
    t.1 = s.over → t'.1 = s'.over → x.1 = s.1 → (x.2 : ℕ) = g.offset f s.1 s.2 + t.2 →
    x'.1 = s'.1 → (x'.2 : ℕ) = g.offset f s'.1 s'.2 + t'.2 →
    (p.lt x x' ↔ g.lt t t' ∨ (t = t' ∧ f.lt s s'))

variable {f : FatMap G H} {g : FatMap H K} {p : FatMap G K}

theorem offset_succ {d : G.Dart} {i : ℕ} (h : i < (f.word d).length) :
    g.offset f d (i + 1) = g.offset f d i + (g.word ((f.word d)[i])).length := by
  rw [offset, offset, List.take_succ_eq_append_getElem h, WalkMap.wordImage_append]
  simp

theorem offset_pos {d : G.Dart} {i : ℕ} (h0 : 0 < i) (h : i ≤ (f.word d).length) :
    0 < g.offset f d i := by
  have hl := List.length_pos_of_ne_nil (g.word_ne_nil ((f.word d)[0]'(by omega)))
  have h1 := offset_succ (f := f) (g := g) (d := d) (i := 0) (by omega)
  rw [offset_zero, Nat.zero_add] at h1
  have := g.offset_mono f d (i := 1) (show 1 ≤ i by omega)
  omega

namespace IsLexComp

variable (hp : p.IsLexComp g f)

include hp in
theorem offset_add_lt (s : f.Strands) (t : g.Strands) (ht : t.1 = s.over) :
    g.offset f s.1 s.2 + t.2 < (p.word s.1).length := by
  have h1 := offset_succ (f := f) (g := g) s.2.2
  have h2 := g.offset_mono f s.1 (i := (s.2 : ℕ) + 1) (j := (f.word s.1).length) s.2.2
  have h3 : (g.word t.1).length = (g.word ((f.word s.1)[(s.2 : ℕ)])).length := by rw [ht]; rfl
  have := t.2.2
  rw [g.offset_length f, WalkMap.comp_word] at h2
  rw [hp.word_eq]
  omega

/-- The strand of the composite over a strand of `f` and a strand of `g` in its image. -/
def lift (s : f.Strands) (t : g.Strands) (ht : t.1 = s.over) : p.Strands :=
  ⟨s.1, ⟨g.offset f s.1 s.2 + t.2, hp.offset_add_lt s t ht⟩⟩

variable {hp} {s s' s'' : f.Strands} {t t' t'' : g.Strands} {ht : t.1 = s.over}
  {ht' : t'.1 = s'.over} {ht'' : t''.1 = s''.over}

theorem lt_lift : p.lt (hp.lift s t ht) (hp.lift s' t' ht') ↔
    g.lt t t' ∨ (t = t' ∧ f.lt s s') :=
  hp.lt_iff s s' t t' _ _ ht ht' rfl rfl rfl rfl

theorem lt_lift_of_lt (h : g.lt t t') : p.lt (hp.lift s t ht) (hp.lift s' t' ht') :=
  lt_lift.2 (.inl h)

theorem getElem_word {d : G.Dart} {i j : ℕ} (hi : i < (f.word d).length)
    (hj : j < (g.word ((f.word d)[i])).length) {h : g.offset f d i + j < (p.word d).length}
    (hp : p.IsLexComp g f) :
    (p.word d)[g.offset f d i + j] = (g.word ((f.word d)[i]))[j] := by
  rw [List.getElem_of_eq (hp.word_eq d) h]
  have e : f.word d = (f.word d).take i ++ (f.word d)[i] :: (f.word d).drop (i + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have e' : g.wordImage (f.word d) = g.wordImage ((f.word d).take i) ++
      (g.word ((f.word d)[i]) ++ g.wordImage ((f.word d).drop (i + 1))) := by
    conv_lhs => rw [e]
    rw [WalkMap.wordImage_append, WalkMap.wordImage_cons]
  rw [List.getElem_of_eq e', List.getElem_append_right (by exact Nat.le_add_right _ _),
    List.getElem_append_left (by simpa [offset] using hj)]
  simp only [offset, Nat.add_sub_cancel_left]

theorem over_lift : (hp.lift s t ht).over = t.over := by
  revert ht
  obtain ⟨e, j⟩ := t
  intro ht
  change e = s.over at ht
  subst e
  exact getElem_word s.2.2 j.2 hp

theorem lift_first {d : G.Dart} (ht : (g.first (f.base d)).1 = (f.first d).over) :
    hp.lift (f.first d) (g.first (f.base d)) ht = p.first d :=
  strand_ext rfl rfl

theorem lift_congr (e : s = s') (e' : t = t') : hp.lift s t ht = hp.lift s' t' ht' := by
  subst e e'
  rfl

theorem isMarked_lift : (hp.lift s t ht).IsMarked ↔ s.IsMarked ∧ (t.2 : ℕ) = 0 := by
  constructor
  · rintro ⟨h, hm⟩
    have h' : g.offset f s.1 s.2 + t.2 = 0 := h
    refine ⟨⟨?_, hm⟩, by omega⟩
    by_contra h0
    have := offset_pos (f := f) (g := g) (Nat.pos_of_ne_zero h0) s.2.2.le
    omega
  · rintro ⟨⟨h, hm⟩, h'⟩
    refine ⟨?_, hm⟩
    show g.offset f s.1 s.2 + t.2 = 0
    rw [h, h', offset_zero]

/-- Across an interior point of a strand of `g`. -/
theorem sameVertex_lift_cross (h : (t.2 : ℕ) ≠ 0)
    (he : (g.strandCross t h).1 = (f.strandRev s).over) :
    (hp.lift (f.strandRev s) (g.strandCross t h) he).SameVertex (hp.lift s t ht) := by
  have hj := t.2.2
  have hi := s.2.2
  have h3 : (g.word t.1).length = (g.word ((f.word s.1)[(s.2 : ℕ)])).length := by rw [ht]; rfl
  have e1 := g.offset_rev f s.1 (i := (s.2 : ℕ) + 1) hi
  have e2 := offset_succ (f := f) (g := g) hi
  rw [show (f.word s.1).length - ((s.2 : ℕ) + 1) = (f.word s.1).length - 1 - s.2 by omega] at e1
  refine .inr ⟨?_, .inr ⟨(G.τ_τ _).symm, ?_⟩⟩
  · simp only [lift, strandCross, strandRev]
    omega
  · simp only [lift, strandCross, strandRev]
    rw [p.length_word_reverse, hp.word_eq]
    rw [WalkMap.comp_word] at e1
    omega

/-- The lifts of first strands of two strands starting at one vertex start at one vertex. -/
theorem sameVertex_lift (h : s.SameVertex s') (h0 : (t.2 : ℕ) = 0) (h0' : (t'.2 : ℕ) = 0) :
    (hp.lift s t ht).SameVertex (hp.lift s' t' ht') := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h | ⟨h₂, h₃⟩⟩
  · exact .inl ⟨by simp [lift, h₁, h0, offset_zero], by simp [lift, h₂, h0', offset_zero], h₃⟩
  · subst h
    refine .inr ⟨?_, .inl (strand_ext rfl (by simp [lift, h0, h0']))⟩
    have := offset_pos (f := f) (g := g) (Nat.pos_of_ne_zero h₁) s.2.2.le
    simp only [lift]
    omega
  · have := offset_pos (f := f) (g := g) (Nat.pos_of_ne_zero h₁) s.2.2.le
    refine .inr ⟨by simp only [lift]; omega, .inr ⟨h₂, ?_⟩⟩
    have e := g.offset_rev f s.1 (i := (s.2 : ℕ)) s.2.2.le
    have e' : g.offset f s'.1 s'.2 =
        g.offset f (G.τ s.1) ((f.word s.1).length - (s.2 : ℕ)) := by
      exact congrArg₂ (g.offset f) h₂ (by omega)
    simp only [lift, h0, h0']
    rw [hp.word_eq]
    rw [WalkMap.comp_word] at e
    omega

/-- The cyclic order of two strands of `g` and of a third one is kept. -/
theorem cycBtw_lift (h : CycBtw g.lt t t' t'') :
    CycBtw p.lt (hp.lift s t ht) (hp.lift s' t' ht') (hp.lift s'' t'' ht'') := by
  unfold CycBtw at h ⊢
  simp only [over_lift]
  rcases h with h | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, d⟩
  · exact .inl h
  · exact .inr (.inl ⟨a, b, c, lt_lift_of_lt d⟩)
  · exact .inr (.inr (.inl ⟨a, b, c, lt_lift_of_lt d⟩))
  · exact .inr (.inr (.inr (.inl ⟨a, b, c, lt_lift_of_lt d⟩)))
  · exact .inr (.inr (.inr (.inr ⟨a, b,
      d.imp (And.imp lt_lift_of_lt lt_lift_of_lt)
        (Or.imp (And.imp lt_lift_of_lt lt_lift_of_lt) (And.imp lt_lift_of_lt lt_lift_of_lt))⟩)))

/-- Two strands over one strand of `g` and one over another. -/
theorem cycBtw_lift_of_eq (htt : t = t') (hne : t' ≠ t'') (hv : K.SameVertex t.over t''.over)
    (h : f.lt s s') :
    CycBtw p.lt (hp.lift s t ht) (hp.lift s' t' ht') (hp.lift s'' t'' ht'') := by
  subst htt
  unfold CycBtw
  simp only [over_lift]
  by_cases ho : t.over = t''.over
  · refine .inr (.inr (.inr (.inr ⟨trivial, ho, ?_⟩)))
    rcases g.lt_total t t'' ho hne with l | l
    · exact .inl ⟨lt_lift.2 (.inr ⟨rfl, h⟩), lt_lift_of_lt l⟩
    · exact .inr (.inr ⟨lt_lift_of_lt l, lt_lift.2 (.inr ⟨rfl, h⟩)⟩)
  · exact .inr (.inl ⟨trivial, ho, hv, lt_lift.2 (.inr ⟨rfl, h⟩)⟩)

/-- The first strands keep the cyclic order of the strands of `f` over one vertex. -/
theorem cycBtw_lift_first (ht₀ : (g.first s.over).1 = s.over)
    (ht₁ : (g.first s'.over).1 = s'.over) (ht₂ : (g.first s''.over).1 = s''.over)
    (h : CycBtw f.lt s s' s'') :
    CycBtw p.lt (hp.lift s (g.first s.over) ht₀) (hp.lift s' (g.first s'.over) ht₁)
      (hp.lift s'' (g.first s''.over) ht₂) := by
  have hv : ∀ {a b : f.Strands}, H.SameVertex a.over b.over →
      K.SameVertex (g.first a.over).over (g.first b.over).over := fun h =>
    g.sameVertex_over (g.sameVertex_first h)
  have hne : ∀ {a b : H.Dart}, a ≠ b → g.first a ≠ g.first b := fun h e =>
    h (g.first_injective e)
  rcases h with h | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, d⟩
  · exact cycBtw_lift (g.ordered _ _ _ rfl rfl rfl h)
  · exact cycBtw_lift_of_eq (by rw [a]) (hne (a ▸ b)) (hv c) d
  · exact p.cycBtw_rotate (p.cycBtw_rotate
      (cycBtw_lift_of_eq (by rw [a]) (hne (a ▸ Ne.symm b)) (hv c.symm) d))
  · exact p.cycBtw_rotate
      (cycBtw_lift_of_eq (by rw [a]) (hne b) (hv (a ▸ c)) d)
  · have l : ∀ {x y : f.Strands} {hx : (g.first x.over).1 = x.over}
        {hy : (g.first y.over).1 = y.over}, f.lt x y →
        p.lt (hp.lift x (g.first x.over) hx) (hp.lift y (g.first y.over) hy) := fun l =>
      lt_lift.2 (.inr ⟨by rw [f.lt_over _ _ l], l⟩)
    refine .inr (.inr (.inr (.inr ⟨?_, ?_, d.imp (And.imp l l)
      (Or.imp (And.imp l l) (And.imp l l))⟩)))
    · rw [over_lift, over_lift, a]
    · rw [over_lift, over_lift, b]

theorem arcLen_lift (hne : ¬ (t = t' ∧ f.lt s s')) :
    p.arcLen (hp.lift s t ht) (hp.lift s' t' ht') = g.arcLen t t' := by
  simp only [arcLen, over_lift, lt_lift, hne, or_false]

theorem forwardArc_lift (hne : ¬ (t = t' ∧ f.lt s s')) :
    p.forwardArc (hp.lift s t ht) (hp.lift s' t' ht') = g.forwardArc t t' := by
  rw [forwardArc_eq, forwardArc_eq, arcLen_lift hne, over_lift]

theorem forwardArc_lift_of_lt (htt : t = t') (h : f.lt s s') :
    p.forwardArc (hp.lift s t ht) (hp.lift s' t' ht') = [] := by
  rw [forwardArc_eq, p.arcLen_of_lt (lt_lift.2 (.inr ⟨htt, h⟩))]
  rfl

/-- The junction of two lifts at one unmarked vertex of the subdivision of `g`. -/
theorem junction_lift (htt : t.SameVertex t') (htu : ¬ t.IsMarked)
    (hxy : (hp.lift s t ht).SameVertex (hp.lift s' t' ht')) :
    p.junction (hp.lift s t ht) (hp.lift s' t' ht') = g.junction t t' := by
  have htu' : ¬ t'.IsMarked := fun h => htu ((g.isMarked_iff_of_sameVertex htt).2 h)
  have hx : ¬ (hp.lift s t ht).IsMarked := fun h =>
    htu ⟨(isMarked_lift.1 h).2, by
      rw [ht]
      exact f.over_mem_marked (isMarked_lift.1 h).1⟩
  by_cases hm : t.over ∈ K.marked
  swap
  · rw [g.junction_of_notMem htt hm, p.junction_of_notMem hxy (by rwa [over_lift])]
  obtain ⟨m, hm', hmv⟩ := p.exists_isMarked_over hm
  -- a marked strand of the composite lies over marked strands
  obtain ⟨sm, tm, htm, rfl⟩ : ∃ (sm : f.Strands) (tm : g.Strands) (htm : tm.1 = sm.over),
      hp.lift sm tm htm = m := by
    refine ⟨f.first m.1, g.first (f.base m.1), (f.over_first m.1).symm, ?_⟩
    refine strand_ext rfl ?_
    show 0 + 0 = (m.2 : ℕ)
    rw [hm'.1]
  obtain ⟨hsm, htm0⟩ := isMarked_lift.1 hm'
  have htmm : tm.IsMarked := ⟨htm0, htm ▸ f.over_mem_marked hsm⟩
  rw [over_lift] at hmv
  by_cases htt' : t = t'
  · rw [show g.junction t t' = [] by rw [htt', junction_self]]
    by_cases hxy' : hp.lift s t ht = hp.lift s' t' ht'
    · rw [hxy', junction_self]
    have hss : s ≠ s' := fun e => hxy' (lift_congr e htt')
    have hne : t' ≠ tm := fun e => htu' (e ▸ htmm)
    have hne' : t ≠ tm := fun e => htu (e ▸ htmm)
    rcases f.lt_total s s' (ht.symm.trans ((congrArg Sigma.fst htt').trans ht')) hss with l | l
    · rw [p.junction_eq_forwardArc hxy hx hm'
        (p.cycBtw_rotate (p.cycBtw_rotate (cycBtw_lift_of_eq htt' hne hmv.symm l))),
        forwardArc_lift_of_lt htt' l]
    · rw [p.junction_eq_revWalk_forwardArc hm'
        (p.cycBtw_rotate (p.cycBtw_rotate
          (cycBtw_lift_of_eq htt'.symm hne' (htt' ▸ hmv.symm) l))),
        forwardArc_lift_of_lt htt'.symm l, revWalk_nil]
  · rcases g.cycBtw_or_cycBtw_of_isMarked htt htu htt' htmm hmv with h | h
    · rw [g.junction_eq_forwardArc htt htu htmm h,
        p.junction_eq_forwardArc hxy hx hm' (cycBtw_lift h), forwardArc_lift fun h => htt' h.1]
    · rw [g.junction_eq_revWalk_forwardArc htmm h,
        p.junction_eq_revWalk_forwardArc hm' (cycBtw_lift h),
        forwardArc_lift fun h => htt' h.1.symm]

/-- The images of the circle darts of a part of a turn join into one forward arc. -/
theorem wordImage_circleArc {gb : WalkMap H.blowUp K.blowUp} (hgb : gb.word = g.blowUpWord)
    {h : H.Dart} (hm : h ∈ H.marked) :
    ∀ k, 0 < k → k ≤ H.steps h h →
      gb.wordImage (H.circleArc k h) = g.forwardArc (g.first h) (g.first ((H.σ ^ k) h)) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk
    have hmk := pow_mem_marked hm k
    have hstep : gb.wordImage (H.circleArc 1 ((H.σ ^ k) h)) =
        g.forwardArc (g.first ((H.σ ^ k) h)) (g.first ((H.σ ^ (k + 1)) h)) := by
      rw [circleArc, dif_pos hmk]
      show gb.word _ ++ [] = _
      rw [List.append_nil, hgb, pow_succ']
      rfl
    rcases k.eq_zero_or_pos with rfl | hk0
    · exact hstep
    rw [circleArc_add, WalkMap.wordImage_append, ih hk0 (by omega), hstep]
    rcases hk.lt_or_eq with hlt | heq
    · exact g.forwardArc_add
        (g.ordered _ _ _ rfl rfl rfl (btw_pow hk0 k.lt_succ_self hlt))
    · rw [heq, pow_steps (SameVertex.refl H h)]
      have hne : h ≠ (H.σ ^ k) h := pow_ne_pow (i := 0) hk0 (by omega)
      have hv : K.SameVertex (g.first h).over (g.first ((H.σ ^ k) h)).over :=
        g.sameVertex_over (g.sameVertex_first (sameVertex_σ_pow h k))
      rw [forwardArc_eq, forwardArc_eq, forwardArc_eq, g.arcLen_self,
        ← g.arcLen_add_arcLen hv fun e => hne (g.first_injective e), circleArc_add,
        g.pow_arcLen hv]

theorem wordImage_forwardArc {gb : WalkMap H.blowUp K.blowUp} (hgb : gb.word = g.blowUpWord)
    {x y : f.Strands} {hx : (g.first x.over).1 = x.over} {hy : (g.first y.over).1 = y.over}
    (hm : x.over ∈ H.marked) (hv : H.SameVertex x.over y.over) :
    gb.wordImage (f.forwardArc x y) =
      p.forwardArc (hp.lift x (g.first x.over) hx) (hp.lift y (g.first y.over) hy) := by
  rw [f.forwardArc_eq]
  by_cases hl : f.lt x y
  · rw [f.arcLen_of_lt hl, forwardArc_lift_of_lt (by rw [f.lt_over _ _ hl]) hl]
    rfl
  · rw [f.arcLen_of_not_lt hl, wordImage_circleArc hgb hm _ (steps_pos hv) (steps_le_self hv),
      pow_steps hv, forwardArc_lift fun h => hl h.2]

/-- The image of a junction of `f` at a marked vertex. -/
theorem wordImage_junction {gb : WalkMap H.blowUp K.blowUp} (hgb : gb.word = g.blowUpWord)
    {x y : f.Strands} {hx : (g.first x.over).1 = x.over} {hy : (g.first y.over).1 = y.over}
    (hxy : x.SameVertex y) (hxu : ¬ x.IsMarked) (hm : x.over ∈ H.marked) :
    gb.wordImage (f.junction x y) =
      p.junction (hp.lift x (g.first x.over) hx) (hp.lift y (g.first y.over) hy) := by
  by_cases hne : x = y
  · subst hne
    rw [junction_self, junction_self]
    rfl
  obtain ⟨m, hmm, hmx⟩ := f.exists_isMarked_over hm
  have hv := f.sameVertex_over hxy
  have hm' : (hp.lift m (g.first m.over) rfl).IsMarked := isMarked_lift.2 ⟨hmm, rfl⟩
  have hxy' : (hp.lift x (g.first x.over) hx).SameVertex (hp.lift y (g.first y.over) hy) :=
    sameVertex_lift hxy rfl rfl
  have hxu' : ¬ (hp.lift x (g.first x.over) hx).IsMarked := fun h => hxu (isMarked_lift.1 h).1
  rcases f.cycBtw_or_cycBtw_of_isMarked hxy hxu hne hmm hmx with h | h
  · rw [f.junction_eq_forwardArc hxy hxu hmm h,
      p.junction_eq_forwardArc hxy' hxu' hm' (cycBtw_lift_first _ _ _ h),
      wordImage_forwardArc hgb hm hv]
  · rw [f.junction_eq_revWalk_forwardArc hmm h,
      p.junction_eq_revWalk_forwardArc hm' (cycBtw_lift_first _ _ _ h),
      WalkMap.wordImage_revWalk,
      wordImage_forwardArc hgb (hv.mem_marked.1 hm) hv.symm]

end IsLexComp

end FatMap

end FatGraph

end Surface

end
