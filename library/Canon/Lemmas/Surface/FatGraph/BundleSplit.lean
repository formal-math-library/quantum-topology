/-
Lifting a bundle of strands to an edge of its own.
-/
import Canon.Lemmas.Surface.FatGraph.Composition
import Canon.Lemmas.Surface.FatGraph.Fold

/-!
# Splitting an edge along a bundle

Let all strands at an unmarked vertex of the subdivided source of a fat map run over one dart `h`
and be consecutive there.  In the target the edge of `h` is replaced by three parallel edges, of
which the middle one ends at a vertex of its own.  The map lifts to this graph, the bundle running
over the middle edge, and the given map is the lift followed by the projection.

* `Surface.FatGraph.splitGraph`: the graph with the three edges.
* `Surface.FatGraph.splitProj`: its projection to the given graph.
* `Surface.FatGraph.FatMap.IsBundle`: the bundle of a vertex.
* `Surface.FatGraph.FatMap.IsBundle.lift`: the map of the subdivided source to the split graph.
* `Surface.FatGraph.FatMap.IsBundle.comp_lift`: the given map is the composite of these.
* `Surface.FatGraph.FatMap.exists_isBundle`: a map which is not tight has a bundle.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- The darts of the split graph: three copies of the darts of the edge of `h`, one of the
others. -/
abbrev SplitDart (H : FatGraph) (h : H.Dart) : Type :=
  {p : H.Dart × Fin 3 // p.1 ≠ h → p.1 ≠ H.τ h → p.2 = 0}

namespace SplitDart

variable {h : H.Dart}

/-- The place of a copy in the rotation: reversed at the head of `h`. -/
def rank (p : SplitDart H h) : ℕ :=
  if p.1.1 = H.τ h then 2 - p.1.2.1 else p.1.2.1

/-- The reversed dart. -/
def rev (p : SplitDart H h) : SplitDart H h :=
  ⟨(H.τ p.1.1, p.1.2), fun h₁ h₂ => p.2 (fun e => h₂ (congrArg H.τ e))
    fun e => h₁ (by rw [e, H.τ_τ])⟩

/-- The middle copy of `h`, which is to start at a vertex of its own. -/
def mid (H : FatGraph) (h : H.Dart) : SplitDart H h :=
  ⟨(h, 1), fun h₁ _ => absurd rfl h₁⟩

/-- The image of a dart in the given graph, as a word. -/
def word (p : SplitDart H h) : List H.Dart :=
  [p.1.1]

theorem rev_rev (p : SplitDart H h) : p.rev.rev = p :=
  Subtype.ext (Prod.ext (H.τ_τ _) rfl)

theorem ext_of_rank {p q : SplitDart H h} (e : p.1.1 = q.1.1) (e' : p.rank = q.rank) : p = q := by
  obtain ⟨⟨d, i⟩, hi⟩ := p
  obtain ⟨⟨d', j⟩, hj⟩ := q
  subst e
  refine Subtype.ext (Prod.ext rfl (Fin.ext ?_))
  have := i.2
  have := j.2
  simp only [rank] at e'
  split_ifs at e' <;> simp only at e' ⊢ <;> omega

theorem rank_rev (p : SplitDart H h) (hp : p.1.1 = h ∨ p.1.1 = H.τ h) :
    p.rev.rank = 2 - p.rank := by
  have := p.1.2.2
  rcases hp with e | e
  · simp [rank, rev, e, (H.τ_ne h).symm]
  · simp [rank, rev, e, (H.τ_ne h).symm, H.τ_τ]
    omega

end SplitDart

/-- Two darts of the split graph are at one vertex: not the middle copy of `h`, and at one vertex
in the given graph, or both that copy. -/
def SplitSameVertex (H : FatGraph) (h : H.Dart) (p q : SplitDart H h) : Prop :=
  if p = SplitDart.mid H h ∨ q = SplitDart.mid H h then p = q else H.SameVertex p.1.1 q.1.1

theorem equivalence_splitSameVertex (H : FatGraph) (h : H.Dart) :
    Equivalence (SplitSameVertex H h) where
  refl p := by
    unfold SplitSameVertex
    split_ifs
    exacts [rfl, SameVertex.refl H _]
  symm {p q} e := by
    unfold SplitSameVertex at e ⊢
    split_ifs at e ⊢ with h₁ h₂ <;> first | exact e.symm | exact SameVertex.symm e | tauto
  trans {p q u} e e' := by
    unfold SplitSameVertex at e e' ⊢
    by_cases hp : p = SplitDart.mid H h <;> by_cases hq : q = SplitDart.mid H h <;>
      by_cases hu : u = SplitDart.mid H h <;> simp_all
    exact e.trans e'

/-- The target without marked vertices. -/
@[reducible] def unmarkAll (H : FatGraph) : FatGraph :=
  { H with marked := ∅, σ_mem_marked := fun _ => Iff.rfl }

/-- The split darts as a graph of isolated edges. -/
@[reducible] def splitEdges (H : FatGraph) (h : H.Dart) : FatGraph where
  Dart := SplitDart H h
  σ := 1
  τ := SplitDart.rev
  τ_τ := SplitDart.rev_rev
  τ_ne p e := H.τ_ne p.1.1 (congrArg (fun q : SplitDart H h => q.1.1) e)
  marked := ∅
  σ_mem_marked _ := Iff.rfl

/-- The split darts are ordered over each dart of the given graph by their ranks. -/
def splitLt {G : FatGraph} {h : H.Dart} (f : G.Dart → SplitDart H h)
    (s t : Strand fun d => (f d).word) : Prop :=
  (f s.1).1.1 = (f t.1).1.1 ∧ (f s.1).rank < (f t.1).rank

/-- The isolated edges lie over the given graph. -/
def splitEdgesMap (H : FatGraph) (h : H.Dart) : FatMap (splitEdges H h) (unmarkAll H) where
  base p := p.1.1
  word p := p.word
  base_σ p := SameVertex.refl (unmarkAll H) _
  word_τ p := rfl
  isWalk p := ⟨SameVertex.refl (unmarkAll H) _, SameVertex.refl (unmarkAll H) _⟩
  word_ne_nil p := List.cons_ne_nil _ _
  base_eq p := rfl
  lt := splitLt (G := splitEdges H h) id
  lt_over s t e := by simpa [Strand.over, SplitDart.word] using e.1
  lt_irrefl s e := lt_irrefl _ e.2
  lt_trans s t u e e' := ⟨e.1.trans e'.1, e.2.trans e'.2⟩
  lt_total s t e hne := by
    have e₁ : s.1.1.1 = t.1.1.1 := by simpa [Strand.over, SplitDart.word] using e
    rcases lt_trichotomy s.1.rank t.1.rank with h' | h' | h'
    · exact Or.inl ⟨e₁, h'⟩
    · refine absurd (FatMap.strand_ext (SplitDart.ext_of_rank e₁ h') ?_) hne
      have := s.2.2
      have := t.2.2
      simp only [SplitDart.word, List.length_singleton] at *
      omega
    · exact Or.inr ⟨e₁.symm, h'⟩
  lt_rev s t s' t' hs ht e := by
    obtain ⟨e₁, e₂⟩ := e
    have hs' : s'.1 = s.1.rev := hs.1
    have ht' : t'.1 = t.1.rev := ht.1
    simp only [id] at e₁ e₂
    refine ⟨by simp only [id, hs', ht']; exact congrArg H.τ e₁.symm, ?_⟩
    have hh : s.1.1.1 = h ∨ s.1.1.1 = H.τ h := by
      by_contra hc
      push Not at hc
      simp only [SplitDart.rank, ← e₁, if_neg hc.2, s.1.2 hc.1 hc.2,
        t.1.2 (e₁ ▸ hc.1) (e₁ ▸ hc.2)] at e₂
      exact lt_irrefl _ e₂
    simp only [id, hs', ht', SplitDart.rank_rev _ hh, SplitDart.rank_rev _ (e₁ ▸ hh)]
    have h2 : t.1.rank ≤ 2 := by
      have := t.1.1.2.2
      unfold SplitDart.rank
      split_ifs <;> omega
    omega
  ordered a b c _ _ _ e := by
    obtain ⟨i, hi⟩ := e.1
    exact absurd (by simpa using hi) e.2.2.1
  noncrossing a b c d hac _ _ e := by
    have e' : a = c := by
      rcases hac with ⟨ha, hc, hv⟩ | ⟨ha, -⟩
      · obtain ⟨i, hi⟩ := hv
        exact FatMap.strand_ext (by simpa using hi) (ha.trans hc.symm)
      · have := a.2.2
        simp only [SplitDart.word, List.length_singleton] at this
        omega
    subst e'
    exfalso
    rcases e with e | ⟨k, k', -⟩ | ⟨k, k', -⟩ | ⟨-, k', -, k⟩ | ⟨-, -, k⟩
    · exact e.ne.2.2 rfl
    · exact k' rfl
    · exact k' k.symm
    · exact lt_irrefl _ k.2
    · rcases k with ⟨k, k'⟩ | ⟨-, k⟩ | ⟨k, -⟩
      · exact lt_irrefl _ (k.2.trans k'.2)
      · exact lt_irrefl _ k.2
      · exact lt_irrefl _ k.2
  base_mem_marked _ e := e.elim
  exists_marked_over _ e := e.elim
  marked_injective _ e := e.elim

/-- The cyclic order of the split darts by the rotation of the given graph and the ranks. -/
def SplitOrd (H : FatGraph) (h : H.Dart) (p q u : SplitDart H h) : Prop :=
  CycBtw (splitEdgesMap H h).lt ((splitEdgesMap H h).first p) ((splitEdgesMap H h).first q)
    ((splitEdgesMap H h).first u)

/-- The order in terms of the darts below and the ranks. -/
theorem splitOrd_iff {h : H.Dart} (p q u : SplitDart H h) :
    SplitOrd H h p q u ↔ H.Btw p.1.1 q.1.1 u.1.1 ∨
      (p.1.1 = q.1.1 ∧ p.1.1 ≠ u.1.1 ∧ H.SameVertex p.1.1 u.1.1 ∧ p.rank < q.rank) ∨
      (q.1.1 = u.1.1 ∧ p.1.1 ≠ q.1.1 ∧ H.SameVertex p.1.1 q.1.1 ∧ q.rank < u.rank) ∨
      (u.1.1 = p.1.1 ∧ p.1.1 ≠ q.1.1 ∧ H.SameVertex p.1.1 q.1.1 ∧ u.rank < p.rank) ∨
      (p.1.1 = q.1.1 ∧ q.1.1 = u.1.1 ∧
        (p.rank < q.rank ∧ q.rank < u.rank ∨ q.rank < u.rank ∧ u.rank < p.rank ∨
          u.rank < p.rank ∧ p.rank < q.rank)) := by
  have key : ∀ x y : SplitDart H h, (splitEdgesMap H h).lt ((splitEdgesMap H h).first x)
      ((splitEdgesMap H h).first y) ↔ x.1.1 = y.1.1 ∧ x.rank < y.rank := fun _ _ => Iff.rfl
  simp only [SplitOrd, CycBtw, key]
  show H.Btw p.1.1 q.1.1 u.1.1 ∨ _ ↔ _
  constructor <;> intro e <;> rcases e with e | e | e | e | e
  all_goals first
    | exact Or.inl e
    | exact Or.inr (Or.inl ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2⟩)))
    | (refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e.1, e.2.1, ?_⟩)))
       have := e.2.2; tauto)
    | exact Or.inr (Or.inl ⟨e.1, e.2.1, e.2.2.1, e.1, e.2.2.2⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨e.1, e.2.1, e.2.2.1, e.1, e.2.2.2⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.1, e.2.1, e.2.2.1, e.1, e.2.2.2⟩)))
    | (obtain ⟨e₁, e₂, e₃⟩ := e
       refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e₁, e₂, ?_⟩)))
       have e₄ : u.1.1 = p.1.1 := (e₁.trans e₂).symm
       tauto)

theorem isCyclicOrder_splitOrd (H : FatGraph) (h : H.Dart) :
    IsCyclicOrder (SplitSameVertex H h) fun p q u : SplitDart H h =>
      SplitOrd H h p q u ∧ SplitSameVertex H h p q ∧ SplitSameVertex H h p u :=
  ((splitEdgesMap H h).isCyclicOrder.comap (splitEdgesMap H h).first_injective).restrict
    (equivalence_splitSameVertex H h) fun p q e => by
      show H.SameVertex p.1.1 q.1.1
      unfold SplitSameVertex at e
      split_ifs at e with hm
      · exact e ▸ SameVertex.refl H _
      · exact e

/-- The rotation of the split graph. -/
def splitRotation (H : FatGraph) (h : H.Dart) : Equiv.Perm (SplitDart H h) :=
  (IsCyclicOrder.exists_perm (equivalence_splitSameVertex H h)
    (isCyclicOrder_splitOrd H h)).choose

theorem splitRotation_spec (H : FatGraph) (h : H.Dart) :
    (∀ p q, (splitRotation H h).SameCycle p q ↔ SplitSameVertex H h p q) ∧
      ∀ p u, ¬ (SplitOrd H h p u (splitRotation H h p) ∧ SplitSameVertex H h p u ∧
        SplitSameVertex H h p (splitRotation H h p)) :=
  (IsCyclicOrder.exists_perm (equivalence_splitSameVertex H h)
    (isCyclicOrder_splitOrd H h)).choose_spec

/-- **The split graph.** -/
@[reducible] def splitGraph (H : FatGraph) (h : H.Dart) : FatGraph where
  Dart := SplitDart H h
  σ := splitRotation H h
  τ := SplitDart.rev
  τ_τ := SplitDart.rev_rev
  τ_ne := (splitEdges H h).τ_ne
  marked := {p | p.1.1 ∈ H.marked ∧ p ≠ SplitDart.mid H h}
  σ_mem_marked p := by
    have e := ((splitRotation_spec H h).1 p _).1
      (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ p))
    unfold SplitSameVertex at e
    split_ifs at e with hm
    · rw [← e]
    · push Not at hm
      exact and_congr e.mem_marked.symm (iff_of_true hm.2 hm.1)

theorem splitGraph_sameVertex {h : H.Dart} (p q : SplitDart H h) :
    (splitGraph H h).SameVertex p q ↔ SplitSameVertex H h p q :=
  (splitRotation_spec H h).1 p q

theorem splitGraph_btw {h : H.Dart} (p q u : SplitDart H h) :
    (splitGraph H h).Btw p q u ↔
      SplitOrd H h p q u ∧ SplitSameVertex H h p q ∧ SplitSameVertex H h p u := by
  have hc : IsCyclicOrder (splitGraph H h).SameVertex fun p q u : SplitDart H h =>
      SplitOrd H h p q u ∧ SplitSameVertex H h p q ∧ SplitSameVertex H h p u := by
    convert isCyclicOrder_splitOrd H h using 1
    funext p q
    exact propext (splitGraph_sameVertex p q)
  exact iff_of_eq
    (congrFun (congrFun (congrFun (hc.eq_btw (splitRotation_spec H h).2).symm p) q) u)

/-- The middle copy starts at a vertex of its own. -/
theorem eq_mid_of_sameVertex {h : H.Dart} {p : SplitDart H h}
    (e : (splitGraph H h).SameVertex (SplitDart.mid H h) p) : p = SplitDart.mid H h := by
  rw [splitGraph_sameVertex, SplitSameVertex, if_pos (Or.inl rfl)] at e
  exact e.symm

/-- Outside the middle copy the vertices are those of the given graph. -/
theorem splitSameVertex_of_ne {h : H.Dart} {p q : SplitDart H h} (hp : p ≠ SplitDart.mid H h)
    (hq : q ≠ SplitDart.mid H h) :
    SplitSameVertex H h p q ↔ H.SameVertex p.1.1 q.1.1 := by
  rw [SplitSameVertex, if_neg (by tauto)]

/-- Vertices of the split graph lie in those of the given graph. -/
theorem SplitSameVertex.sameVertex {h : H.Dart} {p q : SplitDart H h}
    (e : SplitSameVertex H h p q) : H.SameVertex p.1.1 q.1.1 := by
  unfold SplitSameVertex at e
  split_ifs at e
  · exact e ▸ SameVertex.refl H _
  · exact e

/-- **The projection of the split graph.** -/
def splitProj (H : FatGraph) (h : H.Dart) : FatMap (splitGraph H h) H where
  base p := p.1.1
  word p := p.word
  base_σ p := ((splitGraph_sameVertex p _).1 (sameVertex_σ p)).sameVertex
  word_τ p := rfl
  isWalk p := ⟨SameVertex.refl H _, SameVertex.refl H _⟩
  word_ne_nil p := List.cons_ne_nil _ _
  base_eq p := rfl
  lt := splitLt (G := splitGraph H h) id
  lt_over := (splitEdgesMap H h).lt_over
  lt_irrefl := (splitEdgesMap H h).lt_irrefl
  lt_trans := (splitEdgesMap H h).lt_trans
  lt_total := (splitEdgesMap H h).lt_total
  lt_rev := (splitEdgesMap H h).lt_rev
  ordered a b c ha hb hc e := by
    obtain ⟨d, i⟩ := a
    obtain ⟨d', i'⟩ := b
    obtain ⟨d'', i''⟩ := c
    obtain rfl : i = ⟨0, Nat.one_pos⟩ := Fin.ext ha
    obtain rfl : i' = ⟨0, Nat.one_pos⟩ := Fin.ext hb
    obtain rfl : i'' = ⟨0, Nat.one_pos⟩ := Fin.ext hc
    exact ((splitGraph_btw d d' d'').1 e).1
  noncrossing a b c d hac hbd hab e e' := by
    have h0 : ∀ x : Strand fun p : (splitGraph H h).Dart => p.word, (x.2 : ℕ) = 0 := fun x => by
      have := x.2.2
      simp only [SplitDart.word, List.length_singleton] at this
      omega
    have hv : ∀ {x y : Strand fun p : (splitGraph H h).Dart => p.word}, x.SameVertex y →
        SplitSameVertex H h x.1 y.1 := fun {x y} k =>
      k.elim (fun k => (splitGraph_sameVertex _ _).1 k.2.2) fun k => absurd (h0 x) k.1
    have vac := hv hac
    have vbd := hv hbd
    obtain ⟨nab, -, nac⟩ := e.ne fun x y k k' => lt_asymm k.2 k'.2
    have hmid : a.1 ≠ SplitDart.mid H h := fun hm => nac <| FatMap.strand_ext (by
      rw [SplitSameVertex, if_pos (Or.inl hm)] at vac
      exact vac) ((h0 a).trans (h0 c).symm)
    have hb : b.1 = SplitDart.mid H h := by
      by_contra hb
      refine hab (Or.inl ⟨h0 a, h0 b, (splitGraph_sameVertex _ _).2
        ((splitSameVertex_of_ne hmid hb).2 ?_)⟩)
      rcases e with k | ⟨k, -, -, -⟩ | ⟨-, -, k, -⟩ | ⟨-, -, k, -⟩ | ⟨k, -, -⟩
      · simpa [Strand.over, SplitDart.word] using k.1
      all_goals simp [Strand.over, SplitDart.word] at k
      · exact k ▸ SameVertex.refl H _
      · exact k
      · exact k
      · exact k ▸ SameVertex.refl H _
    obtain rfl : b = d := FatMap.strand_ext (by
      rw [SplitSameVertex, if_pos (Or.inl hb)] at vbd
      exact vbd) ((h0 b).trans (h0 d).symm)
    exact e.asymm (fun x y k k' => lt_asymm k.2 k'.2) e'.rotate.rotate
  base_mem_marked p hp := hp.1
  exists_marked_over k hk :=
    ⟨⟨(k, 0), fun _ _ => rfl⟩, ⟨hk, fun e => absurd (congrArg (fun p => p.1.2) e)
      (by simp [SplitDart.mid])⟩, SameVertex.refl H k⟩
  marked_injective p hp q hq e :=
    (splitGraph_sameVertex p q).2 ((splitSameVertex_of_ne hp.2 hq.2).2 e)

/-- The word of a dart under the projection. -/
@[simp]
theorem splitProj_word {h : H.Dart} (p : SplitDart H h) :
    (splitProj H h).word p = [p.1.1] := rfl

namespace FatMap

/-- The strands at the unmarked vertex of `s₀` in the subdivided source form a bundle over `h`:
they run over `h` and no other strand lies between them. -/
structure IsBundle (g : FatMap G H) (h : H.Dart) (s₀ : g.Strands) : Prop where
  /-- The vertex is unmarked. -/
  not_marked : ¬ s₀.IsMarked
  /-- All its strands run over the dart. -/
  over_eq : ∀ t, s₀.SameVertex t → t.over = h
  /-- Between two of them there are only such strands. -/
  between : ∀ a b u, s₀.SameVertex a → s₀.SameVertex b → g.lt a u → g.lt u b → s₀.SameVertex u

variable (g : FatMap G H) (h : H.Dart) (s₀ : g.Strands)

/-- Before, inside or after the bundle. -/
def bundleSide (s : g.Strands) : Fin 3 :=
  if s₀.SameVertex s then 1 else if g.lt s s₀ then 0 else 2

/-- The copy over which a strand runs in the split graph. -/
def bundleDart (s : g.Strands) : SplitDart H h :=
  ⟨(s.over, if s.over = h then g.bundleSide s₀ s
    else if s.over = H.τ h then g.bundleSide s₀ (g.strandRev s) else 0),
    fun h₁ h₂ => by simp only at h₁ h₂ ⊢; rw [if_neg h₁, if_neg h₂]⟩

/-- The image of a strand in the split graph. -/
def bundleWord (s : g.subdivision.Dart) : List (splitGraph H h).Dart :=
  [g.bundleDart h s₀ s]

/-- The order of the lifted strands. -/
def bundleLt (x y : Strand (g.bundleWord h s₀)) : Prop :=
  g.bundleDart h s₀ x.1 = g.bundleDart h s₀ y.1 ∧ g.lt x.1 y.1

variable {g h s₀}

/-- The dart under a lifted strand. -/
theorem over_bundleWord (x : Strand (g.bundleWord h s₀)) : x.over = g.bundleDart h s₀ x.1 := by
  simp [Strand.over, bundleWord]

/-- All lifted strands are first strands. -/
theorem bundleWord_snd (x : Strand (g.bundleWord h s₀)) : (x.2 : ℕ) = 0 :=
  strand_snd_eq_zero (fun _ => rfl) x

namespace IsBundle

variable (hB : g.IsBundle h s₀) {s t : g.Strands}

include hB

omit hB in
/-- The reversed strand runs over the reversed copy. -/
theorem bundleDart_rev (s : g.Strands) :
    g.bundleDart h s₀ (g.strandRev s) = (g.bundleDart h s₀ s).rev := by
  have e : g.strandRev (g.strandRev s) = s := g.subdivision.τ_τ s
  refine Subtype.ext (Prod.ext (g.over_strandRev s) ?_)
  simp only [bundleDart, SplitDart.rev, g.over_strandRev, e]
  by_cases h₁ : s.over = h
  · simp [h₁, H.τ_ne]
  by_cases h₂ : s.over = H.τ h
  · simp [h₂, H.τ_ne, H.τ_τ]
  · have h₃ : H.τ s.over ≠ h := fun k => h₂ (by rw [← k, H.τ_τ])
    have h₄ : H.τ s.over ≠ H.τ h := fun k => h₁ (by rw [← H.τ_τ s.over, k, H.τ_τ])
    simp [h₁, h₂, h₃, h₄]

/-- The bundle is what runs over the middle copy. -/
theorem bundleDart_eq_mid_iff :
    g.bundleDart h s₀ s = SplitDart.mid H h ↔ s₀.SameVertex s := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have e₁ : s.over = h := congrArg (fun p => p.1.1) e
    have e₂ := congrArg (fun p => p.1.2) e
    simp only [bundleDart, if_pos e₁, SplitDart.mid, bundleSide] at e₂
    split_ifs at e₂
    · assumption
    all_goals simp at e₂
  · refine Subtype.ext (Prod.ext (hB.over_eq s e) ?_)
    simp [bundleDart, bundleSide, hB.over_eq s e, e, SplitDart.mid]

/-- Strands at one vertex of the subdivided source lift to one vertex. -/
theorem splitSameVertex (e : s.SameVertex t) :
    SplitSameVertex H h (g.bundleDart h s₀ s) (g.bundleDart h s₀ t) := by
  have hst : s₀.SameVertex s ↔ s₀.SameVertex t :=
    ⟨fun k => strandSameVertex_trans k e,
      fun k => strandSameVertex_trans k (strandSameVertex_symm e)⟩
  by_cases hs : s₀.SameVertex s
  · rw [hB.bundleDart_eq_mid_iff.2 hs, hB.bundleDart_eq_mid_iff.2 (hst.1 hs)]
    exact (equivalence_splitSameVertex H h).refl _
  · rw [splitSameVertex_of_ne (mt hB.bundleDart_eq_mid_iff.1 hs)
      (mt hB.bundleDart_eq_mid_iff.1 (mt hst.2 hs))]
    exact g.sameVertex_over e

/-- The sides of the bundle follow the order. -/
theorem bundleSide_le (hs : s.over = h) (e : g.lt s t) :
    g.bundleSide s₀ s ≤ g.bundleSide s₀ t := by
  have h0 : s₀.over = h := hB.over_eq s₀ (g.strandSameVertex_refl s₀)
  have r0 := g.strandSameVertex_refl s₀
  have ht : t.over = h := (g.lt_over _ _ e).symm.trans hs
  unfold bundleSide
  by_cases a : s₀.SameVertex s
  · by_cases b : s₀.SameVertex t
    · simp [a, b]
    · rw [if_pos a, if_neg b, if_neg fun c => b (hB.between s s₀ t a r0 e c)]
      decide
  · rw [if_neg a]
    by_cases c : g.lt s s₀
    · rw [if_pos c]
      exact Fin.zero_le _
    have c' : g.lt s₀ s :=
      (g.lt_total s₀ s (h0.trans hs.symm) fun k => a (k ▸ r0)).resolve_right c
    rw [if_neg c, if_neg fun b => a (hB.between s₀ t s r0 b c' e),
      if_neg fun d => c (g.lt_trans _ _ _ e d)]

/-- The ranks follow the order. -/
theorem rank_le (e : g.lt s t) :
    (g.bundleDart h s₀ s).rank ≤ (g.bundleDart h s₀ t).rank := by
  have ho := g.lt_over _ _ e
  by_cases h₁ : s.over = h
  · have h₂ : t.over = h := ho.symm.trans h₁
    simp only [SplitDart.rank, bundleDart, h₁, h₂, if_true, if_neg (H.τ_ne h).symm]
    exact hB.bundleSide_le h₁ e
  by_cases h₂ : s.over = H.τ h
  · have e' : g.lt (g.strandRev t) (g.strandRev s) :=
      g.lt_rev _ _ _ _ ((g.isRev_iff _ _).2 rfl) ((g.isRev_iff _ _).2 rfl) e
    have := hB.bundleSide_le (by rw [g.over_strandRev, ← ho, h₂, H.τ_τ]) e'
    simp only [SplitDart.rank, bundleDart, h₂, ho ▸ h₂, H.τ_ne h, if_true, if_false]
    omega
  · simp [SplitDart.rank, bundleDart, h₁, h₂, ← ho]

/-- Strands over one dart on different copies are ordered by the ranks. -/
theorem lt_of_rank_lt (e : s.over = t.over)
    (e' : (g.bundleDart h s₀ s).rank < (g.bundleDart h s₀ t).rank) : g.lt s t :=
  (g.lt_total s t e fun k => absurd e' (by rw [k]; exact Nat.lt_irrefl _)).resolve_right fun k =>
    absurd e' (hB.rank_le k).not_gt

/-- The lifted strands keep their cyclic orders. -/
theorem cycBtw_bundleLt_iff {x y z : Strand (g.bundleWord h s₀)}
    (hy : SplitSameVertex H h (g.bundleDart h s₀ x.1) (g.bundleDart h s₀ y.1))
    (hz : SplitSameVertex H h (g.bundleDart h s₀ x.1) (g.bundleDart h s₀ z.1)) :
    CycBtw (g.bundleLt h s₀) x y z ↔ CycBtw g.lt x.1 y.1 z.1 := by
  simp only [CycBtw, over_bundleWord, splitGraph_btw, splitOrd_iff, splitGraph_sameVertex,
    bundleLt]
  have oe : ∀ a : g.Strands, (g.bundleDart h s₀ a).1.1 = a.over := fun _ => rfl
  simp only [oe]
  have eqv : ∀ a b : g.Strands, g.bundleDart h s₀ a = g.bundleDart h s₀ b ↔
      a.over = b.over ∧ (g.bundleDart h s₀ a).rank = (g.bundleDart h s₀ b).rank := fun a b =>
    ⟨fun k => ⟨congrArg (fun p => p.1.1) k, congrArg _ k⟩, fun k => SplitDart.ext_of_rank k.1 k.2⟩
  simp only [eqv]
  have ne3 : ∀ {a b c : H.Dart}, H.Btw a b c → a ≠ b ∧ b ≠ c ∧ a ≠ c := fun k => k.ne
  have vy := hy.sameVertex
  have vz := hz.sameVertex
  have := rank_le hB (s := x.1) (t := y.1)
  have := rank_le hB (s := y.1) (t := x.1)
  have := rank_le hB (s := x.1) (t := z.1)
  have := rank_le hB (s := z.1) (t := x.1)
  have := rank_le hB (s := y.1) (t := z.1)
  have := rank_le hB (s := z.1) (t := y.1)
  have := lt_of_rank_lt hB (s := x.1) (t := y.1)
  have := lt_of_rank_lt hB (s := y.1) (t := x.1)
  have := lt_of_rank_lt hB (s := x.1) (t := z.1)
  have := lt_of_rank_lt hB (s := z.1) (t := x.1)
  have := lt_of_rank_lt hB (s := y.1) (t := z.1)
  have := lt_of_rank_lt hB (s := z.1) (t := y.1)
  have := g.lt_over
  simp only [oe] at vy vz
  grind

omit hB in
/-- Lifted strands in cyclic order lift to one vertex. -/
theorem splitSameVertex_of_cycBtw {x y z : Strand (g.bundleWord h s₀)}
    (e : CycBtw (g.bundleLt h s₀) x y z) :
    SplitSameVertex H h (g.bundleDart h s₀ x.1) (g.bundleDart h s₀ y.1) ∧
      SplitSameVertex H h (g.bundleDart h s₀ x.1) (g.bundleDart h s₀ z.1) := by
  have r := (equivalence_splitSameVertex H h).refl
  simp only [CycBtw, over_bundleWord, splitGraph_sameVertex] at e
  rcases e with k | ⟨k, -, k', -⟩ | ⟨k, -, k', -⟩ | ⟨k, -, k', -⟩ | ⟨k, k', -⟩
  · exact ((splitGraph_btw _ _ _).1 k).2
  · exact ⟨k ▸ r _, k'⟩
  · exact ⟨k', k ▸ k'⟩
  · exact ⟨k', k ▸ r _⟩
  · exact ⟨k ▸ r _, k' ▸ k ▸ r _⟩

/-- **The lift to the split graph.** -/
def lift : FatMap g.subdivision (splitGraph H h) where
  base := g.bundleDart h s₀
  word := g.bundleWord h s₀
  base_σ s := (splitGraph_sameVertex _ _).2
    (hB.splitSameVertex ((g.subdivision_sameVertex _ _).1 (sameVertex_σ s)))
  word_τ s := by
    show [g.bundleDart h s₀ (g.strandRev s)] = _
    rw [bundleDart_rev]
    rfl
  isWalk s := ⟨SameVertex.refl _ _, by
    show (splitGraph H h).SameVertex _ (g.bundleDart h s₀ (g.strandRev s))
    rw [bundleDart_rev]⟩
  word_ne_nil s := List.cons_ne_nil _ _
  base_eq s := rfl
  lt := g.bundleLt h s₀
  lt_over x y e := by rw [over_bundleWord, over_bundleWord]; exact e.1
  lt_irrefl x e := g.lt_irrefl _ e.2
  lt_trans x y z e e' := ⟨e.1.trans e'.1, g.lt_trans _ _ _ e.2 e'.2⟩
  lt_total x y e hne := by
    rw [over_bundleWord, over_bundleWord] at e
    refine (g.lt_total x.1 y.1 (congrArg (fun p => p.1.1) e) fun k => hne ?_).imp
      (fun k => ⟨e, k⟩) fun k => ⟨e.symm, k⟩
    exact strand_ext k ((bundleWord_snd x).trans (bundleWord_snd y).symm)
  lt_rev x y x' y' hx hy e := by
    refine ⟨?_, g.lt_rev _ _ _ _ ((g.isRev_iff _ _).2 hx.1.symm)
      ((g.isRev_iff _ _).2 hy.1.symm) e.2⟩
    have hx₁ : x'.1 = g.strandRev x.1 := hx.1
    have hy₁ : y'.1 = g.strandRev y.1 := hy.1
    rw [hx₁, hy₁, bundleDart_rev, bundleDart_rev, e.1]
  ordered a b c _ _ _ e := by
    obtain ⟨ha, hb, hc, k⟩ := (g.subdivision_btw _ _ _).1 e
    refine (hB.cycBtw_bundleLt_iff ?_ ?_).2 (g.ordered _ _ _ ha hb hc k)
    exacts [hB.splitSameVertex ((g.subdivision_sameVertex _ _).1 e.1),
      hB.splitSameVertex ((g.subdivision_sameVertex _ _).1 e.2.1)]
  noncrossing a b c d hac hbd hab e e' := by
    have hv : ∀ {x y : Strand (g.bundleWord h s₀)}, x.SameVertex y → x.1.SameVertex y.1 :=
      fun {x y} k => k.elim (fun k => (g.subdivision_sameVertex _ _).1 k.2.2)
        fun k => absurd (bundleWord_snd x) k.1
    obtain ⟨p, q⟩ := splitSameVertex_of_cycBtw e
    obtain ⟨p', q'⟩ := splitSameVertex_of_cycBtw e'
    exact g.noncrossing a.1 b.1 c.1 d.1 (hv hac) (hv hbd)
      (fun k => hab (Or.inl ⟨bundleWord_snd a, bundleWord_snd b,
        (g.subdivision_sameVertex _ _).2 k⟩))
      ((hB.cycBtw_bundleLt_iff p q).1 e) ((hB.cycBtw_bundleLt_iff p' q').1 e')
  base_mem_marked s hs := by
    refine ⟨?_, fun k => hB.not_marked (isMarked_of_sameVertex
      (strandSameVertex_symm (hB.bundleDart_eq_mid_iff.1 k)) hs)⟩
    exact g.unit.base_mem_marked s hs
  exists_marked_over p hp := by
    obtain ⟨s, hs, hv⟩ := g.unit.exists_marked_over p.1.1 hp.1
    refine ⟨s, hs, (splitGraph_sameVertex _ _).2 ((splitSameVertex_of_ne ?_ hp.2).2 hv)⟩
    exact fun k => hB.not_marked (isMarked_of_sameVertex
      (strandSameVertex_symm (hB.bundleDart_eq_mid_iff.1 k)) hs)
  marked_injective s hs t ht e :=
    g.unit.marked_injective s hs t ht ((splitGraph_sameVertex _ _).1 e).sameVertex

/-- The image of a strand under the lift. -/
@[simp]
theorem lift_word (s : g.Strands) : hB.lift.word s = [g.bundleDart h s₀ s] := rfl

/-- **The given map is the lift followed by the projection.** -/
theorem comp_lift : (splitProj H h).comp hB.lift = g.unit := by
  refine FatMap.ext rfl (funext fun s => rfl) fun x y x' y' h₁ h₂ h₃ h₄ => ?_
  have key : ∀ (x : (splitProj H h).CompStrand hB.lift) (x' : g.unit.Strands), x.1 = x'.1 →
      (x.2 : ℕ) = x'.2 → (splitProj H h).outer hB.lift x = hB.lift.first x'.1 ∧
        (splitProj H h).inner hB.lift x = (splitProj H h).first (g.bundleDart h s₀ x'.1) := by
    intro x x' h₁ h₂
    refine (splitProj H h).outer_inner_eq hB.lift (over_bundleWord (hB.lift.first x'.1)).symm
      h₁ ?_
    simp [offset, WalkMap.wordImage, first, h₂, g.unit_snd x']
  obtain ⟨ox, ix⟩ := key x x' h₁ h₂
  obtain ⟨oy, iy⟩ := key y y' h₃ h₄
  refine (comp_lt_iff _ _).trans ?_
  rw [ox, oy, ix, iy]
  show _ ↔ g.lt x'.1 y'.1
  constructor
  · rintro (⟨k, k'⟩ | ⟨-, -, k⟩)
    exacts [hB.lt_of_rank_lt k k', k]
  · intro k
    rcases (hB.rank_le k).lt_or_eq with r | r
    · exact Or.inl ⟨g.lt_over _ _ k, r⟩
    · have e := SplitDart.ext_of_rank (p := g.bundleDart h s₀ x'.1)
        (q := g.bundleDart h s₀ y'.1) (g.lt_over _ _ k) r
      exact Or.inr ⟨congrArg (splitProj H h).first e, e, k⟩

end IsBundle

/-- **A map which is not tight has a bundle**: an innermost one among the vertices whose strands
run over one dart with no marked strand between them. -/
theorem exists_isBundle (g : FatMap G H) (hg : ¬ g.IsTight) : ∃ h s₀, g.IsBundle h s₀ := by
  let Q : g.Strands → Prop := fun s => ¬ s.IsMarked ∧ ∀ t, s.SameVertex t → t.over = s.over ∧
    ∀ u, u.IsMarked → ¬ (g.lt s u ∧ g.lt u t ∨ g.lt t u ∧ g.lt u s)
  let span : g.Strands → Set g.Strands := fun s =>
    {w | ∃ a b, s.SameVertex a ∧ s.SameVertex b ∧ g.lt a w ∧ g.lt w b}
  have hex : ∃ n s, Q s ∧ (span s).ncard = n := by
    simp only [IsTight, not_forall] at hg
    obtain ⟨s, hs, hs'⟩ := hg
    refine ⟨_, s, ⟨hs, fun t ht => ⟨?_, fun u hu h => ?_⟩⟩, rfl⟩
    · by_contra hne
      exact hs' ⟨t, ht, Or.inl hne⟩
    · exact hs' ⟨t, ht, Or.inr ⟨u, hu, h⟩⟩
  obtain ⟨s, ⟨hs, hQ⟩, hmin⟩ : ∃ s, Q s ∧ ∀ t, Q t → (span s).ncard ≤ (span t).ncard := by
    obtain ⟨s, hs, he⟩ := Nat.find_spec hex
    exact ⟨s, hs, fun t ht => he ▸ Nat.find_min' hex ⟨t, ht, rfl⟩⟩
  refine ⟨s.over, s, ⟨hs, fun t ht => (hQ t ht).1, fun a b u ha hb hau hub => ?_⟩⟩
  by_contra hu
  have r := fun w => g.strandSameVertex_refl w
  have hab : g.lt a b := g.lt_trans _ _ _ hau hub
  -- the strands at the vertex of `u` lie between `a` and `b`
  have hin : ∀ t, u.SameVertex t → g.lt a t ∧ g.lt t b := by
    intro t hut
    have n₁ : a ≠ t := fun e => hu (strandSameVertex_trans (e ▸ ha) (strandSameVertex_symm hut))
    have n₂ : t ≠ b := fun e => hu (strandSameVertex_trans (e ▸ hb) (strandSameVertex_symm hut))
    have e : H.SameVertex a.over t.over := (g.lt_over _ _ hau).symm ▸ g.sameVertex_over hut
    have e' : H.SameVertex a.over b.over := (g.lt_over _ _ hab) ▸ SameVertex.refl H _
    rcases g.cycBtw_or_cycBtw e e' n₁ (g.ne_of_lt hab) n₂ with hc | hc
    · exact lt_lt_of_cycBtw hab hc
    · exact absurd (g.cycBtw_rotate hc) (g.noncrossing _ _ _ _
        (strandSameVertex_trans (strandSameVertex_symm ha) hb) hut
        (fun k => hu (strandSameVertex_trans ha k)) (cycBtw_of_lt_of_lt hau hub))
  -- nothing marked lies between `a` and `b`
  have hfree : ∀ w : g.Strands, w.IsMarked → g.lt a w → g.lt w b → False := by
    intro w hw h₁ h₂
    have o : w.over = s.over := (g.lt_over _ _ h₁).symm.trans (hQ a ha).1
    rcases g.lt_total s w o.symm (fun e => hs (e.symm ▸ hw)) with k | k
    · exact (hQ b hb).2 w hw (Or.inl ⟨k, h₂⟩)
    · exact (hQ a ha).2 w hw (Or.inr ⟨h₁, k⟩)
  have hu' : Q u := by
    refine ⟨fun h => hfree u h hau hub, fun t ht => ⟨?_, fun w hw h => ?_⟩⟩
    · exact ((g.lt_over _ _ (hin t ht).1).symm.trans (g.lt_over _ _ hau))
    · rcases h with ⟨k, k'⟩ | ⟨k, k'⟩
      · exact hfree w hw (g.lt_trans _ _ _ hau k) (g.lt_trans _ _ _ k' (hin t ht).2)
      · exact hfree w hw (g.lt_trans _ _ _ (hin t ht).1 k) (g.lt_trans _ _ _ k' hub)
  -- the first of these strands is between `a` and `b` but between no two of them
  have : IsTrans g.Strands g.lt := ⟨g.lt_trans⟩
  have : Std.Irrefl g.lt := ⟨g.lt_irrefl⟩
  obtain ⟨m, hm, hm'⟩ := (Finite.wellFounded_of_trans_of_irrefl g.lt).has_min
    {t | u.SameVertex t} ⟨u, r u⟩
  refine absurd (hmin u hu') (not_le.2 (Set.ncard_lt_ncard ?_ (Set.toFinite _)))
  refine (Set.ssubset_iff_of_subset ?_).2 ⟨m, ⟨a, b, ha, hb, hin m hm⟩, ?_⟩
  · rintro w ⟨a', b', ha', hb', h₁, h₂⟩
    exact ⟨a, b, ha, hb, g.lt_trans _ _ _ (hin a' ha').1 h₁, g.lt_trans _ _ _ h₂ (hin b' hb').2⟩
  · rintro ⟨a', b', ha', -, h₁, -⟩
    exact hm' a' ha' h₁

end FatMap

end FatGraph

end Surface

end
