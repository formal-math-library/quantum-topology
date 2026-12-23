/-
Folding two adjacent edges with one image.
-/
import Canon.Lemmas.Surface.FatGraph.Composition
import Canon.Lemmas.Surface.FatGraph.SuccessorOrder
import Canon.Lemmas.Surface.FatGraph.Moves

/-!
# Folds

Let every word of a fat map be a single dart and let two darts which follow each other at a vertex
lie over one dart, neighbours in the order there, with unmarked heads at two different vertices
and neither of them a loop.  Then the two edges can be folded: the graph in which they are merged
maps to the target, and the given map factors through it.

The two heads become one vertex; its rotation is the one which the target induces.

## Main definitions

* `Surface.FatGraph.FatMap.IsFoldable h a`: the edges of `a` and `G.σ a` can be folded.
* `Surface.FatGraph.FatMap.IsFoldable.graph`: the folded graph.
* `Surface.FatGraph.FatMap.IsFoldable.foldMap`: the fold.
* `Surface.FatGraph.FatMap.IsFoldable.restMap`: the map of the folded graph to the target.

## Main results

* `Surface.FatGraph.FatMap.IsFoldable.comp_restMap`: the given map factors through the fold.
* `Surface.FatGraph.FatMap.IsFoldable.exists_fold`: existence of folds, with their properties.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

namespace IsCyclicOrder

variable {α : Type*} {r : α → α → Prop} {B : α → α → α → Prop} {x x' y z w : α}

/-- The order seen from a later point. -/
theorem trans' (hB : IsCyclicOrder r B) (h : B x y z) (h' : B x z w) : B y z w :=
  hB.rotate (hB.rotate (hB.trans (hB.rotate h') (hB.rotate (hB.rotate h))))

end IsCyclicOrder

variable {G H : FatGraph}

/-- The place of a strand in a word of one dart is the first. -/
theorem strand_snd_eq_zero {word : G.Dart → List H.Dart} (h : ∀ d, (word d).length = 1)
    (s : Strand word) : (s.2 : ℕ) = 0 := by
  have := s.2.2
  have := h s.1
  omega

namespace FatMap

/-- The edges of the dart `a` and of the next dart at its vertex can be folded by the map, whose
words are single darts: they lie next to each other over one dart of the target, are no loops,
and end at two different unmarked vertices. -/
structure IsFoldable (h : FatMap G H) (a : G.Dart) : Prop where
  /-- All words are single darts. -/
  length_eq_one : ∀ d, (h.word d).length = 1
  /-- The first edge lies before the second over one dart. -/
  lt_next : h.lt (h.first a) (h.first (G.σ a))
  /-- No strand lies between them. -/
  not_lt : ∀ u, h.lt (h.first a) u → ¬ h.lt u (h.first (G.σ a))
  /-- The first edge is no loop. -/
  not_loop : ¬ G.SameVertex a (G.τ a)
  /-- The second edge is no loop. -/
  not_loop_next : ¬ G.SameVertex (G.σ a) (G.τ (G.σ a))
  /-- The first head is unmarked. -/
  head_notMem : G.τ a ∉ G.marked
  /-- The second head is unmarked. -/
  head_next_notMem : G.τ (G.σ a) ∉ G.marked
  /-- The heads are different vertices. -/
  heads : ¬ G.SameVertex (G.τ a) (G.τ (G.σ a))

namespace IsFoldable

variable {h : FatMap G H} {a : G.Dart} (F : h.IsFoldable a) {x x' y z u v : G.Dart}

/-- The order of the first strands over a vertex of the target. -/
def Ord (h : FatMap G H) (x y z : G.Dart) : Prop :=
  CycBtw h.lt (h.first x) (h.first y) (h.first z)

/-- The order of two first strands over one dart. -/
def Less (h : FatMap G H) (x y : G.Dart) : Prop :=
  h.lt (h.first x) (h.first y)

include F in
theorem over_eq_base (s : h.Strands) : s.over = h.base s.1 :=
  (congrArg Strand.over (FatMap.eq_first h (strand_snd_eq_zero F.length_eq_one s))).trans
    (h.over_first s.1)

include F in
theorem eq_first (s : h.Strands) : s = h.first s.1 :=
  FatMap.eq_first h (strand_snd_eq_zero F.length_eq_one s)

include F in
theorem word_eq (d : G.Dart) : h.word d = [h.base d] := by
  obtain ⟨e, he⟩ := List.length_eq_one_iff.1 (F.length_eq_one d)
  simp [h.base_eq, he]

include F in
theorem base_τ (d : G.Dart) : h.base (G.τ d) = H.τ (h.base d) := by
  have e := h.word_τ d
  rw [F.word_eq, F.word_eq] at e
  simpa [FatGraph.revWalk] using e

include F in
theorem less_rev (hl : Less h x y) : Less h (G.τ y) (G.τ x) := by
  refine h.lt_rev _ _ _ _ ⟨rfl, ?_⟩ ⟨rfl, ?_⟩ hl <;> simp [first, F.length_eq_one]

/-- A dart at one of the two heads. -/
def IsHead (G : FatGraph) (a x : G.Dart) : Prop :=
  G.SameVertex (G.τ a) x ∨ G.SameVertex (G.τ (G.σ a)) x

/-- Darts at one vertex of the folded graph. -/
def Merged (G : FatGraph) (a x y : G.Dart) : Prop :=
  G.SameVertex x y ∨ (IsHead G a x ∧ IsHead G a y)

theorem IsHead.congr (hx : IsHead G a x) (hxy : G.SameVertex x y) : IsHead G a y :=
  hx.imp (fun h => h.trans hxy) fun h => h.trans hxy

theorem isHead_left (G : FatGraph) (a : G.Dart) : IsHead G a (G.τ a) :=
  Or.inl (SameVertex.refl G _)

theorem isHead_right (G : FatGraph) (a : G.Dart) : IsHead G a (G.τ (G.σ a)) :=
  Or.inr (SameVertex.refl G _)

include F in
theorem IsHead.notMem (hx : IsHead G a x) : x ∉ G.marked :=
  hx.elim (fun hv hm => F.head_notMem (hv.mem_marked.2 hm))
    fun hv hm => F.head_next_notMem (hv.mem_marked.2 hm)

theorem equivalence_merged (G : FatGraph) (a : G.Dart) : Equivalence (Merged G a) where
  refl x := Or.inl (SameVertex.refl G x)
  symm h := h.imp SameVertex.symm And.symm
  trans := by
    rintro x y z (h | ⟨h₁, h₂⟩) (k | ⟨k₁, k₂⟩)
    · exact Or.inl (h.trans k)
    · exact Or.inr ⟨k₁.congr h.symm, k₂⟩
    · exact Or.inr ⟨h₁, h₂.congr k⟩
    · exact Or.inr ⟨h₁, k₂⟩

include F in
theorem merged_mem_marked (hxy : Merged G a x y) : x ∈ G.marked ↔ y ∈ G.marked := by
  rcases hxy with hv | ⟨hx, hy⟩
  · exact hv.mem_marked
  · exact iff_of_false (hx.notMem F) (hy.notMem F)

include F in
theorem base_next : h.base a = h.base (G.σ a) := by
  simpa [F.over_eq_base, first] using h.lt_over _ _ F.lt_next

include F in
theorem base_head : h.base (G.τ a) = h.base (G.τ (G.σ a)) := by
  rw [F.base_τ, F.base_τ, F.base_next]

include F in
theorem sameVertex_base (hxy : Merged G a x y) : H.SameVertex (h.base x) (h.base y) := by
  have key : ∀ {w}, IsHead G a w → H.SameVertex (h.base (G.τ a)) (h.base w) := fun hw =>
    hw.elim h.toWalkMap.sameVertex_base fun hv => F.base_head ▸ h.toWalkMap.sameVertex_base hv
  rcases hxy with hv | ⟨hx, hy⟩
  exacts [h.toWalkMap.sameVertex_base hv, (key hx).symm.trans (key hy)]

/-- The strands give a cyclic order on the darts at each vertex of the folded graph. -/
theorem isCyclicOrder_ord (h : FatMap G H) :
    IsCyclicOrder (fun x y => H.SameVertex (h.first x).over (h.first y).over) (Ord h) :=
  h.isCyclicOrder.comap (h.first_injective)

include F in
theorem merged_over (hxy : Merged G a x y) :
    H.SameVertex (h.first x).over (h.first y).over := by
  rw [F.over_eq_base, F.over_eq_base]
  exact F.sameVertex_base hxy

include F in
theorem ne_next : a ≠ G.σ a := fun e => h.lt_irrefl (h.first a) (e.symm ▸ F.lt_next :)

include F in
theorem ne_τ : a ≠ G.τ (G.σ a) := fun e =>
  F.not_loop_next ((sameVertex_σ a).symm.trans (e ▸ SameVertex.refl G a))

include F in
theorem τ_ne : G.τ a ≠ G.σ a := fun e => F.not_loop (e ▸ sameVertex_σ a)

include F in
theorem τ_ne_τ : G.τ a ≠ G.τ (G.σ a) := fun e => F.heads (e ▸ SameVertex.refl G (G.τ a))

/-- A dart with the folded edges identified. -/
def merge (G : FatGraph) (a x : G.Dart) : G.Dart :=
  if x = G.σ a then a else if x = G.τ (G.σ a) then G.τ a else x

include F in
theorem merge_ne : merge G a x ≠ G.σ a ∧ merge G a x ≠ G.τ (G.σ a) := by
  unfold merge
  split_ifs with h₁ h₂
  exacts [⟨F.ne_next, F.ne_τ⟩, ⟨F.τ_ne, F.τ_ne_τ⟩, ⟨h₁, h₂⟩]

theorem merge_τ : merge G a (G.τ x) = G.τ (merge G a x) := by
  unfold merge
  have h₁ : G.τ x = G.σ a ↔ x = G.τ (G.σ a) :=
    ⟨fun e => e ▸ (G.τ_τ x).symm, fun e => e ▸ G.τ_τ _⟩
  have h₂ : G.τ x = G.τ (G.σ a) ↔ x = G.σ a :=
    ⟨fun e => by rw [← G.τ_τ x, e, G.τ_τ], fun e => congrArg G.τ e⟩
  rw [h₁, h₂]
  by_cases e₁ : x = G.σ a
  · subst e₁
    rw [if_neg (G.τ_ne (G.σ a)).symm, if_pos rfl, if_pos rfl]
  by_cases e₂ : x = G.τ (G.σ a)
  · subst e₂
    rw [if_pos rfl, if_neg e₁, if_pos rfl, G.τ_τ]
  · rw [if_neg e₂, if_neg e₁, if_neg e₁, if_neg e₂]

theorem merged_merge (G : FatGraph) (a x : G.Dart) : Merged G a x (merge G a x) := by
  unfold merge
  split_ifs with h₁ h₂
  · exact Or.inl (h₁ ▸ (sameVertex_σ a).symm)
  · exact Or.inr ⟨h₂ ▸ isHead_right G a, isHead_left G a⟩
  · exact Or.inl (SameVertex.refl G x)

include F in
theorem base_merge : h.base (merge G a x) = h.base x := by
  unfold merge
  split_ifs with h₁ h₂
  exacts [h₁ ▸ F.base_next, h₂ ▸ F.base_head, rfl]

/-- Two darts are merged only if they are equal or are the two darts of one of the ends. -/
theorem merge_eq_merge (e : merge G a x = merge G a y) :
    x = y ∨ (x = a ∧ y = G.σ a) ∨ (x = G.σ a ∧ y = a) ∨
      (x = G.τ a ∧ y = G.τ (G.σ a)) ∨ (x = G.τ (G.σ a) ∧ y = G.τ a) := by
  unfold merge at e
  have := G.τ_ne a
  have := G.τ_ne (G.σ a)
  split_ifs at e <;> grind

include F in
theorem less_or_less (e : merge G a x = merge G a y) (hne : x ≠ y) : Less h x y ∨ Less h y x :=
  h.lt_total _ _ (by
      rw [F.over_eq_base, F.over_eq_base]
      simpa [first, F.base_merge] using congrArg h.base e)
    fun e' => hne (h.first_injective e')

include F in
/-- Three darts are never merged. -/
theorem eq_of_merge_eq (e : merge G a x = merge G a y) (e' : merge G a x = merge G a z)
    (h₁ : x ≠ y) (h₂ : x ≠ z) : y = z := by
  have := F.ne_next
  have := F.ne_τ
  have := F.τ_ne
  have := F.τ_ne_τ
  have := G.τ_ne a
  have := G.τ_ne (G.σ a)
  rcases merge_eq_merge e with k | ⟨k, l⟩ | ⟨k, l⟩ | ⟨k, l⟩ | ⟨k, l⟩ <;>
    rcases merge_eq_merge e' with k' | ⟨k', l'⟩ | ⟨k', l'⟩ | ⟨k', l'⟩ | ⟨k', l'⟩ <;>
    first
      | exact absurd k h₁
      | exact absurd k' h₂
      | exact l.trans l'.symm
      | grind

include F in
theorem not_less_rev (s : h.Strands) (h₁ : Less h (G.τ (G.σ a)) s.1) :
    ¬ Less h s.1 (G.τ a) := fun h₂ => by
  have k₁ := F.less_rev h₁
  have k₂ := F.less_rev h₂
  rw [G.τ_τ] at k₁ k₂
  exact F.not_lt _ k₂ k₁

include F in
/-- No strand lies between two strands which are merged. -/
theorem adjacent (e : merge G a x = merge G a y) (hl : Less h x y) : ¬ Ord h x z y := by
  have hfold : ∀ {p q : G.Dart}, Less h p q →
      (∀ u, Less h p u → ¬ Less h u q) → ¬ Ord h p z q := by
    intro p q hpq hno hB
    have ho := h.lt_over _ _ hpq
    rcases hB with hb | ⟨e₁, e₂, -, -⟩ | ⟨e₁, e₂, -, -⟩ | ⟨-, -, -, hl'⟩ | ⟨-, -, hl'⟩
    · exact hb.ne.2.2 ho
    · exact e₂ ho
    · exact e₂ (ho.trans e₁.symm)
    · exact h.lt_asymm hl' hpq
    · rcases hl' with ⟨l, l'⟩ | ⟨l, l'⟩ | ⟨l, l'⟩
      · exact hno _ l l'
      · exact h.lt_asymm l' hpq
      · exact h.lt_asymm l hpq
  have hrev : Less h (G.τ (G.σ a)) (G.τ a) := F.less_rev F.lt_next
  rcases merge_eq_merge e with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hl (h.lt_irrefl _)
  · exact hfold hl fun w => F.not_lt (h.first w)
  · exact absurd hl (h.lt_asymm F.lt_next)
  · exact absurd hl (h.lt_asymm hrev)
  · exact hfold hl fun w => F.not_less_rev (h.first w)

include F in
/-- A strand may be replaced by the one merged with it. -/
theorem ord_congr (e : merge G a x = merge G a x') (hy : x' ≠ y) (hz : x' ≠ z)
    (hB : Ord h x y z) : Ord h x' y z := by
  by_cases hx : x = x'
  · exact hx ▸ hB
  have hO := isCyclicOrder_ord h
  have ho : H.SameVertex (h.first x).over (h.first x').over := by
    show H.SameVertex (h.first x).over (h.first x').over
    rw [F.over_eq_base, F.over_eq_base]
    show H.SameVertex (h.base x) (h.base x')
    rw [← F.base_merge (x := x), e, F.base_merge]
  -- from the later of two neighbours the others are seen as from the earlier
  have succ : ∀ {p q s t : G.Dart}, Less h p q → merge G a p = merge G a q →
      H.SameVertex (h.first p).over (h.first q).over → q ≠ s → Ord h p s t → Ord h q s t := by
    intro p q s t hl hpq hov hqs hst
    have hps : Ord h p q s := (hO.total hov (hO.mem hst).1
      (fun e' => h.lt_irrefl (h.first q) (by rwa [Less, e'] at hl)) hqs
      (hO.ne₁₂ hst)).resolve_right fun k =>
        F.adjacent hpq hl (hO.rotate (hO.rotate k))
    exact hO.trans' hps hst
  rcases F.less_or_less e hx with hl | hl
  · exact succ hl e ho hy hB
  · refine (hO.total (ho.symm.trans (hO.mem hB).1) (ho.symm.trans (hO.mem hB).2) hy
      (hO.ne₂₃ hB) hz).resolve_right fun k => ?_
    exact hO.asymm hB (hO.rotate
      (succ hl e.symm ho.symm (hO.ne₁₃ hB) (hO.rotate (hO.rotate k))))

include F in
/-- Three darts with different images under the merging are ordered as these images. -/
theorem ord_merge_iff (h₁ : merge G a x ≠ merge G a y) (h₂ : merge G a y ≠ merge G a z)
    (h₃ : merge G a x ≠ merge G a z) :
    Ord h (merge G a x) (merge G a y) (merge G a z) ↔ Ord h x y z := by
  have hO := isCyclicOrder_ord h
  have idem : ∀ w, merge G a (merge G a w) = merge G a w := fun w => by
    rw [merge, if_neg F.merge_ne.1, if_neg F.merge_ne.2]
  have ne : ∀ {p q p' q' : G.Dart}, merge G a p = p' → merge G a q = q' → p' ≠ q' → p ≠ q :=
    fun hp hq hne e => hne (by rw [← hp, ← hq, e])
  constructor
  · intro k
    have k₁ := F.ord_congr (idem x) (ne rfl (idem y) h₁) (ne rfl (idem z) h₃) k
    have k₂ := F.ord_congr (idem y) (ne rfl (idem z) h₂) (ne rfl rfl h₁.symm) (hO.rotate k₁)
    have k₃ := F.ord_congr (idem z) (ne rfl rfl h₃.symm) (ne rfl rfl h₂.symm) (hO.rotate k₂)
    exact hO.rotate k₃
  · intro k
    have k₁ := F.ord_congr (idem x).symm (ne (idem x) rfl h₁) (ne (idem x) rfl h₃) k
    have k₂ := F.ord_congr (idem y).symm (ne (idem y) rfl h₂) (ne (idem y) (idem x) h₁.symm)
      (hO.rotate k₁)
    have k₃ := F.ord_congr (idem z).symm (ne (idem z) (idem x) h₃.symm)
      (ne (idem z) (idem y) h₂.symm) (hO.rotate k₂)
    exact hO.rotate k₃

include F in
/-- The two heads are not separated by another vertex. -/
theorem not_separated (hx : IsHead G a x) (hy : IsHead G a y) (huv : G.SameVertex u v)
    (hu : ¬ IsHead G a u) : Ord h u x v → ¬ Ord h v y u := by
  intro hB hB'
  have hO := isCyclicOrder_ord h
  have hsame : ∀ {p q}, IsHead G a p → G.SameVertex p q → Ord h u p v → Ord h v q u → False :=
    fun {p q} hp hpq k k' => h.noncrossing (h.first u) (h.first p) (h.first v) (h.first q)
      (Or.inl ⟨rfl, rfl, huv⟩) (Or.inl ⟨rfl, rfl, hpq⟩)
      (fun hc => hu (hp.congr (hc.elim (fun hh => hh.2.2.symm) fun hh => absurd rfl hh.1)))
      k k'
  -- each head lies on the same side as the other darts of its vertex
  have hside : ∀ {p q}, IsHead G a p → G.SameVertex p q → Ord h u p v → Ord h u q v := by
    intro p q hp hpq k
    have hq : IsHead G a q := hp.congr hpq
    refine ((hO.total ((hO.mem k).1.trans (F.merged_over (Or.inl hpq))) (hO.mem k).2
      (fun e => hu (e ▸ hq)) (fun e => hu ((e ▸ hq).congr huv.symm)) (hO.ne₁₃ k)).resolve_right
      fun k' => hsame hp hpq k k')
  have hside' : ∀ {p q}, IsHead G a p → G.SameVertex p q → Ord h v p u → Ord h v q u := by
    intro p q hp hpq k
    have hq : IsHead G a q := hp.congr hpq
    refine ((hO.total ((hO.mem k).1.trans (F.merged_over (Or.inl hpq))) (hO.mem k).2
      (fun e => hu ((e ▸ hq).congr huv.symm)) (fun e => hu (e ▸ hq)) (hO.ne₁₃ k)).resolve_right
      fun k' => hsame hq hpq.symm k' k)
  have hadj : ∀ w, ¬ Ord h (G.τ (G.σ a)) w (G.τ a) := fun w => F.adjacent
    (by rw [merge_τ, merge_τ]; simp [merge, F.ne_next, F.ne_τ]) (F.less_rev F.lt_next)
  -- two points on different sides enclose one end of the separating pair
  have hmid : ∀ {p q}, Ord h u p v → Ord h v q u → Ord h q u p ∧ Ord h p v q := fun k k' =>
    ⟨hO.rotate (hO.rotate (hO.trans k (hO.rotate (hO.rotate k')))),
      hO.trans' k (hO.rotate (hO.rotate k'))⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hsame (Or.inl hx) (hx.symm.trans hy) hB hB'
  · exact hadj u (hmid (hside (Or.inl hx) hx.symm hB) (hside' (Or.inr hy) hy.symm hB')).1
  · exact hadj v (hmid (hside (Or.inr hx) hx.symm hB) (hside' (Or.inl hy) hy.symm hB')).2
  · exact hsame (Or.inr hx) (hx.symm.trans hy) hB hB'

/-- The darts of the folded graph. -/
def Dart (G : FatGraph) (a : G.Dart) : Type :=
  {x : G.Dart // x ≠ G.σ a ∧ x ≠ G.τ (G.σ a)}

instance : Finite (Dart G a) :=
  inferInstanceAs (Finite {x : G.Dart // x ≠ G.σ a ∧ x ≠ G.τ (G.σ a)})

include F in
/-- The order at the vertices of the folded graph. -/
theorem isCyclicOrder_dart :
    IsCyclicOrder (fun x y : Dart G a => Merged G a x.1 y.1) fun x y z =>
      Ord h x.1 y.1 z.1 ∧ Merged G a x.1 y.1 ∧ Merged G a x.1 z.1 :=
  ((isCyclicOrder_ord h).restrict (equivalence_merged G a)
    fun _ _ hm => F.merged_over hm).comap Subtype.val_injective

/-- The rotation of the folded graph. -/
def rotation : Equiv.Perm (Dart G a) :=
  (IsCyclicOrder.exists_perm
    (⟨fun x => (equivalence_merged G a).refl x.1, (equivalence_merged G a).symm,
      (equivalence_merged G a).trans⟩ : Equivalence fun x y : Dart G a => Merged G a x.1 y.1)
    F.isCyclicOrder_dart).choose

theorem rotation_spec :
    (∀ x y : Dart G a, F.rotation.SameCycle x y ↔ Merged G a x.1 y.1) ∧
      ∀ x z : Dart G a, ¬ (Ord h x.1 z.1 (F.rotation x).1 ∧ Merged G a x.1 z.1 ∧
        Merged G a x.1 (F.rotation x).1) :=
  (IsCyclicOrder.exists_perm
    (⟨fun x => (equivalence_merged G a).refl x.1, (equivalence_merged G a).symm,
      (equivalence_merged G a).trans⟩ : Equivalence fun x y : Dart G a => Merged G a x.1 y.1)
    F.isCyclicOrder_dart).choose_spec

/-- **The folded graph.** -/
@[reducible] def graph : FatGraph where
  Dart := Dart G a
  σ := F.rotation
  τ x := ⟨G.τ x.1, fun e => x.2.2 (by rw [← G.τ_τ x.1, e]),
    fun e => x.2.1 (by rw [← G.τ_τ x.1, e, G.τ_τ])⟩
  τ_τ x := Subtype.ext (G.τ_τ x.1)
  τ_ne x e := G.τ_ne x.1 (congrArg Subtype.val e)
  marked := {x | x.1 ∈ G.marked}
  σ_mem_marked x := (F.merged_mem_marked ((F.rotation_spec.1 x _).1
    (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ x)))).symm

/-- The vertices of the folded graph. -/
theorem sameVertex_iff (x y : F.graph.Dart) :
    F.graph.SameVertex x y ↔ Merged G a x.1 y.1 :=
  F.rotation_spec.1 x y

/-- The order at the vertices of the folded graph is that of the strands. -/
theorem btw_iff (x y z : F.graph.Dart) :
    F.graph.Btw x y z ↔ Ord h x.1 y.1 z.1 ∧ Merged G a x.1 y.1 ∧ Merged G a x.1 z.1 := by
  have hc : IsCyclicOrder F.graph.SameVertex fun x y z : F.graph.Dart =>
      Ord h x.1 y.1 z.1 ∧ Merged G a x.1 y.1 ∧ Merged G a x.1 z.1 := by
    convert F.isCyclicOrder_dart using 1
    funext x y
    exact propext (F.sameVertex_iff x y)
  exact iff_of_eq (congrFun (congrFun (congrFun (hc.eq_btw F.rotation_spec.2).symm x) y) z)

/-- The image of a dart in the folded graph. -/
def proj (x : G.Dart) : F.graph.Dart :=
  ⟨merge G a x, F.merge_ne⟩

theorem proj_mk (x : G.Dart) : (F.proj x).1 = merge G a x :=
  rfl

theorem proj_τ (x : G.Dart) : F.proj (G.τ x) = F.graph.τ (F.proj x) :=
  Subtype.ext merge_τ

theorem proj_eq_iff : F.proj x = F.proj y ↔ merge G a x = merge G a y :=
  Subtype.ext_iff

theorem proj_val (x : F.graph.Dart) : F.proj x.1 = x := by
  refine Subtype.ext ?_
  show merge G a x.1 = x.1
  rw [merge, if_neg x.2.1, if_neg x.2.2]

theorem proj_merged_iff :
    F.graph.SameVertex (F.proj x) (F.proj y) ↔ Merged G a x y := by
  have hr := equivalence_merged G a
  exact (F.sameVertex_iff _ _).trans
    ⟨fun k => hr.trans (merged_merge G a x) (hr.trans k (hr.symm (merged_merge G a y))),
      fun k => hr.trans (hr.symm (merged_merge G a x)) (hr.trans k (merged_merge G a y))⟩

/-- The word of a dart in the folded graph. -/
def foldWord (x : G.Dart) : List F.graph.Dart :=
  [F.proj x]

/-- The order of the strands over one dart of the folded graph. -/
def foldLt (s t : Strand F.foldWord) : Prop :=
  F.proj s.1 = F.proj t.1 ∧ Less h s.1 t.1

theorem over_foldWord (s : Strand F.foldWord) : s.over = F.proj s.1 := by
  simp [Strand.over, foldWord]

theorem foldWord_strand_ext {s t : Strand F.foldWord} (e : s.1 = t.1) : s = t := by
  obtain ⟨d, i⟩ := s
  obtain ⟨d', j⟩ := t
  subst e
  exact congrArg (Sigma.mk d) (Fin.ext (by
    have := i.2
    have := j.2
    simp only [foldWord, List.length_singleton] at *
    omega))

include F in
/-- Strands at one vertex of the folded graph are ordered as over the target. -/
theorem cycBtw_of_ord {s t w : Strand F.foldWord} (hst : Merged G a s.1 t.1)
    (hsw : Merged G a s.1 w.1) (hB : Ord h s.1 t.1 w.1) : CycBtw F.foldLt s t w := by
  have hO := isCyclicOrder_ord h
  have hv : ∀ {p q : G.Dart}, Merged G a p q → F.graph.SameVertex (F.proj p) (F.proj q) :=
    fun k => F.proj_merged_iff.2 k
  -- merged strands are ordered as they follow each other
  have key : ∀ {p q r : G.Dart}, F.proj p = F.proj q → Ord h p q r → Less h p q := fun e k =>
    (F.less_or_less (F.proj_eq_iff.1 e) (hO.ne₁₂ k)).resolve_right fun l =>
      F.adjacent (F.proj_eq_iff.1 e.symm) l (hO.rotate k)
  simp only [CycBtw, foldLt, over_foldWord]
  by_cases e₁ : F.proj s.1 = F.proj t.1
  · refine Or.inr (Or.inl ⟨e₁, fun e => hO.ne₂₃ hB ?_, hv hsw, e₁, key e₁ hB⟩)
    exact F.eq_of_merge_eq (F.proj_eq_iff.1 e₁) (F.proj_eq_iff.1 e) (hO.ne₁₂ hB) (hO.ne₁₃ hB)
  by_cases e₂ : F.proj t.1 = F.proj w.1
  · exact Or.inr (Or.inr (Or.inl ⟨e₂, e₁, hv hst, e₂, key e₂ (hO.rotate hB)⟩))
  by_cases e₃ : F.proj w.1 = F.proj s.1
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e₃, e₁, hv hst, e₃,
      key e₃ (hO.rotate (hO.rotate hB))⟩)))
  have hr := equivalence_merged G a
  refine Or.inl ((F.btw_iff _ _ _).2 ⟨(F.ord_merge_iff (fun e => e₁ (Subtype.ext e))
    (fun e => e₂ (Subtype.ext e)) fun e => e₃ (Subtype.ext e.symm)).2 hB, ?_, ?_⟩)
  · exact (F.sameVertex_iff _ _).1 (hv hst)
  · exact (F.sameVertex_iff _ _).1 (hv hsw)

include F in
/-- The order of strands over the folded graph is that over the target. -/
theorem ord_of_cycBtw {s t w : Strand F.foldWord} (hB : CycBtw F.foldLt s t w) :
    Ord h s.1 t.1 w.1 := by
  have hO := isCyclicOrder_ord h
  have hr := equivalence_merged G a
  -- merged neighbours enclose no other strand
  have key : ∀ {p q r : G.Dart}, F.proj p = F.proj q → Less h p q → F.proj p ≠ F.proj r →
      F.graph.SameVertex (F.proj p) (F.proj r) → Ord h p q r := fun {p q r} e l hne k =>
    (hO.total (F.merged_over (F.proj_merged_iff.1 (e ▸ SameVertex.refl F.graph _)))
      (F.merged_over (F.proj_merged_iff.1 k))
      (fun e' => h.lt_irrefl (h.first q) (by rwa [Less, e'] at l))
      (fun e' => hne (e' ▸ e)) fun e' => hne (e' ▸ rfl)).resolve_right fun k' =>
        F.adjacent (F.proj_eq_iff.1 e) l (hO.rotate (hO.rotate k'))
  simp only [CycBtw, foldLt, over_foldWord] at hB
  rcases hB with hb | ⟨e, he, hv, -, l⟩ | ⟨e, he, hv, -, l⟩ | ⟨e, he, hv, -, l⟩ | ⟨e, e', hl⟩
  · refine (F.ord_merge_iff (fun k => hb.ne.1 (Subtype.ext k)) (fun k => hb.ne.2.1 (Subtype.ext k))
      fun k => hb.ne.2.2 (Subtype.ext k)).1 ((F.btw_iff _ _ _).1 hb).1
  · exact key e l he hv
  · exact hO.rotate (hO.rotate (key e l (Ne.symm he) hv.symm))
  · exact hO.rotate (key e l (e.symm ▸ he) (e.symm ▸ hv))
  · exfalso
    have three : ∀ {p q r : G.Dart}, Less h p q → Less h q r → F.proj p = F.proj q →
        F.proj q = F.proj r → False := fun {p q r} l l' k k' => by
      have hne : ∀ {i j}, Less h i j → i ≠ j := fun {i j} m c => h.lt_irrefl (h.first j) (by
        rwa [Less, c] at m)
      exact hne l' (F.eq_of_merge_eq (F.proj_eq_iff.1 k) (F.proj_eq_iff.1 (k.trans k')) (hne l)
        (hne (h.lt_trans _ _ _ l l')))
    rcases hl with ⟨⟨k, l⟩, k', l'⟩ | ⟨⟨k, l⟩, k', l'⟩ | ⟨⟨k, l⟩, k', l'⟩ <;>
      exact three l l' k k'

/-- **The fold.** -/
def foldMap : FatMap G F.graph where
  base := F.proj
  word := F.foldWord
  base_σ d := F.proj_merged_iff.2 (Or.inl (sameVertex_σ d))
  word_τ d := by
    show [F.proj (G.τ d)] = _
    rw [F.proj_τ]
    rfl
  isWalk d := by
    refine ⟨SameVertex.refl _ _, ?_⟩
    rw [F.proj_τ]
    exact SameVertex.refl _ _
  word_ne_nil d := List.cons_ne_nil _ _
  base_eq d := rfl
  lt := F.foldLt
  lt_over s t hl := by rw [F.over_foldWord, F.over_foldWord]; exact hl.1
  lt_irrefl s hl := h.lt_irrefl _ hl.2
  lt_trans s t u h₁ h₂ := ⟨h₁.1.trans h₂.1, h.lt_trans _ _ _ h₁.2 h₂.2⟩
  lt_total s t ho hne := by
    rw [F.over_foldWord, F.over_foldWord] at ho
    exact (F.less_or_less (F.proj_eq_iff.1 ho) fun e => hne (F.foldWord_strand_ext e)).imp
      (fun l => ⟨ho, l⟩) fun l => ⟨ho.symm, l⟩
  lt_rev s t s' t' hs ht hl := by
    refine ⟨?_, ?_⟩
    · rw [hs.1, ht.1, F.proj_τ, F.proj_τ, hl.1]
    · rw [hs.1, ht.1]
      exact F.less_rev hl.2
  ordered s t u _ _ _ hb := by
    exact F.cycBtw_of_ord (Or.inl hb.1) (Or.inl hb.2.1)
      (h.ordered (h.first _) (h.first _) (h.first _) rfl rfl rfl hb)
  noncrossing s t u w hsu htw hst hB hB' := by
    have hz : ∀ q : Strand F.foldWord, (q.2 : ℕ) = 0 := strand_snd_eq_zero fun _ => rfl
    exact h.noncrossing _ _ _ _
      (Or.inl ⟨rfl, rfl, hsu.elim (fun k => k.2.2) fun k => absurd (hz s) k.1⟩)
      (Or.inl ⟨rfl, rfl, htw.elim (fun k => k.2.2) fun k => absurd (hz t) k.1⟩)
      (fun k => hst (Or.inl ⟨hz s, hz t, k.elim (fun k => k.2.2) fun k => absurd rfl k.1⟩))
      (F.ord_of_cycBtw hB) (F.ord_of_cycBtw hB')
  base_mem_marked d hd := (F.merged_mem_marked (merged_merge G a d)).1 hd
  exists_marked_over x hx := ⟨x.1, hx, by rw [F.proj_val]⟩
  marked_injective d hd d' _ hv :=
    (F.proj_merged_iff.1 hv).resolve_right fun k => (k.1.notMem F) hd

/-- The word in the target of a dart of the folded graph. -/
def restWord (x : F.graph.Dart) : List H.Dart :=
  [h.base x.1]

theorem over_restWord (s : Strand F.restWord) : s.over = (h.first s.1.1).over := by
  rw [F.over_eq_base]
  simp [Strand.over, restWord, first]

theorem cycBtw_restWord_iff (s t w : Strand F.restWord) :
    CycBtw (fun p q : Strand F.restWord => Less h p.1.1 q.1.1) s t w ↔
      Ord h s.1.1 t.1.1 w.1.1 := by
  simp only [CycBtw, Ord, Less, over_restWord]

/-- **The map of the folded graph to the target.** -/
def restMap : FatMap F.graph H where
  base x := h.base x.1
  word := F.restWord
  base_σ x := F.sameVertex_base ((F.sameVertex_iff _ _).1 (sameVertex_σ x))
  word_τ x := by simp [restWord, revWalk, F.base_τ]
  isWalk x := by
    refine ⟨SameVertex.refl _ _, ?_⟩
    show H.SameVertex (H.τ (h.base x.1)) (h.base (G.τ x.1))
    rw [F.base_τ]
  word_ne_nil x := List.cons_ne_nil _ _
  base_eq x := rfl
  lt p q := Less h p.1.1 q.1.1
  lt_over p q hl := by
    rw [F.over_restWord, F.over_restWord]
    exact h.lt_over _ _ hl
  lt_irrefl p := h.lt_irrefl _
  lt_trans p q s := h.lt_trans _ _ _
  lt_total p q ho hne := h.lt_total _ _ (by rwa [F.over_restWord, F.over_restWord] at ho) fun e =>
    hne (by
      obtain ⟨d, i⟩ := p
      obtain ⟨d', j⟩ := q
      obtain rfl : d = d' := Subtype.ext (h.first_injective e)
      exact congrArg (Sigma.mk d) (Fin.ext (by
        have := i.2
        have := j.2
        simp only [restWord, List.length_singleton] at *
        omega)))
  lt_rev p q p' q' hp hq hl := by
    show Less h q'.1.1 p'.1.1
    rw [hp.1, hq.1]
    exact F.less_rev hl
  ordered s t w _ _ _ hb := (F.cycBtw_restWord_iff s t w).2 ((F.btw_iff _ _ _).1 hb).1
  noncrossing s t u w hsu htw hst hB hB' := by
    have hO := isCyclicOrder_ord h
    have hz : ∀ q : Strand F.restWord, (q.2 : ℕ) = 0 := strand_snd_eq_zero fun _ => rfl
    have hm : ∀ {p q : Strand F.restWord}, p.SameVertex q → Merged G a p.1.1 q.1.1 := fun {p q} k =>
      (F.sameVertex_iff _ _).1 (k.elim (fun k => k.2.2) fun k => absurd (hz p) k.1)
    have hne : ¬ Merged G a s.1.1 t.1.1 := fun k =>
      hst (Or.inl ⟨hz s, hz t, (F.sameVertex_iff _ _).2 k⟩)
    rw [F.cycBtw_restWord_iff] at hB hB'
    rcases hm hsu with k₁ | k₁ <;> rcases hm htw with k₂ | k₂
    · exact h.noncrossing _ _ _ _ (Or.inl ⟨rfl, rfl, k₁⟩) (Or.inl ⟨rfl, rfl, k₂⟩)
        (fun k => hne (Or.inl (k.elim (fun k => k.2.2) fun k => absurd rfl k.1))) hB hB'
    · exact F.not_separated k₂.1 k₂.2 k₁ (fun k => hne (Or.inr ⟨k, k₂.1⟩)) hB hB'
    · have e := hO.trans hB (hO.rotate (hO.rotate hB'))
      refine F.not_separated k₁.1 k₁.2 k₂.symm (fun k => hne (Or.inr ⟨k₁.1, k.congr k₂.symm⟩))
        ?_ ?_
      · exact hO.rotate (hO.rotate e)
      · exact hO.trans' hB (hO.rotate (hO.rotate hB'))
    · exact hne (Or.inr ⟨k₁.1, k₂.1⟩)
  base_mem_marked x hx := h.base_mem_marked _ hx
  exists_marked_over e he := by
    obtain ⟨d, hd, hv⟩ := h.exists_marked_over e he
    exact ⟨F.proj d, (F.merged_mem_marked (merged_merge G a d)).1 hd,
      by simpa [proj, F.base_merge] using hv⟩
  marked_injective x hx y hy hv :=
    (F.sameVertex_iff _ _).2 (Or.inl (h.marked_injective _ hx _ hy hv))

include F in
/-- The strands of two darts are ordered as those of their images. -/
theorem less_merge_iff (hne : merge G a x ≠ merge G a y) :
    Less h (merge G a x) (merge G a y) ↔ Less h x y := by
  have hw : ∀ {p q r : G.Dart}, merge G a p = merge G a q → merge G a r ≠ merge G a p →
      (Less h p r → Less h q r) ∧ (Less h r p → Less h r q) := by
    intro p q r e hr
    by_cases hpq : p = q
    · exact hpq ▸ ⟨id, id⟩
    have hrq : r ≠ q := fun k => hr (k ▸ e.symm)
    have ho := h.lt_over
    rcases F.less_or_less e hpq with l | l
    · refine ⟨fun k => ?_, fun k => h.lt_trans _ _ _ k l⟩
      refine (h.lt_total _ _ ((ho _ _ l).symm.trans (ho _ _ k))
        (fun e' => hrq (h.first_injective e').symm)).resolve_right fun k' => ?_
      exact F.adjacent e l (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨ho _ _ k, ho _ _ k', Or.inl ⟨k, k'⟩⟩))))
    · refine ⟨fun k => h.lt_trans _ _ _ l k, fun k => ?_⟩
      refine (h.lt_total _ _ ((ho _ _ k).trans (ho _ _ l).symm)
        (fun e' => hrq (h.first_injective e'))).resolve_right fun k' => ?_
      exact F.adjacent e.symm l (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨ho _ _ k', ho _ _ k, Or.inl ⟨k', k⟩⟩))))
  have idem : ∀ w, merge G a (merge G a w) = merge G a w := fun w => by
    rw [merge, if_neg F.merge_ne.1, if_neg F.merge_ne.2]
  constructor
  · intro k
    exact (hw (idem y) (r := x) (by rw [idem]; exact hne)).2
      ((hw (idem x) (r := merge G a y) (by rw [idem, idem]; exact hne.symm)).1 k)
  · intro k
    exact (hw (idem y).symm (r := merge G a x) (by rw [idem]; exact hne)).2
      ((hw (idem x).symm (r := y) hne.symm).1 k)

theorem foldMap_word (x : G.Dart) : F.foldMap.word x = [F.proj x] :=
  rfl

theorem restMap_word (x : F.graph.Dart) : F.restMap.word x = [h.base x.1] :=
  rfl

/-- The words of the given map are those of the fold followed by the rest. -/
theorem restMap_word_proj (x : G.Dart) : F.restMap.word (F.proj x) = h.word x := by
  rw [F.restMap_word, F.word_eq]
  exact congrArg (fun e => [e]) F.base_merge

theorem proj_next : F.proj a = F.proj (G.σ a) := by
  refine Subtype.ext ?_
  simp [proj, merge, F.ne_next, F.ne_τ]

theorem proj_surjective : Function.Surjective F.proj :=
  fun x => ⟨x.1, F.proj_val x⟩

/-- **The given map is the fold followed by the rest.** -/
theorem comp_restMap : F.restMap.comp F.foldMap = h := by
  have hw : ∀ d, (F.restMap.comp F.foldMap).word d = h.word d := fun d => by
    rw [comp_word, F.foldMap_word, List.flatMap_singleton]
    exact F.restMap_word_proj d
  refine FatMap.ext (funext fun d => F.base_merge) (funext hw) fun s t s' t' h₁ h₂ h₃ h₄ => ?_
  have hz : ∀ q : F.restMap.CompStrand F.foldMap, (q.2 : ℕ) = 0 :=
    strand_snd_eq_zero fun d => (congrArg List.length (hw d)).trans (F.length_eq_one d)
  have key : ∀ q : F.restMap.CompStrand F.foldMap,
      F.restMap.outer F.foldMap q = F.foldMap.first q.1 ∧
        F.restMap.inner F.foldMap q = F.restMap.first (F.proj q.1) := fun q =>
    F.restMap.outer_inner_eq F.foldMap (F.over_foldWord (F.foldMap.first q.1)).symm rfl
      (hz q)
  refine (comp_lt_iff s t).trans ?_
  rw [(key s).1, (key s).2, (key t).1, (key t).2, F.eq_first s', F.eq_first t', ← h₁, ← h₃]
  show Less h (merge G a s.1) (merge G a t.1) ∨
    F.restMap.first (F.proj s.1) = F.restMap.first (F.proj t.1) ∧
      (F.proj s.1 = F.proj t.1 ∧ Less h s.1 t.1) ↔ Less h s.1 t.1
  by_cases e : merge G a s.1 = merge G a t.1
  · rw [e]
    refine ⟨fun k => k.elim (fun k => absurd k (h.lt_irrefl _)) fun k => k.2.2, fun k => Or.inr ?_⟩
    rw [F.proj_eq_iff.2 e]
    exact ⟨rfl, rfl, k⟩
  · rw [F.less_merge_iff e]
    exact ⟨fun k => k.elim id fun k => k.2.2, Or.inl⟩

theorem foldMap_base (x : G.Dart) : F.foldMap.base x = F.proj x :=
  rfl

theorem mem_marked_proj : F.proj x ∈ F.graph.marked ↔ x ∈ G.marked :=
  (F.merged_mem_marked (merged_merge G a x)).symm

/-- Away from the fold the rotation is the given one. -/
theorem σ_proj (hu : u ≠ a) (hh : ¬ IsHead G a u) :
    F.graph.σ (F.proj u) = F.proj (G.σ u) := by
  have hr := equivalence_merged G a
  have hclass : ∀ {w}, Merged G a u w → G.SameVertex u w := fun k =>
    k.resolve_right fun k => hh k.1
  have hv : F.graph.SameVertex (F.proj u) (F.proj (G.σ u)) :=
    F.proj_merged_iff.2 (Or.inl (sameVertex_σ u))
  have hB := isCyclicOrder_btw F.graph
  have hnone : ∀ x, ¬ F.graph.Btw (F.proj u) x (F.proj (G.σ u)) := fun x hx => by
    obtain ⟨k, -, -⟩ := (F.btw_iff _ _ _).1 hx
    rw [← F.proj_val x] at k
    have hm : G.SameVertex u x.1 := hclass (F.proj_merged_iff.1 (by rw [F.proj_val]; exact hx.1))
    have k' := (F.ord_merge_iff (fun e => hx.ne.1 (Subtype.ext (e.trans
        (congrArg Subtype.val (F.proj_val x)))))
      (fun e => hx.ne.2.1 (Subtype.ext ((congrArg Subtype.val (F.proj_val x)).symm.trans e)))
      fun e => hx.ne.2.2 (Subtype.ext e)).1 k
    rcases btw_or_btw hm (sameVertex_σ u) (fun e => (isCyclicOrder_ord h).ne₁₂ k' e)
      (fun e => (isCyclicOrder_ord h).ne₁₃ k' e) (fun e => (isCyclicOrder_ord h).ne₂₃ k' e) with
      b | b
    · have := b.2.2.2.2
      rw [steps_σ_self] at this
      exact absurd this (by have := steps_pos hm; omega)
    · exact (isCyclicOrder_ord h).asymm k' ((isCyclicOrder_ord h).rotate
        (h.ordered (h.first _) (h.first _) (h.first _) rfl rfl rfl b))
  by_contra hne
  have hσ : F.graph.SameVertex (F.proj u) (F.graph.σ (F.proj u)) := sameVertex_σ _
  by_cases hu' : F.proj (G.σ u) = F.proj u
  · -- the vertex has only one dart left
    have hone : ∀ w, G.SameVertex u w → F.proj w = F.proj u := fun w hw => by
      obtain ⟨n, hn⟩ := hw.exists_nat_pow_eq
      rcases merge_eq_merge (F.proj_eq_iff.1 hu') with e | ⟨e, e'⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
      · rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self e n] at hn
        rw [hn]
      · -- the vertex consists of the two merged darts
        have hn' : ∀ m : ℕ, (G.σ ^ m) u = a ∨ (G.σ ^ m) u = G.σ a := fun m => by
          induction m with
          | zero => exact Or.inr e'
          | succ m ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            rcases ih with k | k <;> rw [k]
            exacts [Or.inr rfl, Or.inl (by rw [← e', e])]
        have hu'' : F.proj u = F.proj a := (congrArg F.proj e').trans F.proj_next.symm
        rcases hn' n with k | k <;> rw [hn] at k <;> rw [k, hu'']
        exact F.proj_next.symm
      · exact absurd e hu
      · exact absurd (e ▸ isHead_right G a) hh
      · exact absurd (e ▸ isHead_left G a) hh
    have hx := F.proj_val (F.graph.σ (F.proj u))
    exact hne (by
      rw [← hx, hone _ (hclass (F.proj_merged_iff.1 (by rw [hx]; exact hσ)))]
      exact hu'.symm)
  · by_cases hfix : F.graph.σ (F.proj u) = F.proj u
    · obtain ⟨n, hn⟩ := hv.exists_nat_pow_eq
      rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfix n] at hn
      exact hu' hn.symm
    rcases hB.total hσ hv (Ne.symm hfix) hne (Ne.symm hu') with k | k
    · exact hnone _ k
    · have := k.rotate.rotate.2.2.2.2
      rw [steps_σ_self] at this
      exact absurd this (by have := steps_pos hv; omega)

/-- **Existence of folds.** -/
theorem exists_fold {h : FatMap G H} {a : G.Dart} (F : h.IsFoldable a) :
    ∃ (G₁ : FatGraph) (p : FatMap G G₁) (h' : FatMap G₁ H), h'.comp p = h ∧
      (∀ d, (p.word d).length = 1) ∧ (∀ x, (h'.word x).length = 1) ∧
      Function.Surjective p.base ∧ p.base a = p.base (G.σ a) ∧
      (∀ u w, p.base u = p.base w → u = w ∨ (u = a ∧ w = G.σ a) ∨ (u = G.σ a ∧ w = a) ∨
        (u = G.τ a ∧ w = G.τ (G.σ a)) ∨ (u = G.τ (G.σ a) ∧ w = G.τ a)) ∧
      (∀ u, p.base u ∈ G₁.marked ↔ u ∈ G.marked) ∧
      (∀ u, u ≠ a → ¬ IsHead G a u → G₁.σ (p.base u) = p.base (G.σ u)) ∧
      ∀ u w, G₁.SameVertex (p.base u) (p.base w) ↔
        G.SameVertex u w ∨ (IsHead G a u ∧ IsHead G a w) :=
  ⟨F.graph, F.foldMap, F.restMap, F.comp_restMap, fun _ => rfl, fun _ => rfl, F.proj_surjective,
    F.proj_next, fun _ _ e => merge_eq_merge (F.proj_eq_iff.1 e), fun _ => F.mem_marked_proj,
    fun _ => F.σ_proj, fun _ _ => F.proj_merged_iff⟩

end IsFoldable

end FatMap

end FatGraph

end Surface

end
