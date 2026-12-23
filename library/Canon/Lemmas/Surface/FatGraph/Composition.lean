/-
Composition and iteration of fat maps.
-/
import Canon.Lemmas.Surface.FatGraph.Pinching

/-!
# Composition of fat maps

A strand of a composite runs through a strand of the inner map, the outer strand, and a strand of
the outer map over the dart under it, the inner strand.  The strands over one dart
are ordered first by their strands in the outer map and then by those in the inner map, which
makes the composite a fat map.

* `Surface.FatGraph.WalkMap.comp`, `Surface.FatGraph.FatMap.id`, `Surface.FatGraph.FatMap.comp`:
  the composite.
* `Surface.FatGraph.FatMap.outer`, `Surface.FatGraph.FatMap.inner`: the two parts of a strand.
* `Surface.FatGraph.FatMap.liftFirst`: the first strand over a strand of the inner map.
* `Surface.FatGraph.FatMap.comp_assoc`: composition is associative.
* `Surface.FatGraph.FatMap.iter`, `Surface.FatGraph.FatMap.iter_comm`: iteration.
* `Surface.FatGraph.FatMap.stretch_comp`, `Surface.FatGraph.FatMap.growth_comm`: the two orders
  of a composite have one growth.
* `Surface.FatGraph.FatMap.matrix_comp`: the matrix of a composite is the product.
-/

noncomputable section

namespace Surface

namespace FatGraph

variable {G H K L : FatGraph}

namespace WalkMap

/-- The identity. -/
@[simps]
protected def id (G : FatGraph) : WalkMap G G where
  base d := d
  word d := [d]
  base_σ d := sameVertex_σ d
  word_τ _ := rfl
  isWalk d := isWalk_singleton d

/-- The composite of two maps of graphs. -/
@[simps]
def comp (g : WalkMap H K) (f : WalkMap G H) : WalkMap G K where
  base d := g.base (f.base d)
  word d := g.wordImage (f.word d)
  base_σ d := g.sameVertex_base (f.base_σ d)
  word_τ d := by rw [f.word_τ, g.wordImage_revWalk]
  isWalk d := g.isWalk_wordImage (f.isWalk d)

variable (g : WalkMap G H)

/-- Every strand has a reverse. -/
theorem exists_isRev (s : Strand g.word) : ∃ t : Strand g.word, s.IsRev t := by
  have hl := g.length_word_reverse s.1
  have := s.2.isLt
  refine ⟨⟨G.τ s.1, ⟨(g.word s.1).length - 1 - s.2, by omega⟩⟩, rfl, ?_⟩
  simp only
  omega

/-- A strand is the reverse of its reverse. -/
theorem isRev_symm {s t : Strand g.word} (h : s.IsRev t) : t.IsRev s := by
  obtain ⟨h₁, h₂⟩ := h
  have hl := g.length_word_reverse s.1
  refine ⟨by rw [h₁, G.τ_τ], ?_⟩
  rw [← h₁] at hl
  omega

/-- A strand has only one reverse. -/
theorem isRev_unique {s t t' : Strand g.word} (h : s.IsRev t) (h' : s.IsRev t') : t = t' :=
  FatMap.strand_ext (h.1.trans h'.1.symm) (by have := h.2; have := h'.2; omega)

/-- The reverse of a strand runs over the reversed dart. -/
theorem over_of_isRev {s t : Strand g.word} (h : s.IsRev t) : t.over = H.τ s.over := by
  obtain ⟨d', i'⟩ := t
  obtain ⟨h₁, h₂⟩ := h
  obtain rfl : d' = G.τ s.1 := h₁
  simp only at h₂
  simp only [Strand.over, Fin.getElem_fin, g.word_τ, FatGraph.revWalk, List.getElem_map,
    List.getElem_reverse]
  congr 2
  omega

end WalkMap

namespace FatMap

/-- Two fat maps are equal when they have the same images and the same orders of strands. -/
@[ext (iff := false)]
theorem ext {g g' : FatMap G H} (hb : g.base = g'.base) (hw : g.word = g'.word)
    (hlt : ∀ (s t : g.Strands) (s' t' : g'.Strands), s.1 = s'.1 → (s.2 : ℕ) = s'.2 →
      t.1 = t'.1 → (t.2 : ℕ) = t'.2 → (g.lt s t ↔ g'.lt s' t')) : g = g' := by
  obtain ⟨⟨b, w, _, _, _⟩, _, _, lt, _, _, _, _, _, _, _, _, _, _⟩ := g
  obtain ⟨⟨b', w', _, _, _⟩, _, _, lt', _, _, _, _, _, _, _, _, _, _⟩ := g'
  obtain rfl : b = b' := hb
  obtain rfl : w = w' := hw
  obtain rfl : lt = lt' := funext₂ fun s t => propext (hlt s t s t rfl rfl rfl rfl)
  rfl

variable (g : FatMap H K) (f : FatMap G H)

/-- Every strand starts at one vertex with itself. -/
theorem strandSameVertex_refl (s : f.Strands) : s.SameVertex s :=
  (f.subdivision_sameVertex s s).1 (SameVertex.refl _ _)

/-! ### The strands of a composite -/

/-- The strands of a composite. -/
abbrev CompStrand : Type :=
  Strand (g.toWalkMap.comp f.toWalkMap).word

/-- The number of letters of the image under the composite before the image of the letter `i` of
an image. -/
def offset (d : G.Dart) (i : ℕ) : ℕ :=
  (g.wordImage ((f.word d).take i)).length

/-- No letters come first. -/
@[simp]
theorem offset_zero (d : G.Dart) : g.offset f d 0 = 0 := rfl

/-- All letters. -/
theorem offset_length (d : G.Dart) :
    g.offset f d (f.word d).length = ((g.toWalkMap.comp f.toWalkMap).word d).length := by
  rw [offset, List.take_length]
  rfl

/-- The letters before a later letter are more. -/
theorem offset_mono (d : G.Dart) {i j : ℕ} (h : i ≤ j) : g.offset f d i ≤ g.offset f d j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [offset, WalkMap.wordImage, List.take_add]

/-- The letters before the next letter. -/
theorem offset_next {a : f.Strands} {b : g.Strands} (hb : b.1 = a.over) :
    g.offset f a.1 (a.2 + 1) = g.offset f a.1 a.2 + (g.word b.1).length := by
  rw [hb, offset, offset, List.take_succ_eq_append_getElem a.2.isLt,
    g.toWalkMap.wordImage_append, List.length_append, g.toWalkMap.wordImage_cons,
    g.toWalkMap.wordImage_nil, List.append_nil]
  rfl

/-- The letters of the inner strand lie between those before the outer one and the next. -/
theorem offset_add_lt {a : f.Strands} {b : g.Strands} (hb : b.1 = a.over) :
    g.offset f a.1 a.2 + b.2 < g.offset f a.1 (a.2 + 1) := by
  rw [g.offset_next f hb]
  exact Nat.add_lt_add_left b.2.isLt _

/-- The letters before a letter and before its place in the reversed image are all. -/
theorem offset_rev (d : G.Dart) {i : ℕ} (h : i ≤ (f.word d).length) :
    g.offset f d i + g.offset f (G.τ d) ((f.word d).length - i) =
      ((g.toWalkMap.comp f.toWalkMap).word d).length := by
  have h1 : (f.word (G.τ d)).take ((f.word d).length - i) = H.revWalk ((f.word d).drop i) := by
    rw [f.word_τ, revWalk, revWalk, ← List.map_take, List.take_reverse]
    congr 3
    omega
  rw [offset, offset, h1, g.toWalkMap.wordImage_revWalk, revWalk, List.length_map,
    List.length_reverse, ← List.length_append, ← g.toWalkMap.wordImage_append,
    List.take_append_drop]
  rfl

/-- The letters before two outer strands that meet. -/
theorem offset_meet {a a' : f.Strands} (h₁ : a'.1 = G.τ a.1)
    (h₂ : (a.2 : ℕ) + a'.2 = (f.word a.1).length) :
    g.offset f a.1 a.2 + g.offset f a'.1 a'.2 =
      ((g.toWalkMap.comp f.toWalkMap).word a.1).length := by
  obtain ⟨d', i'⟩ := a'
  obtain rfl : d' = G.τ a.1 := h₁
  rw [← g.offset_rev f a.1 a.2.isLt.le]
  congr 2
  simp only at h₂ ⊢
  omega

/-- The letters before two reversed outer strands. -/
theorem offset_isRev {a a' : f.Strands} {b : g.Strands} (hb : b.1 = a.over) (h : a.IsRev a') :
    g.offset f a.1 a.2 + (g.word b.1).length + g.offset f a'.1 a'.2 =
      ((g.toWalkMap.comp f.toWalkMap).word a.1).length := by
  obtain ⟨d', i'⟩ := a'
  obtain ⟨h₁, h₂⟩ := h
  obtain rfl : d' = G.τ a.1 := h₁
  rw [← g.offset_next f hb, ← g.offset_rev f a.1 (Nat.succ_le_of_lt a.2.isLt)]
  congr 2
  simp only at h₂ ⊢
  omega

/-- The outer strand and the inner strand of a strand of a composite, with their place. -/
theorem exists_split (s : g.CompStrand f) : ∃ (a : f.Strands) (b : g.Strands),
    b.1 = a.over ∧ s.1 = a.1 ∧ (s.2 : ℕ) = g.offset f a.1 a.2 + b.2 := by
  classical
  obtain ⟨d, k⟩ := s
  have hk : (k : ℕ) < g.offset f d (f.word d).length := by rw [offset_length]; exact k.isLt
  have hex : ∃ i, (k : ℕ) < g.offset f d i := ⟨_, hk⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0, offset_zero] at this
    omega
  have h1 : (k : ℕ) < g.offset f d (i + 1) := hi ▸ Nat.find_spec hex
  have h2 : g.offset f d i ≤ k := not_lt.1 (Nat.find_min hex (by omega))
  have hil : i < (f.word d).length := by
    have := Nat.find_min' hex hk
    omega
  have h3 := g.offset_next f (a := ⟨d, ⟨i, hil⟩⟩) (b := g.first (f.word d)[i]) rfl
  simp only [first] at h3
  refine ⟨⟨d, ⟨i, hil⟩⟩, ⟨(f.word d)[i], ⟨k - g.offset f d i, by omega⟩⟩, rfl, rfl, ?_⟩
  simp only
  omega

/-- The outer and the inner strand are determined by the place. -/
theorem split_unique {a a' : f.Strands} {b b' : g.Strands} (hb : b.1 = a.over)
    (hb' : b'.1 = a'.over) (hd : a.1 = a'.1)
    (hk : g.offset f a.1 a.2 + b.2 = g.offset f a'.1 a'.2 + b'.2) : a = a' ∧ b = b' := by
  have h1 := g.offset_add_lt f hb
  have h2 := g.offset_add_lt f hb'
  have e : ∀ i, g.offset f a'.1 i = g.offset f a.1 i := fun i => by rw [hd]
  simp only [e] at hk h2
  obtain rfl : a = a' := by
    refine strand_ext hd ?_
    rcases lt_trichotomy (a.2 : ℕ) a'.2 with h | h | h
    · have := g.offset_mono f a.1 (show (a.2 : ℕ) + 1 ≤ a'.2 by omega)
      omega
    · exact h
    · have := g.offset_mono f a.1 (show (a'.2 : ℕ) + 1 ≤ a.2 by omega)
      omega
  exact ⟨rfl, strand_ext (hb.trans hb'.symm) (by omega)⟩

/-- The outer strand: the strand of the first map through which a strand of a composite runs. -/
def outer (s : g.CompStrand f) : f.Strands :=
  (g.exists_split f s).choose

/-- The inner strand: the strand of the second map as which a strand of a composite runs. -/
def inner (s : g.CompStrand f) : g.Strands :=
  (g.exists_split f s).choose_spec.choose

/-- The inner strand belongs to the dart under the outer one. -/
theorem inner_fst (s : g.CompStrand f) : (g.inner f s).1 = (g.outer f s).over :=
  (g.exists_split f s).choose_spec.choose_spec.1

/-- The outer strand belongs to the same dart. -/
theorem outer_fst (s : g.CompStrand f) : (g.outer f s).1 = s.1 :=
  (g.exists_split f s).choose_spec.choose_spec.2.1.symm

/-- The place of a strand of a composite. -/
theorem val_eq (s : g.CompStrand f) :
    (s.2 : ℕ) = g.offset f (g.outer f s).1 (g.outer f s).2 + (g.inner f s).2 :=
  (g.exists_split f s).choose_spec.choose_spec.2.2

/-- The image of the dart of the outer strand. -/
theorem length_outer (s : g.CompStrand f) :
    ((g.toWalkMap.comp f.toWalkMap).word (g.outer f s).1).length =
      ((g.toWalkMap.comp f.toWalkMap).word s.1).length := by
  rw [g.outer_fst]

/-- A strand of a composite is found by its outer and inner strand. -/
theorem outer_inner_eq {s : g.CompStrand f} {a : f.Strands} {b : g.Strands} (hb : b.1 = a.over)
    (hd : s.1 = a.1) (hk : (s.2 : ℕ) = g.offset f a.1 a.2 + b.2) :
    g.outer f s = a ∧ g.inner f s = b :=
  g.split_unique f (g.inner_fst f s) hb ((g.outer_fst f s).trans hd)
    ((g.val_eq f s).symm.trans hk)

/-- The outer and the inner strand determine a strand of a composite. -/
theorem split_ext {s t : g.CompStrand f} (h₁ : g.outer f s = g.outer f t)
    (h₂ : g.inner f s = g.inner f t) : s = t :=
  strand_ext (by rw [← g.outer_fst f s, h₁, g.outer_fst])
    (by rw [g.val_eq, g.val_eq, h₁, h₂])

/-- Every pair of a strand and a strand of the dart under it is a strand of a composite. -/
theorem exists_of_split (a : f.Strands) (b : g.Strands) (hb : b.1 = a.over) :
    ∃ s : g.CompStrand f, g.outer f s = a ∧ g.inner f s = b := by
  have h : g.offset f a.1 a.2 + b.2 < ((g.toWalkMap.comp f.toWalkMap).word a.1).length :=
    lt_of_lt_of_le (g.offset_add_lt f hb)
      ((g.offset_mono f a.1 (Nat.succ_le_of_lt a.2.isLt)).trans_eq (g.offset_length f a.1))
  exact ⟨⟨a.1, ⟨_, h⟩⟩, g.outer_inner_eq f hb rfl rfl⟩

/-- A strand of a composite runs over the dart under its inner strand. -/
theorem over_inner (s : g.CompStrand f) : s.over = (g.inner f s).over := by
  suffices key : ∀ (a : f.Strands) (j : Fin (g.word a.over).length) (t : g.CompStrand f),
      t.1 = a.1 → (t.2 : ℕ) = g.offset f a.1 a.2 + j → t.over = (g.word a.over)[(j : ℕ)] by
    have hval := g.val_eq f s
    have hfst := g.inner_fst f s
    rw [key (g.outer f s) ⟨(g.inner f s).2, by rw [← hfst]; exact (g.inner f s).2.isLt⟩ s
      (g.outer_fst f s).symm hval]
    simp only [Strand.over, Fin.getElem_fin]
    congr 2
    exact hfst.symm
  rintro ⟨d, i⟩ j ⟨d', k⟩ hd hk
  obtain rfl : d' = d := hd
  simp only at hk
  have h1 : g.wordImage (f.word d') = g.wordImage ((f.word d').take i) ++
      (g.word (f.word d')[(i : ℕ)] ++ g.wordImage ((f.word d').drop (i + 1))) := by
    rw [← g.toWalkMap.wordImage_cons, ← g.toWalkMap.wordImage_append,
      ← List.drop_eq_getElem_cons i.isLt, List.take_append_drop]
  have hj := j.isLt
  simp only [Strand.over, Fin.getElem_fin, WalkMap.comp_word, hk, h1, offset] at hj ⊢
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  simp

/-- Only first strands of first strands are first. -/
theorem val_eq_zero_iff (s : g.CompStrand f) :
    (s.2 : ℕ) = 0 ↔ ((g.outer f s).2 : ℕ) = 0 ∧ ((g.inner f s).2 : ℕ) = 0 := by
  rw [g.val_eq, Nat.add_eq_zero_iff]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => by rw [h, offset_zero]⟩
  by_contra hne
  have h0 : 0 < (f.word (g.outer f s).1).length := List.length_pos_of_ne_nil (f.word_ne_nil _)
  have h1 := g.offset_mono f (g.outer f s).1 (show 1 ≤ ((g.outer f s).2 : ℕ) by omega)
  have h2 := g.offset_add_lt f (a := f.first (g.outer f s).1)
    (b := g.first (f.first (g.outer f s).1).over) rfl
  simp only [first, offset_zero, Nat.zero_add] at h1 h2
  omega

/-- A strand of a composite is marked when its outer and inner strands are first and marked. -/
theorem isMarked_comp_iff (s : g.CompStrand f) :
    s.IsMarked ↔ (g.outer f s).IsMarked ∧ ((g.inner f s).2 : ℕ) = 0 := by
  rw [Strand.IsMarked, Strand.IsMarked, g.val_eq_zero_iff,
    show (g.outer f s).1 ∈ G.marked ↔ s.1 ∈ G.marked by rw [g.outer_fst]]
  tauto

/-- Reversal reverses the outer and the inner strand. -/
theorem isRev_split {s t : g.CompStrand f} (h : s.IsRev t) :
    (g.outer f s).IsRev (g.outer f t) ∧ (g.inner f s).IsRev (g.inner f t) := by
  obtain ⟨a, ha⟩ := f.toWalkMap.exists_isRev (g.outer f s)
  obtain ⟨b, hb⟩ := g.toWalkMap.exists_isRev (g.inner f s)
  have hab : b.1 = a.over := by rw [hb.1, f.toWalkMap.over_of_isRev ha, g.inner_fst]
  have h1 := g.offset_isRev f (g.inner_fst f s) ha
  have h2 := g.val_eq f s
  have h3 := g.length_outer f s
  have h4 := hb.2
  have h5 := h.2
  obtain ⟨e₁, e₂⟩ := g.outer_inner_eq f (s := t) hab
    (by rw [h.1, ha.1, g.outer_fst]) (by omega)
  exact ⟨e₁ ▸ ha, e₂ ▸ hb⟩

/-- **The vertices of the subdivided source of a composite.** -/
theorem sameVertex_comp_iff {s t : g.CompStrand f} : s.SameVertex t ↔
    (((g.inner f s).2 : ℕ) = 0 ∧ ((g.inner f t).2 : ℕ) = 0 ∧
      (g.outer f s).SameVertex (g.outer f t)) ∨
    (((g.inner f s).2 : ℕ) ≠ 0 ∧ (s = t ∨ ((g.outer f s).IsRev (g.outer f t) ∧
      ((g.inner f s).2 : ℕ) + (g.inner f t).2 = (g.word (g.inner f s).1).length))) := by
  have hval := g.val_eq f s
  have hlen := g.length_outer f s
  have ht' := g.val_eq f t
  constructor
  · rintro (⟨hs, ht, h⟩ | ⟨hs, rfl | ⟨h₁, h₂⟩⟩)
    · rw [val_eq_zero_iff] at hs ht
      exact Or.inl ⟨hs.2, ht.2, Or.inl ⟨hs.1, ht.1, by rwa [g.outer_fst, g.outer_fst]⟩⟩
    · by_cases hj : ((g.inner f s).2 : ℕ) = 0
      · exact Or.inl ⟨hj, hj, f.strandSameVertex_refl _⟩
      · exact Or.inr ⟨hj, Or.inl rfl⟩
    · have hlt := (g.inner f s).2.isLt
      by_cases hj : ((g.inner f s).2 : ℕ) = 0
      · -- between the images of two letters
        have hi : ((g.outer f s).2 : ℕ) ≠ 0 := fun h0 => hs ((g.val_eq_zero_iff f s).2 ⟨h0, hj⟩)
        have hilt := (g.outer f s).2.isLt
        have hl := f.toWalkMap.length_word_reverse (g.outer f s).1
        let a : f.Strands := ⟨G.τ (g.outer f s).1,
          ⟨(f.word (g.outer f s).1).length - (g.outer f s).2, by omega⟩⟩
        have ha2 : (a.2 : ℕ) = (f.word (g.outer f s).1).length - (g.outer f s).2 := rfl
        have h1 := g.offset_meet f (a := g.outer f s) (a' := a) rfl (by omega)
        have hb2 : ((g.first a.over).2 : ℕ) = 0 := rfl
        obtain ⟨e₁, e₂⟩ := g.outer_inner_eq f (s := t) (a := a) (b := g.first a.over) rfl
          (by rw [h₁]; exact congrArg G.τ (g.outer_fst f s).symm) (by omega)
        rw [e₁, e₂]
        exact Or.inl ⟨hj, rfl, Or.inr ⟨hi, Or.inr ⟨rfl, by omega⟩⟩⟩
      · -- inner the image of a letter
        obtain ⟨a, ha⟩ := f.toWalkMap.exists_isRev (g.outer f s)
        have hl : (g.word a.over).length = (g.word (g.inner f s).1).length := by
          rw [f.toWalkMap.over_of_isRev ha, ← g.inner_fst, g.toWalkMap.length_word_reverse]
        let b : g.Strands := ⟨a.over, ⟨(g.word (g.inner f s).1).length - (g.inner f s).2,
          by omega⟩⟩
        have hb2 : (b.2 : ℕ) = (g.word (g.inner f s).1).length - (g.inner f s).2 := rfl
        have h1 := g.offset_isRev f (g.inner_fst f s) ha
        obtain ⟨e₁, e₂⟩ := g.outer_inner_eq f (s := t) (a := a) (b := b) rfl
          (by rw [h₁, ha.1, g.outer_fst]) (by omega)
        rw [e₁, e₂]
        exact Or.inr ⟨hj, Or.inr ⟨ha, by omega⟩⟩
  · rintro (⟨hs, ht, h⟩ | ⟨hj, rfl | ⟨hrev, hsum⟩⟩)
    · rcases h with ⟨has, hat, h⟩ | ⟨has, e | ⟨e₁, e₂⟩⟩
      · refine Or.inl ⟨(g.val_eq_zero_iff f s).2 ⟨has, hs⟩,
          (g.val_eq_zero_iff f t).2 ⟨hat, ht⟩, ?_⟩
        rwa [g.outer_fst, g.outer_fst] at h
      · refine Or.inr ⟨fun h0 => has ((g.val_eq_zero_iff f s).1 h0).1,
          Or.inl (g.split_ext f e (strand_ext ?_ (by omega)))⟩
        rw [g.inner_fst, g.inner_fst, e]
      · refine Or.inr ⟨fun h0 => has ((g.val_eq_zero_iff f s).1 h0).1, Or.inr ⟨?_, ?_⟩⟩
        · rwa [g.outer_fst, g.outer_fst] at e₁
        · have h1 := g.offset_meet f e₁ e₂
          omega
    · exact Or.inr ⟨fun h0 => hj ((g.val_eq_zero_iff f s).1 h0).2, Or.inl rfl⟩
    · refine Or.inr ⟨fun h0 => hj ((g.val_eq_zero_iff f s).1 h0).2, Or.inr ⟨?_, ?_⟩⟩
      · rw [← g.outer_fst f t, hrev.1, g.outer_fst]
      · have h1 := g.offset_isRev f (g.inner_fst f s) hrev
        omega

/-- Meeting strands of a composite have meeting inner strands. -/
theorem sameVertex_inner {s t : g.CompStrand f} (h : s.SameVertex t) :
    (g.inner f s).SameVertex (g.inner f t) := by
  rcases (g.sameVertex_comp_iff f).1 h with ⟨hs, ht, h⟩ | ⟨hs, rfl | ⟨h₁, h₂⟩⟩
  · refine Or.inl ⟨hs, ht, ?_⟩
    rw [g.inner_fst, g.inner_fst]
    exact f.sameVertex_over h
  · exact Or.inr ⟨hs, Or.inl rfl⟩
  · refine Or.inr ⟨hs, Or.inr ⟨?_, h₂⟩⟩
    rw [g.inner_fst, g.inner_fst]
    exact f.toWalkMap.over_of_isRev h₁

/-! ### The order of the strands of a composite -/

/-- Strands over one dart are compared first in the outer map. -/
def compLt (s t : g.CompStrand f) : Prop :=
  g.lt (g.inner f s) (g.inner f t) ∨
    (g.inner f s = g.inner f t ∧ f.lt (g.outer f s) (g.outer f t))

variable {g f}
variable {s t u v : g.CompStrand f}

/-- The composite order has no two-cycles. -/
theorem compLt_asymm (s t : g.CompStrand f) (h : g.compLt f s t) : ¬ g.compLt f t s := by
  rintro (h' | ⟨e', h'⟩) <;> rcases h with h | ⟨e, h⟩
  · exact g.lt_asymm h h'
  · exact g.lt_irrefl _ (e ▸ h')
  · exact g.lt_irrefl _ (e' ▸ h)
  · exact f.lt_asymm h h'

/-- Inner strands in cyclic order give strands in cyclic order. -/
theorem cycBtw_of_inner (h : CycBtw g.lt (g.inner f s) (g.inner f t) (g.inner f u)) :
    CycBtw (g.compLt f) s t u := by
  simp only [CycBtw, g.over_inner f] at h ⊢
  rcases h with h | ⟨e, h₁, h₂, h⟩ | ⟨e, h₁, h₂, h⟩ | ⟨e, h₁, h₂, h⟩ | ⟨e, e', h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨e, h₁, h₂, Or.inl h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, h₁, h₂, Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, h₁, h₂, Or.inl h⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨e, e', ?_⟩)))
    exact h.imp (fun h => ⟨Or.inl h.1, Or.inl h.2⟩)
      (Or.imp (fun h => ⟨Or.inl h.1, Or.inl h.2⟩) fun h => ⟨Or.inl h.1, Or.inl h.2⟩)

/-- Different inner strands in cyclic order come from the cyclic order of the outer map. -/
theorem inner_of_cycBtw (h₁ : g.inner f s ≠ g.inner f t) (h₂ : g.inner f t ≠ g.inner f u)
    (h₃ : g.inner f s ≠ g.inner f u) (h : CycBtw (g.compLt f) s t u) :
    CycBtw g.lt (g.inner f s) (g.inner f t) (g.inner f u) := by
  simpa only [CycBtw, compLt, g.over_inner f, h₁, h₂, h₃, h₁.symm, h₂.symm, h₃.symm, false_and,
    or_false] using h

/-- Two strands with one inner strand and a strand with another one. -/
theorem compBtw_of_lt (e : g.inner f s = g.inner f t) (hne : g.inner f s ≠ g.inner f u)
    (hv : K.SameVertex (g.inner f s).over (g.inner f u).over)
    (h : f.lt (g.outer f s) (g.outer f t)) : CycBtw (g.compLt f) s t u := by
  have ho : s.over = t.over := by rw [g.over_inner f, g.over_inner f, e]
  have hst : g.compLt f s t := Or.inr ⟨e, h⟩
  rw [← g.over_inner f, ← g.over_inner f] at hv
  by_cases ho' : s.over = u.over
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨ho, ho.symm.trans ho', ?_⟩)))
    rw [g.over_inner f, g.over_inner f] at ho'
    rcases g.lt_total _ _ ho' hne with h' | h'
    · exact Or.inl ⟨hst, Or.inl (e ▸ h')⟩
    · exact Or.inr (Or.inr ⟨Or.inl h', hst⟩)
  · exact Or.inr (Or.inl ⟨ho, ho', hv, hst⟩)

/-- Two strands with one inner strand in cyclic order with another one are ordered. -/
theorem lt_of_compBtw (e : g.inner f s = g.inner f t) (hne : g.inner f s ≠ g.inner f u)
    (h : CycBtw (g.compLt f) s t u) : f.lt (g.outer f s) (g.outer f t) := by
  have ho : s.over = t.over := by rw [g.over_inner f, g.over_inner f, e]
  have hst : g.compLt f s t := by
    rcases h with h | ⟨-, -, -, h⟩ | ⟨-, h', -⟩ | ⟨-, h', -⟩ |
      ⟨-, -, ⟨h, -⟩ | ⟨h, h'⟩ | ⟨-, h⟩⟩
    · exact absurd ho h.ne.1
    · exact h
    · exact absurd ho h'
    · exact absurd ho h'
    · exact h
    · rcases h with h | ⟨e₁, -⟩
      · rcases h' with h' | ⟨e₂, -⟩
        · exact absurd (e ▸ h') (g.lt_asymm h)
        · exact absurd e₂.symm hne
      · exact absurd (e.trans e₁) hne
    · exact h
  exact hst.elim (fun h => absurd (e ▸ h) (g.lt_irrefl _)) (·.2)

/-- Cyclic orders of outer strands give those of strands with first inner strands. -/
theorem cycBtw_of_outer (hs : ((g.inner f s).2 : ℕ) = 0) (ht : ((g.inner f t).2 : ℕ) = 0)
    (hu : ((g.inner f u).2 : ℕ) = 0)
    (h : CycBtw f.lt (g.outer f s) (g.outer f t) (g.outer f u)) :
    CycBtw (g.compLt f) s t u := by
  have key : ∀ {s t u : g.CompStrand f}, ((g.inner f s).2 : ℕ) = 0 →
      ((g.inner f t).2 : ℕ) = 0 → ((g.inner f u).2 : ℕ) = 0 →
      (g.outer f s).over = (g.outer f t).over → (g.outer f s).over ≠ (g.outer f u).over →
      H.SameVertex (g.outer f s).over (g.outer f u).over →
      f.lt (g.outer f s) (g.outer f t) → CycBtw (g.compLt f) s t u := by
    intro s t u hs ht hu e hne hv hlt
    refine compBtw_of_lt (strand_ext ?_ (hs.trans ht.symm)) (fun e' => hne ?_)
      (g.sameVertex_over (Or.inl ⟨hs, hu, by rwa [g.inner_fst, g.inner_fst]⟩)) hlt
    · rw [g.inner_fst, g.inner_fst, e]
    · rw [← g.inner_fst f s, e', g.inner_fst]
  rcases h with h | ⟨e, hne, hv, hlt⟩ | ⟨e, hne, hv, hlt⟩ | ⟨e, hne, hv, hlt⟩ | ⟨e, e', hlt⟩
  · exact cycBtw_of_inner (g.ordered _ _ _ hs ht hu (by rwa [g.inner_fst, g.inner_fst,
      g.inner_fst]))
  · exact key hs ht hu e hne hv hlt
  · exact (key ht hu hs e hne.symm hv.symm hlt).rotate.rotate
  · exact (key hu hs ht e (e.symm ▸ hne) (e.symm ▸ hv) hlt).rotate
  · have e₁ : g.inner f s = g.inner f t :=
      strand_ext (by rw [g.inner_fst, g.inner_fst, e]) (hs.trans ht.symm)
    have e₂ : g.inner f t = g.inner f u :=
      strand_ext (by rw [g.inner_fst, g.inner_fst, e']) (ht.trans hu.symm)
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [g.over_inner f, g.over_inner f, e₁],
      by rw [g.over_inner f, g.over_inner f, e₂], ?_⟩)))
    rcases hlt with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inl ⟨Or.inr ⟨e₁, p⟩, Or.inr ⟨e₂, q⟩⟩
    · exact Or.inr (Or.inl ⟨Or.inr ⟨e₂, p⟩, Or.inr ⟨(e₁.trans e₂).symm, q⟩⟩)
    · exact Or.inr (Or.inr ⟨Or.inr ⟨(e₁.trans e₂).symm, p⟩, Or.inr ⟨e₁, q⟩⟩)

/-- Vertices of the subdivided source of a composite do not cross. -/
theorem comp_noncrossing (hsu : s.SameVertex u) (htv : t.SameVertex v) (hst : ¬ s.SameVertex t)
    (h₁ : CycBtw (g.compLt f) s t u) : ¬ CycBtw (g.compLt f) u v s := by
  intro h₂
  have isu := g.sameVertex_inner f hsu
  have itv := g.sameVertex_inner f htv
  by_cases hb : (g.inner f s).SameVertex (g.inner f t)
  swap
  · have nst : g.inner f s ≠ g.inner f t := fun e =>
      hb (e ▸ g.strandSameVertex_refl _)
    have ntu : g.inner f t ≠ g.inner f u := fun e => hb (e ▸ isu)
    have nvs : g.inner f v ≠ g.inner f s := fun e =>
      hb (strandSameVertex_symm (e ▸ itv))
    have nuv : g.inner f u ≠ g.inner f v := fun e =>
      hb (strandSameVertex_trans (e ▸ isu) (strandSameVertex_symm itv))
    by_cases esu : g.inner f u = g.inner f s
    · exact f.lt_asymm (lt_of_compBtw esu (esu ▸ nst) h₁.rotate.rotate)
        (lt_of_compBtw esu.symm (Ne.symm nvs) h₂.rotate.rotate)
    · exact g.noncrossing _ _ _ _ isu itv hb (inner_of_cycBtw nst ntu (Ne.symm esu) h₁)
        (inner_of_cycBtw nuv nvs esu h₂)
  obtain ⟨hst', htu, hsu'⟩ := h₁.ne compLt_asymm
  obtain ⟨huv, hvs, hus⟩ := h₂.ne compLt_asymm
  by_cases hj : ((g.inner f s).2 : ℕ) = 0
  · -- all inner strands are first
    rcases hb with ⟨-, ht, hb⟩ | ⟨hb, -⟩
    swap
    · exact hb hj
    rcases (g.sameVertex_comp_iff f).1 hsu with ⟨-, hu, asu⟩ | ⟨h, -⟩
    swap
    · exact h hj
    rcases (g.sameVertex_comp_iff f).1 htv with ⟨-, hv, atv⟩ | ⟨h, -⟩
    swap
    · exact h ht
    have hne : ∀ {p q : g.CompStrand f}, ((g.inner f p).2 : ℕ) = 0 →
        ((g.inner f q).2 : ℕ) = 0 → p ≠ q → g.outer f p ≠ g.outer f q := fun hp hq hpq e =>
      hpq (g.split_ext f e (strand_ext (by rw [g.inner_fst, g.inner_fst, e]) (hp.trans hq.symm)))
    have ast : ¬ (g.outer f s).SameVertex (g.outer f t) := fun h =>
      hst ((g.sameVertex_comp_iff f).2 (Or.inl ⟨hj, ht, h⟩))
    rw [g.inner_fst, g.inner_fst] at hb
    have vsu := f.sameVertex_over asu
    have vsv := hb.trans (f.sameVertex_over atv)
    refine f.noncrossing _ _ _ _ asu atv ast ?_ ?_
    · refine (f.cycBtw_or_cycBtw hb vsu (hne hj ht hst') (hne hj hu hsu')
        (hne ht hu htu)).resolve_right fun h => ?_
      exact h₁.asymm compLt_asymm (cycBtw_of_outer hj hu ht h)
    · refine (f.cycBtw_or_cycBtw (vsu.symm.trans vsv) vsu.symm (hne hu hv huv) (hne hu hj hus)
        (hne hv hj hvs)).resolve_right fun h => ?_
      exact h₂.asymm compLt_asymm (cycBtw_of_outer hu hj hv h)
  -- all inner strands are interior
  rcases (g.sameVertex_comp_iff f).1 hsu with ⟨h, -⟩ | ⟨-, rfl | ⟨rsu, lsu⟩⟩
  · exact hj h
  · exact hsu' rfl
  have hfu : (g.inner f u).1 = H.τ (g.inner f s).1 := by
    rw [g.inner_fst, g.inner_fst]
    exact f.toWalkMap.over_of_isRev rsu
  have nsu : g.inner f s ≠ g.inner f u := fun e => H.τ_ne _ (hfu.symm.trans (e ▸ rfl))
  rcases hb with ⟨h, -⟩ | ⟨-, e | ⟨ft, lt'⟩⟩
  · exact hj h
  · -- the second strand has the inner strand of the first
    rcases (g.sameVertex_comp_iff f).1 htv with ⟨h, -⟩ | ⟨-, rfl | ⟨rtv, ltv⟩⟩
    · exact hj (e ▸ h)
    · exact f.lt_asymm (lt_of_compBtw e nsu h₁) (lt_of_compBtw e.symm (e ▸ nsu) h₂.rotate)
    · have ev : g.inner f u = g.inner f v := by
        refine strand_ext ?_ ?_
        · rw [hfu, e, g.inner_fst f t, g.inner_fst f v]
          exact (f.toWalkMap.over_of_isRev rtv).symm
        · rw [← e] at ltv
          omega
      exact f.lt_asymm (f.lt_rev _ _ _ _ rsu rtv (lt_of_compBtw e nsu h₁))
        (lt_of_compBtw ev nsu.symm h₂)
  · -- it has the inner strand of the third
    have etu : g.inner f t = g.inner f u := strand_ext (ft.trans hfu.symm) (by omega)
    have hlt₁ := lt_of_compBtw etu (etu ▸ nsu.symm) h₁.rotate
    rcases (g.sameVertex_comp_iff f).1 htv with ⟨h, -⟩ | ⟨-, rfl | ⟨rtv, ltv⟩⟩
    · have := (g.inner f s).2.isLt
      omega
    · exact f.lt_asymm hlt₁ (lt_of_compBtw etu.symm nsu.symm h₂)
    · have evs : g.inner f v = g.inner f s := by
        refine strand_ext ?_ ?_
        · rw [g.inner_fst f v, f.toWalkMap.over_of_isRev rtv, ← g.inner_fst f t, ft, H.τ_τ]
        · have hl : (g.word (g.inner f t).1).length = (g.word (g.inner f s).1).length := by
            rw [ft, g.toWalkMap.length_word_reverse]
          omega
      exact f.lt_asymm hlt₁ (f.lt_rev _ _ _ _ (f.toWalkMap.isRev_symm rtv) rsu
        (lt_of_compBtw evs (evs ▸ nsu) h₂.rotate))

/-! ### The composite -/

/-- **The composite of two fat maps.** -/
def comp (g : FatMap H K) (f : FatMap G H) : FatMap G K where
  toWalkMap := g.toWalkMap.comp f.toWalkMap
  word_ne_nil d h := by
    rw [WalkMap.comp_word, ← List.cons_head_tail (f.word_ne_nil d),
      g.toWalkMap.wordImage_cons] at h
    exact g.word_ne_nil _ (List.append_eq_nil_iff.1 h).1
  base_eq d := by
    simp only [WalkMap.comp_base, WalkMap.comp_word]
    conv_lhs => rw [f.base_eq, g.base_eq]
    refine Option.some_injective _ ?_
    rw [← List.head?_eq_some_head, ← List.head?_eq_some_head]
    conv_rhs => rw [← List.cons_head_tail (f.word_ne_nil d), g.toWalkMap.wordImage_cons,
      List.head?_append, List.head?_eq_some_head (g.word_ne_nil _), Option.some_or,
      ← List.head?_eq_some_head (g.word_ne_nil _)]
  lt := g.compLt f
  lt_over s t h := by
    rw [g.over_inner f, g.over_inner f]
    exact h.elim (g.lt_over _ _) fun h => congrArg _ h.1
  lt_irrefl s h := h.elim (g.lt_irrefl _) fun h => f.lt_irrefl _ h.2
  lt_trans s t u h₁ h₂ := by
    rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
    · exact Or.inl (g.lt_trans _ _ _ h₁ h₂)
    · exact Or.inl (e₂ ▸ h₁)
    · exact Or.inl (e₁ ▸ h₂)
    · exact Or.inr ⟨e₁.trans e₂, f.lt_trans _ _ _ h₁ h₂⟩
  lt_total s t ho hne := by
    rw [g.over_inner f, g.over_inner f] at ho
    by_cases e : g.inner f s = g.inner f t
    · have hne' : g.outer f s ≠ g.outer f t := fun e' => hne (g.split_ext f e' e)
      have ho' : (g.outer f s).over = (g.outer f t).over := by
        rw [← g.inner_fst f s, e, g.inner_fst]
      exact (f.lt_total _ _ ho' hne').imp (fun h => Or.inr ⟨e, h⟩) fun h => Or.inr ⟨e.symm, h⟩
    · exact (g.lt_total _ _ ho e).imp Or.inl Or.inl
  lt_rev s t s' t' hs ht h := by
    obtain ⟨as, bs⟩ := g.isRev_split f hs
    obtain ⟨at', bt⟩ := g.isRev_split f ht
    rcases h with h | ⟨e, h⟩
    · exact Or.inl (g.lt_rev _ _ _ _ bs bt h)
    · exact Or.inr ⟨g.toWalkMap.isRev_unique bt (e ▸ bs), f.lt_rev _ _ _ _ as at' h⟩
  ordered a b c ha hb hc h := by
    rw [g.val_eq_zero_iff f] at ha hb hc
    refine cycBtw_of_outer ha.2 hb.2 hc.2 (f.ordered _ _ _ ha.1 hb.1 hc.1 ?_)
    rwa [g.outer_fst, g.outer_fst, g.outer_fst]
  noncrossing _ _ _ _ := comp_noncrossing
  base_mem_marked d hd := g.base_mem_marked _ (f.base_mem_marked d hd)
  exists_marked_over k hk := by
    obtain ⟨e, he, hek⟩ := g.exists_marked_over k hk
    obtain ⟨d, hd, hde⟩ := f.exists_marked_over e he
    exact ⟨d, hd, (g.toWalkMap.sameVertex_base hde).trans hek⟩
  marked_injective d hd d' hd' h :=
    f.marked_injective d hd d' hd'
      (g.marked_injective _ (f.base_mem_marked d hd) _ (f.base_mem_marked d' hd') h)

/-- The image of a dart under the composite. -/
@[simp]
theorem comp_word (g : FatMap H K) (f : FatMap G H) (d : G.Dart) :
    (g.comp f).word d = (f.word d).flatMap g.word := rfl

/-- The image of a tail under the composite. -/
@[simp]
theorem comp_base (g : FatMap H K) (f : FatMap G H) (d : G.Dart) :
    (g.comp f).base d = g.base (f.base d) := rfl

/-- The order of the strands of the composite. -/
theorem comp_lt_iff {g : FatMap H K} {f : FatMap G H} (s t : g.CompStrand f) :
    (g.comp f).lt s t ↔ g.lt (g.inner f s) (g.inner f t) ∨
      (g.inner f s = g.inner f t ∧ f.lt (g.outer f s) (g.outer f t)) := Iff.rfl

/-! ### The strand at the start of the image of a strand -/

section Lift

variable (g : FatMap H K) (f : FatMap G H)

/-- The first strand of the composite in the image of a strand of the inner map. -/
def liftFirst (a : f.Strands) : (g.comp f).Strands :=
  (g.exists_of_split f a (g.first a.over) rfl).choose

/-- The outer strand of a first strand. -/
theorem outer_liftFirst (a : f.Strands) : g.outer f (g.liftFirst f a) = a :=
  (g.exists_of_split f a (g.first a.over) rfl).choose_spec.1

/-- The inner strand of a first strand. -/
theorem inner_liftFirst (a : f.Strands) : g.inner f (g.liftFirst f a) = g.first a.over :=
  (g.exists_of_split f a (g.first a.over) rfl).choose_spec.2

/-- A first strand is marked with its strand. -/
theorem isMarked_liftFirst (a : f.Strands) :
    Strand.IsMarked (g.liftFirst f a) ↔ a.IsMarked := by
  refine (g.isMarked_comp_iff f (g.liftFirst f a)).trans ?_
  rw [outer_liftFirst, inner_liftFirst]
  exact and_iff_left rfl

/-- First strands meet when their strands do. -/
theorem sameVertex_liftFirst_iff (a b : f.Strands) :
    Strand.SameVertex (g.liftFirst f a) (g.liftFirst f b) ↔ a.SameVertex b := by
  refine (g.sameVertex_comp_iff f).trans ?_
  rw [outer_liftFirst, outer_liftFirst, inner_liftFirst, inner_liftFirst]
  exact ⟨fun h => h.elim (·.2.2) fun h => absurd rfl h.1, fun h => Or.inl ⟨rfl, rfl, h⟩⟩

/-- The order of first strands. -/
theorem lt_liftFirst_iff (a b : f.Strands) :
    (g.comp f).lt (g.liftFirst f a) (g.liftFirst f b) ↔
      g.lt (g.first a.over) (g.first b.over) ∨ (a.over = b.over ∧ f.lt a b) := by
  refine (comp_lt_iff (g := g) (f := f) _ _).trans ?_
  rw [outer_liftFirst, outer_liftFirst, inner_liftFirst, inner_liftFirst,
    g.first_injective.eq_iff]

end Lift

/-- The identity fat map. -/
protected def id (G : FatGraph) : FatMap G G where
  toWalkMap := WalkMap.id G
  word_ne_nil _ := List.cons_ne_nil _ _
  base_eq _ := rfl
  lt _ _ := False
  lt_over _ _ h := h.elim
  lt_irrefl _ h := h
  lt_trans _ _ _ h := h.elim
  lt_total s t h hne := by
    refine absurd (strand_ext ?_ ?_) hne
    · simpa [Strand.over] using h
    · have h1 := s.2.isLt
      have h2 := t.2.isLt
      simp only [WalkMap.id_word, List.length_singleton] at h1 h2
      omega
  lt_rev _ _ _ _ _ _ h := h.elim
  ordered a b c _ _ _ h := Or.inl (by simpa [Strand.over] using h)
  noncrossing a b c d _ _ hab h := by
    have h1 := a.2.isLt
    have h2 := b.2.isLt
    simp only [WalkMap.id_word, List.length_singleton] at h1 h2
    refine absurd (Or.inl ⟨by omega, by omega, ?_⟩) hab
    rcases h with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h⟩
    · simpa [Strand.over] using h.1
    all_goals tauto
  base_mem_marked _ hd := hd
  exists_marked_over h hh := ⟨h, hh, SameVertex.refl G h⟩
  marked_injective _ _ _ _ h := h

/-- The image of a dart under the identity. -/
@[simp]
theorem id_word (G : FatGraph) (d : G.Dart) : (FatMap.id G).word d = [d] := rfl

/-- The image of a tail under the identity. -/
@[simp]
theorem id_base (G : FatGraph) (d : G.Dart) : (FatMap.id G).base d = d := rfl

/-- The identity is neutral on the left. -/
@[simp]
theorem id_comp (f : FatMap G H) : (FatMap.id H).comp f = f := by
  refine FatMap.ext rfl (funext fun d => List.flatMap_singleton' (f.word d))
    fun s t s' t' h₁ h₂ h₃ h₄ => ?_
  have key : ∀ (s : (FatMap.id H).CompStrand f) (s' : f.Strands), s.1 = s'.1 →
      (s.2 : ℕ) = s'.2 →
      (FatMap.id H).outer f s = s' ∧ (FatMap.id H).inner f s = (FatMap.id H).first s'.over := by
    intro s s' h₁ h₂
    refine (FatMap.id H).outer_inner_eq f rfl h₁ ?_
    simp [offset, WalkMap.wordImage, first, h₂, s'.2.isLt.le]
  obtain ⟨os, is⟩ := key s s' h₁ h₂
  obtain ⟨ot, it⟩ := key t t' h₃ h₄
  refine (comp_lt_iff _ _).trans ?_
  rw [os, ot, is, it]
  exact ⟨fun h => h.elim False.elim (·.2),
    fun h => Or.inr ⟨by rw [f.lt_over _ _ h], h⟩⟩

/-- The identity is neutral on the right. -/
@[simp]
theorem comp_id (g : FatMap G H) : g.comp (FatMap.id G) = g := by
  refine FatMap.ext rfl (funext fun d => by simp) fun s t s' t' h₁ h₂ h₃ h₄ => ?_
  have key : ∀ (s : g.CompStrand (FatMap.id G)) (s' : g.Strands), s.1 = s'.1 →
      (s.2 : ℕ) = s'.2 →
      g.outer (FatMap.id G) s = (FatMap.id G).first s'.1 ∧ g.inner (FatMap.id G) s = s' := by
    intro s s' h₁ h₂
    refine g.outer_inner_eq (FatMap.id G) ?_ h₁ ?_
    · simp [Strand.over, first]
    · simp [offset, WalkMap.wordImage, first, h₂]
  obtain ⟨os, is⟩ := key s s' h₁ h₂
  obtain ⟨ot, it⟩ := key t t' h₃ h₄
  refine (comp_lt_iff _ _).trans ?_
  rw [os, ot, is, it]
  exact ⟨fun h => h.elim id fun h => h.2.elim, Or.inl⟩

/-- The letters before a strand of a threefold composite. -/
theorem offset_comp (h : FatMap K L) (g : FatMap H K) (f : FatMap G H) {a : f.Strands}
    {b : g.Strands} (hb : b.1 = a.over) :
    h.offset (g.comp f) a.1 (g.offset f a.1 a.2 + b.2) =
      (h.comp g).offset f a.1 a.2 + h.offset g b.1 b.2 := by
  obtain ⟨d, i⟩ := a
  obtain ⟨e, j⟩ := b
  obtain rfl : e = Strand.over (word := f.word) ⟨d, i⟩ := hb
  have h1 : (f.word d).flatMap g.word = ((f.word d).take i).flatMap g.word ++
      (g.word (f.word d)[(i : ℕ)] ++ ((f.word d).drop (i + 1)).flatMap g.word) := by
    rw [← List.flatMap_cons, ← List.flatMap_append, ← List.drop_eq_getElem_cons i.isLt,
      List.take_append_drop]
  have hj : (j : ℕ) ≤ (g.word (f.word d)[(i : ℕ)]).length := j.isLt.le
  simp only [offset, WalkMap.wordImage, comp_word, h1, List.take_length_add_append,
    List.take_append_of_le_length hj, List.flatMap_append, List.length_append, Strand.over,
    Fin.getElem_fin]
  rw [List.flatMap_assoc]
  rfl

/-- **Composition is associative.** -/
theorem comp_assoc (h : FatMap K L) (g : FatMap H K) (f : FatMap G H) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  refine FatMap.ext rfl (funext fun d => ?_) fun s t s' t' h₁ h₂ h₃ h₄ => ?_
  · simp only [comp_word, List.flatMap_assoc]
    rfl
  have key : ∀ (s : (h.comp g).CompStrand f) (s' : h.CompStrand (g.comp f)), s.1 = s'.1 →
      (s.2 : ℕ) = s'.2 → ∃ q : g.CompStrand f,
        g.outer f q = (h.comp g).outer f s ∧
        g.inner f q = h.outer g ((h.comp g).inner f s) ∧
        h.outer (g.comp f) s' = q ∧
        h.inner (g.comp f) s' = h.inner g ((h.comp g).inner f s) := by
    intro s s' h₁ h₂
    have hc := (h.comp g).inner_fst f s
    have hb : (h.outer g ((h.comp g).inner f s)).1 = ((h.comp g).outer f s).over :=
      (h.outer_fst g _).trans hc
    obtain ⟨q, hq₁, hq₂⟩ := g.exists_of_split f _ _ hb
    refine ⟨q, hq₁, hq₂, h.outer_inner_eq (g.comp f) (b := h.inner g ((h.comp g).inner f s))
      ?_ ?_ ?_⟩
    · exact (h.inner_fst g _).trans
        ((congrArg Strand.over hq₂.symm).trans (g.over_inner f q).symm)
    · rw [← h₁, ← (h.comp g).outer_fst f s, ← hq₁]
      exact g.outer_fst f q
    · have e := offset_comp h g f hb
      have v₁ := (h.comp g).val_eq f s
      have v₂ := h.val_eq g ((h.comp g).inner f s)
      have v₃ := g.val_eq f q
      rw [hq₁, hq₂] at v₃
      have hq0 : q.1 = ((h.comp g).outer f s).1 := by rw [← hq₁, g.outer_fst]
      have e' : h.offset (g.comp f) q.1 (q.2 : ℕ) =
          h.offset (g.comp f) ((h.comp g).outer f s).1 (q.2 : ℕ) :=
        congrArg (h.offset (g.comp f) · (q.2 : ℕ)) hq0
      rw [← v₃] at e
      omega
  obtain ⟨q, q₁, q₂, os, is⟩ := key s s' h₁ h₂
  obtain ⟨r, r₁, r₂, ot, it⟩ := key t t' h₃ h₄
  have hinner : (h.comp g).inner f s = (h.comp g).inner f t ↔
      h.outer g ((h.comp g).inner f s) = h.outer g ((h.comp g).inner f t) ∧
        h.inner g ((h.comp g).inner f s) = h.inner g ((h.comp g).inner f t) :=
    ⟨fun e => by rw [e]; exact ⟨rfl, rfl⟩, fun e => h.split_ext g e.1 e.2⟩
  refine (comp_lt_iff (g := h.comp g) (f := f) s t).trans
    (Iff.trans ?_ (comp_lt_iff (g := h) (f := g.comp f) s' t').symm)
  have e₁ : (h.comp g).lt ((h.comp g).inner f s) ((h.comp g).inner f t) ↔ _ :=
    comp_lt_iff (g := h) (f := g) ((h.comp g).inner f s) ((h.comp g).inner f t)
  have e₂ : (g.comp f).lt q r ↔ _ := comp_lt_iff (g := g) (f := f) q r
  rw [os, ot, is, it, e₁, e₂, hinner, q₁, q₂, r₁, r₂]
  constructor
  · rintro ((a | ⟨b, c⟩) | ⟨⟨d, b⟩, e⟩)
    exacts [Or.inl a, Or.inr ⟨b, Or.inl c⟩, Or.inr ⟨b, Or.inr ⟨d, e⟩⟩]
  · rintro (a | ⟨b, c | ⟨d, e⟩⟩)
    exacts [Or.inl (Or.inl a), Or.inl (Or.inr ⟨b, c⟩), Or.inr ⟨⟨d, b⟩, e⟩]

/-- The iterates of a fat map. -/
def iter (g : FatMap G G) : ℕ → FatMap G G
  | 0 => FatMap.id G
  | k + 1 => g.comp (g.iter k)

/-- The zeroth iterate. -/
@[simp]
theorem iter_zero (g : FatMap G G) : g.iter 0 = FatMap.id G := rfl

/-- The next iterate. -/
theorem iter_succ (g : FatMap G G) (k : ℕ) : g.iter (k + 1) = g.comp (g.iter k) := rfl

/-- Iterates compose. -/
theorem iter_add (g : FatMap G G) (j k : ℕ) : g.iter (j + k) = (g.iter j).comp (g.iter k) := by
  induction j with
  | zero => rw [Nat.zero_add, iter_zero, id_comp]
  | succ j ih => rw [Nat.succ_add, iter_succ, iter_succ, ih, comp_assoc]

/-- The first iterate. -/
@[simp]
theorem iter_one (g : FatMap G G) : g.iter 1 = g := by
  rw [iter_succ, iter_zero, comp_id]

/-- The next iterate, from the other side. -/
theorem iter_succ' (g : FatMap G G) (k : ℕ) : g.iter (k + 1) = (g.iter k).comp g := by
  rw [iter_add, iter_one]

/-- Iterates of the two orders of a composite. -/
theorem iter_comm (p : FatMap G H) (h : FatMap H G) (k : ℕ) :
    p.comp ((h.comp p).iter k) = ((p.comp h).iter k).comp p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iter_succ, iter_succ, comp_assoc (p.comp h), ← ih, comp_assoc p h, comp_assoc h p]

/-- The lengths of the images under a composite. -/
theorem stretch_comp (g : FatMap H K) (f : FatMap G H) (w : K.Dart → ℝ) :
    (g.comp f).stretch w = f.stretch (g.stretch w) := by
  funext d
  simp only [stretch, comp_word, List.map_flatMap]
  induction f.word d with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih, stretch]

/-- The matrix of a composite is the product of the matrices, the inner map first. -/
theorem matrix_comp (g : FatMap H K) (f : FatMap G H) :
    (g.comp f).matrix = f.matrix * g.matrix := by
  classical
  ext d k
  simp only [Matrix.mul_apply, matrix, comp_word]
  induction f.word d with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.count_append, Nat.cast_add, ih]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring

open Classical in
/-- The matrix of an iterate is the power of the matrix. -/
theorem matrix_iter (g : FatMap G G) : ∀ k, (g.iter k).matrix = g.matrix ^ k
  | 0 => by
    ext d e
    simp [matrix, Matrix.one_apply, List.count_singleton]
  | k + 1 => by rw [iter_succ, matrix_comp, matrix_iter g k, pow_succ]

/-- The two orders of a composite bound each other's growth. -/
theorem growthLE_comp_comm {p : FatMap G H} {h : FatMap H G} {r : ℝ}
    (hr : (h.comp p).GrowthLE r) : (p.comp h).GrowthLE r := by
  obtain ⟨w, ⟨hpos, hτ⟩, hw⟩ := hr
  refine ⟨h.stretch w, ⟨fun d => ?_, fun d => ?_⟩, fun d => ?_⟩
  · exact List.sum_pos _ (fun x hx => by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx; exact hpos e)
      (by simpa using h.word_ne_nil d)
  · simp only [stretch, h.word_τ, revWalk, List.map_map, List.map_reverse, List.sum_reverse,
      Function.comp_def, hτ]
  · rw [stretch_comp]
    have hle : ∀ e, p.stretch (h.stretch w) e ≤ r * w e := fun e => by
      rw [← stretch_comp]
      exact hw e
    refine (List.sum_le_sum fun e _ => hle e).trans_eq ?_
    rw [List.sum_map_mul_left]
    rfl

/-- **The two orders of a composite have one growth.** -/
theorem growth_comm (p : FatMap G H) (h : FatMap H G) :
    (p.comp h).growth = (h.comp p).growth := by
  simp only [growth]
  exact congrArg sInf (Set.ext fun r => ⟨growthLE_comp_comm, growthLE_comp_comm⟩)

end FatMap

end FatGraph

end Surface

end
