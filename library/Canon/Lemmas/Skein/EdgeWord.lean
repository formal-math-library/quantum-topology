/-
The ends of a stated tangle over one boundary edge of a surface: their order, the word of their
states, and its replacement.
-/
import Canon.Lemmas.Skein.BigonRightEnds

/-!
# The states over a boundary edge of a stated tangle

Let `C` be a boundary edge of a surface `S`: a connected component of the boundary of `S`.  The
ends of a stated tangle of `S` over `C` have pairwise distinct heights, so their states form a
word, read upwards.  Replacing this word by another word of the same length gives a stated
tangle with the same bands; the stated tangles obtained in this way are the terms of the
coaction of `O_{q²}(SL(2))` on the stated skein module of `S` at the edge `C` (formula (37) of
Costantino and Lê).  This is the form for any surface and any boundary edge of the notions of
`Canon/Lemmas/Skein/BigonRightWord.lean`, which treats the right edge of the bigon.

The list `Skein.edgeEndList C a` of the ends over `C` of a tangle is the only list of these ends
in which the heights increase strictly.  So it can be computed from any correspondence of the
ends of two tangles that keeps the end segments: if the states of two tangles agree, the two
have the same word over `C` and the same relabelled states, whatever their bands are; and if the
states of the second are those of the first and two more consecutive ends over `C`, the list of
the second is that of the first with the two new ends inserted at one place.

## Main definitions

* `Skein.edgeEndList C a`: the ends of the arcs `a` over `C`, in increasing order of height.
* `Skein.edgeWord C a σ`: the word of the states `σ` of these ends.
* `Skein.relabelAt C a σ s`: the states `σ` with the states over `C` replaced by the word `s`.
* `Skein.StatedTangle.IsRelabelAt C T T' μ s`: the stated tangle `T` has the word `μ` over `C`,
  and `T'` is `T` with `μ` replaced by `s`.

## Main statements

* `Skein.mem_edgeEndList`, `Skein.pairwise_edgeEndList`, `Skein.eq_edgeEndList`: the list of the
  ends over `C` is the strictly increasing list of these ends.
* `Skein.edgeEndList_eq_map`, `Skein.exists_edgeEndList_eq_insert`: the list of a tangle whose
  ends are those of another tangle, and those of another tangle with two more ends.
* `Skein.relabelAt_edgeWord`, `Skein.relabelAt_map`, `Skein.relabelAt_insert`: the relabelled
  states, for the word itself, under a correspondence of the ends, and with two more ends.
* `Skein.edgeWord_eq_of_bandEnds_eq`, `Skein.bandEnds_relabelAt_eq_of_bandEnds_eq`: the word
  over `C` and the relabelled states depend only on the states.
* `Skein.StatedTangle.isRelabelAt_iff`: the relation `Skein.StatedTangle.IsRelabelAt` can be read
  in any parametrisation of the tangle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### Definitions -/

section Defs

variable {S : Type*}

/-- The ends over the subset `C` of the surface of the arcs `a`, listed in increasing order of
height.  The end `t = 0` of the arc `j` is `(j, false)` and its end `t = 1` is `(j, true)`. -/
def edgeEndList (C : Set S) {m : ℕ} (a : Fin m → ℝ × ℝ → S × ℝ) : List (Fin m × Bool) :=
  open Classical in
  ((List.finRange m ×ˢ [false, true]).filter fun e =>
      decide ((a e.1 (cond e.2 1 0, 0)).1 ∈ C)).mergeSort
    fun e e' => decide ((a e.1 (cond e.2 1 0, 0)).2 ≤ (a e'.1 (cond e'.2 1 0, 0)).2)

/-- The word of the states over `C`, read upwards: the states `σ` of the ends of the arcs `a`
over `C`, in increasing order of height. -/
def edgeWord (C : Set S) {m : ℕ} (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → ℤˣ) :
    List ℤˣ :=
  (edgeEndList C a).map fun e => σ e.1 e.2

/-- The states `σ` of the ends of the arcs `a` with the states of the ends over `C` replaced by
the word `s`, read upwards; an end for which `s` is too short gets the state `1`. -/
def relabelAt (C : Set S) {m : ℕ} (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → ℤˣ)
    (s : List ℤˣ) : Fin m → Bool → ℤˣ :=
  open Classical in
  fun j b => if (a j (cond b 1 0, 0)).1 ∈ C
    then s.getD ((edgeEndList C a).idxOf (j, b)) 1 else σ j b

/-- The end `e` of the arcs `a` lies over the subset `C` of the surface. -/
def IsEdgeEnd (C : Set S) {m : ℕ} (a : Fin m → ℝ × ℝ → S × ℝ) (e : Fin m × Bool) : Prop :=
  (a e.1 (endParam e.2, 0)).1 ∈ C

end Defs

/-- The stated tangle `T` of the surface `S` has the word `μ` of states over `C`, read upwards,
and `T'` is `T` with this word replaced by the word `s` of the same length: the two have the
same bands and the same states on the ends that are not over `C`. -/
def StatedTangle.IsRelabelAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (C : Set S) (T T' : StatedSurfaceTangle I S)
    (μ s : List ℤˣ) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → ℤˣ),
    IsTangleParam I (I.boundary S) c a ∧
    T.1 = (bandSystemSet c a, bandEnds a σ) ∧ μ = edgeWord C a σ ∧ s.length = μ.length ∧
    T'.1 = (bandSystemSet c a, bandEnds a (relabelAt C a σ s))

/-! ### The list of the ends over `C` -/

section List

variable {S : Type*} {C : Set S} {m : ℕ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The list of the ends over `C` consists of the ends over `C`. -/
theorem mem_edgeEndList {e : Fin m × Bool} : e ∈ edgeEndList C a ↔ IsEdgeEnd C a e := by
  classical
  obtain ⟨j, b⟩ := e
  unfold edgeEndList
  rw [List.mem_mergeSort, List.mem_filter, List.mem_product, decide_eq_true_eq]
  have hb : b ∈ [false, true] := by cases b <;> simp
  exact ⟨fun h => h.2, fun h => ⟨⟨List.mem_finRange j, hb⟩, h⟩⟩

/-- The list of the ends over `C` has no repetition. -/
theorem nodup_edgeEndList : (edgeEndList C a).Nodup := by
  unfold edgeEndList
  refine (List.mergeSort_perm _ _).nodup_iff.2 (List.Nodup.filter _ ?_)
  exact (List.nodup_finRange m).product (by decide)

/-- The relabelled state of an end over `C` is the letter of the word at the position of the
end in the list of the ends over `C`. -/
theorem relabelAt_of_isEdgeEnd (σ : Fin m → Bool → ℤˣ) (s : List ℤˣ) {e : Fin m × Bool}
    (he : IsEdgeEnd C a e) : relabelAt C a σ s e.1 e.2 = s.getD ((edgeEndList C a).idxOf e) 1 :=
  if_pos he

/-- The relabelled state of an end that is not over `C` is its state. -/
theorem relabelAt_of_not_isEdgeEnd (σ : Fin m → Bool → ℤˣ) (s : List ℤˣ) {e : Fin m × Bool}
    (he : ¬ IsEdgeEnd C a e) : relabelAt C a σ s e.1 e.2 = σ e.1 e.2 :=
  if_neg he

/-- Relabelling by the word over `C` itself changes no state. -/
theorem relabelAt_edgeWord (σ : Fin m → Bool → ℤˣ) : relabelAt C a σ (edgeWord C a σ) = σ := by
  funext j b
  by_cases he : IsEdgeEnd C a (j, b)
  · have hlt := List.idxOf_lt_length_of_mem (mem_edgeEndList.2 he)
    refine (relabelAt_of_isEdgeEnd σ _ he).trans ?_
    unfold edgeWord
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
      List.getElem_idxOf hlt]
    rfl
  · exact relabelAt_of_not_isEdgeEnd σ _ he

/-- The word over `C` after a replacement is the new word. -/
theorem edgeWord_relabelAt (σ : Fin m → Bool → ℤˣ) {s : List ℤˣ}
    (hs : s.length = (edgeEndList C a).length) : edgeWord C a (relabelAt C a σ s) = s := by
  unfold edgeWord
  refine List.ext_getElem (by rw [List.length_map, hs]) fun i h₁ h₂ => ?_
  rw [List.getElem_map]
  have hi : i < (edgeEndList C a).length := by rwa [List.length_map] at h₁
  rw [relabelAt_of_isEdgeEnd σ s (mem_edgeEndList.1 (List.getElem_mem hi)),
    nodup_edgeEndList.idxOf_getElem i hi, List.getD_eq_getElem _ _ h₂]

/-- Replacing the word over `C` twice is replacing it once, by the second word. -/
theorem relabelAt_relabelAt (σ : Fin m → Bool → ℤˣ) (s s' : List ℤˣ) :
    relabelAt C a (relabelAt C a σ s) s' = relabelAt C a σ s' := by
  classical
  funext j b
  unfold relabelAt
  split_ifs <;> rfl

end List

section Param

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {C : Set S} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- The points under two ends over a boundary edge `C` lie in one component of the boundary. -/
theorem IsEdgeEnd.connectedComponentIn_eq
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    {e : Fin m × Bool} {e' : Fin m' × Bool} (he : IsEdgeEnd C a e) (he' : IsEdgeEnd C a' e') :
    connectedComponentIn (I.boundary S) (a e.1 (endParam e.2, 0)).1 =
      connectedComponentIn (I.boundary S) (a' e'.1 (endParam e'.2, 0)).1 :=
  (hC _ he).2.trans (hC _ he').2.symm

/-- **The heights increase strictly along the list of the ends over a boundary edge.** -/
theorem pairwise_edgeEndList
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (h : IsTangleParam I (I.boundary S) c a) :
    (edgeEndList C a).Pairwise fun e e' => endHeight a e < endHeight a e' := by
  have hle : (edgeEndList C a).Pairwise fun e e' => endHeight a e ≤ endHeight a e' := by
    unfold edgeEndList
    refine (List.pairwise_mergeSort ?_ ?_ _).imp ?_
    · intro x y z hxy hyz
      simp only [decide_eq_true_eq] at hxy hyz ⊢
      exact hxy.trans hyz
    · intro x y
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
    · intro x y hxy
      exact of_decide_eq_true hxy
  refine (hle.and nodup_edgeEndList).imp_of_mem ?_
  rintro e e' he he' ⟨hle, hne⟩
  exact lt_of_le_of_ne hle (h.snd_ne_snd_of_connectedComponentIn_eq hne
    ((mem_edgeEndList.1 he).connectedComponentIn_eq hC (mem_edgeEndList.1 he')) (endMid_mem a e)
    (endMid_mem a e'))

/-- **The list of the ends over a boundary edge is determined by its two properties**: a list
of the ends over `C` along which the heights increase strictly is this list. -/
theorem eq_edgeEndList
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (h : IsTangleParam I (I.boundary S) c a) {l : List (Fin m × Bool)}
    (hmem : ∀ e, e ∈ l ↔ IsEdgeEnd C a e)
    (hl : l.Pairwise fun e e' => endHeight a e < endHeight a e') : l = edgeEndList C a := by
  have : Std.Irrefl fun e e' : Fin m × Bool => endHeight a e < endHeight a e' :=
    ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm fun e e' : Fin m × Bool => endHeight a e < endHeight a e' :=
    ⟨fun _ _ h1 h2 => absurd h2 (lt_asymm h1)⟩
  exact hl.eq_of_mem_iff (pairwise_edgeEndList hC h) fun e =>
    (hmem e).trans mem_edgeEndList.symm

/-! ### Ends with the same end segments -/

/-- Two ends with the same end segment lie over `C` together. -/
theorem isEdgeEnd_iff_of_endSegment_eq (h' : IsTangleParam I (I.boundary S) c' a')
    {e : Fin m × Bool} {e' : Fin m' × Bool} (he : endSegment a' e' = endSegment a e) :
    IsEdgeEnd C a' e' ↔ IsEdgeEnd C a e := by
  unfold IsEdgeEnd
  rw [← h'.fst_eq_of_mem_endSegment (he ▸ endMid_mem a e)]

/-- The heights of the middle points of two ends over a boundary edge are in the same order for
two parametrisations with the same end segments. -/
theorem endHeight_lt_iff_of_isEdgeEnd
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (h : IsTangleParam I (I.boundary S) c a) (h' : IsTangleParam I (I.boundary S) c' a')
    {e₁ e₂ : Fin m × Bool} {e₁' e₂' : Fin m' × Bool}
    (he₁ : endSegment a' e₁' = endSegment a e₁) (he₂ : endSegment a' e₂' = endSegment a e₂)
    (hr₁ : IsEdgeEnd C a e₁) (hr₂ : IsEdgeEnd C a e₂) :
    endHeight a' e₁' < endHeight a' e₂' ↔ endHeight a e₁ < endHeight a e₂ := by
  have hm₁ : a e₁.1 (endParam e₁.2, 0) ∈ endSegment a' e₁' := he₁ ▸ endMid_mem a e₁
  have hm₂ : a e₂.1 (endParam e₂.2, 0) ∈ endSegment a' e₂' := he₂ ▸ endMid_mem a e₂
  by_cases hee : e₁' = e₂'
  · subst hee
    obtain rfl : e₁ = e₂ :=
      h.eq_of_mem_endSegment (endMid_mem a e₁) ((he₁.symm.trans he₂) ▸ endMid_mem a e₁)
    simp
  · exact (h'.snd_lt_snd_iff_of_connectedComponentIn_eq hee
      (((isEdgeEnd_iff_of_endSegment_eq h' he₁).2 hr₁).connectedComponentIn_eq hC
        ((isEdgeEnd_iff_of_endSegment_eq h' he₂).2 hr₂)) hm₁ hm₂).symm

/-- **The ends over a boundary edge of a tangle with the ends of another tangle.**  If a map
`g` of the ends keeps the end segments and every end of the second tangle over `C` is in its
range, then the list of the ends over `C` of the second tangle is the image of the list of the
first. -/
theorem edgeEndList_eq_map
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (h : IsTangleParam I (I.boundary S) c a) (h' : IsTangleParam I (I.boundary S) c' a')
    {g : Fin m × Bool → Fin m' × Bool} (hg : ∀ e, endSegment a' (g e) = endSegment a e)
    (hsurj : ∀ e', IsEdgeEnd C a' e' → ∃ e, g e = e') :
    edgeEndList C a' = (edgeEndList C a).map g := by
  symm
  refine eq_edgeEndList hC h' (fun e' => ?_) ?_
  · rw [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (isEdgeEnd_iff_of_endSegment_eq h' (hg e)).2 (mem_edgeEndList.1 he)
    · intro he'
      obtain ⟨e, rfl⟩ := hsurj e' he'
      exact ⟨e, mem_edgeEndList.2 ((isEdgeEnd_iff_of_endSegment_eq h' (hg e)).1 he'), rfl⟩
  · rw [List.pairwise_map]
    refine (pairwise_edgeEndList hC h).imp_of_mem fun {e₁ e₂} h1 h2 hlt => ?_
    exact (endHeight_lt_iff_of_isEdgeEnd hC h h' (hg e₁) (hg e₂) (mem_edgeEndList.1 h1)
      (mem_edgeEndList.1 h2)).2 hlt

/-- **The ends over a boundary edge of a tangle with two more ends.**  Let a map `g` of the ends
keep the end segments, and let the ends of the second tangle over `C` be those in the range of
`g` and two more, `v` below `u`, with no end of the first tangle between them.  Then the list of
the ends over `C` of the second tangle is the image of the list of the first with `v`, `u`
inserted at one place. -/
theorem exists_edgeEndList_eq_insert
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (h : IsTangleParam I (I.boundary S) c a) (h' : IsTangleParam I (I.boundary S) c' a')
    {g : Fin m × Bool → Fin m' × Bool} (hg : ∀ e, endSegment a' (g e) = endSegment a e)
    {v u : Fin m' × Bool} (hv : IsEdgeEnd C a' v) (hu : IsEdgeEnd C a' u)
    (hcov : ∀ e', IsEdgeEnd C a' e' → e' = v ∨ e' = u ∨ ∃ e, g e = e')
    (hvu : endHeight a' v < endHeight a' u)
    (hno : ∀ e, IsEdgeEnd C a e →
      endHeight a' (g e) < endHeight a' v ∨ endHeight a' u < endHeight a' (g e)) :
    ∃ k ≤ (edgeEndList C a).length, edgeEndList C a' =
      ((edgeEndList C a).take k).map g ++ v :: u :: ((edgeEndList C a).drop k).map g := by
  classical
  have hlt : ∀ e₁ ∈ edgeEndList C a, ∀ e₂ ∈ edgeEndList C a,
      (endHeight a' (g e₁) < endHeight a' (g e₂) ↔ endHeight a e₁ < endHeight a e₂) :=
    fun e₁ h1 e₂ h2 => endHeight_lt_iff_of_isEdgeEnd hC h h' (hg e₁) (hg e₂)
      (mem_edgeEndList.1 h1) (mem_edgeEndList.1 h2)
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, L₁ = (edgeEndList C a).filter fun e =>
      decide (endHeight a' (g e) < endHeight a' v) := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L₂, L₂ = (edgeEndList C a).filter fun e =>
      !decide (endHeight a' (g e) < endHeight a' v) := ⟨_, rfl⟩
  have hm₁ : ∀ x ∈ L₁, x ∈ edgeEndList C a ∧ endHeight a' (g x) < endHeight a' v := by
    intro x hx
    rw [hL₁, List.mem_filter] at hx
    exact ⟨hx.1, of_decide_eq_true hx.2⟩
  have hm₂ : ∀ y ∈ L₂, y ∈ edgeEndList C a ∧ endHeight a' u < endHeight a' (g y) := by
    intro y hy
    rw [hL₂, List.mem_filter] at hy
    exact ⟨hy.1, (hno y (mem_edgeEndList.1 hy.1)).resolve_left (by simpa using hy.2)⟩
  have hp₁ : L₁.Pairwise fun e e' => endHeight a e < endHeight a e' :=
    hL₁ ▸ (pairwise_edgeEndList hC h).sublist List.filter_sublist
  have hp₂ : L₂.Pairwise fun e e' => endHeight a e < endHeight a e' :=
    hL₂ ▸ (pairwise_edgeEndList hC h).sublist List.filter_sublist
  have hsplit : L₁ ++ L₂ = edgeEndList C a := by
    refine eq_edgeEndList hC h (fun e => ?_)
      (List.pairwise_append.2 ⟨hp₁, hp₂, fun x hx y hy => ?_⟩)
    · rw [List.mem_append, hL₁, hL₂, List.mem_filter, List.mem_filter, ← mem_edgeEndList]
      constructor
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> exact h1
      · intro he
        by_cases hp : endHeight a' (g e) < endHeight a' v
        · exact Or.inl ⟨he, decide_eq_true hp⟩
        · exact Or.inr ⟨he, by simpa using hp⟩
    · exact (hlt x (hm₁ x hx).1 y (hm₂ y hy).1).1
        ((hm₁ x hx).2.trans (hvu.trans (hm₂ y hy).2))
  refine ⟨L₁.length, ?_, ?_⟩
  · rw [← hsplit, List.length_append]
    exact Nat.le_add_right _ _
  rw [← hsplit, List.take_left' rfl, List.drop_left' rfl]
  symm
  refine eq_edgeEndList hC h' (fun e' => ?_) ?_
  · simp only [List.mem_append, List.mem_map, List.mem_cons]
    constructor
    · rintro (⟨e, he, rfl⟩ | rfl | rfl | ⟨e, he, rfl⟩)
      · exact (isEdgeEnd_iff_of_endSegment_eq h' (hg e)).2 (mem_edgeEndList.1 (hm₁ e he).1)
      · exact hv
      · exact hu
      · exact (isEdgeEnd_iff_of_endSegment_eq h' (hg e)).2 (mem_edgeEndList.1 (hm₂ e he).1)
    · intro he'
      rcases hcov e' he' with rfl | rfl | ⟨e, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · have he : e ∈ L₁ ++ L₂ :=
          hsplit ▸ mem_edgeEndList.2 ((isEdgeEnd_iff_of_endSegment_eq h' (hg e)).1 he')
        rcases List.mem_append.1 he with he | he
        · exact Or.inl ⟨e, he, rfl⟩
        · exact Or.inr (Or.inr (Or.inr ⟨e, he, rfl⟩))
  · refine List.pairwise_append.2 ⟨List.pairwise_map.2 ?_, List.pairwise_cons.2
      ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_map.2 ?_⟩⟩, ?_⟩
    · exact hp₁.imp_of_mem fun {e₁ e₂} h1 h2 hl => (hlt e₁ (hm₁ e₁ h1).1 e₂ (hm₁ e₂ h2).1).2 hl
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hvu
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
        exact hvu.trans (hm₂ e he).2
    · intro e' he'
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
      exact (hm₂ e he).2
    · exact hp₂.imp_of_mem fun {e₁ e₂} h1 h2 hl => (hlt e₁ (hm₂ e₁ h1).1 e₂ (hm₂ e₂ h2).1).2 hl
    · intro x hx y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (hm₁ e he).2
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (hm₁ e he).2.trans hvu
      · obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 hy
        exact (hm₁ e he).2.trans (hvu.trans (hm₂ e₂ he₂).2)

/-! ### The relabelled states under a correspondence of the ends -/

/-- The relabelled states of a tangle with the ends of another tangle: if a map `g` of the ends
keeps the end segments and the states, and carries the list of the ends over `C` of the first
tangle to that of the second, then it keeps the relabelled states. -/
theorem relabelAt_map (h' : IsTangleParam I (I.boundary S) c' a')
    {g : Fin m × Bool → Fin m' × Bool} (hg : ∀ e, endSegment a' (g e) = endSegment a e)
    (hinj : Function.Injective g) (hL : edgeEndList C a' = (edgeEndList C a).map g)
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ}
    (hσ : ∀ e, σ' (g e).1 (g e).2 = σ e.1 e.2) (s : List ℤˣ) (e : Fin m × Bool) :
    relabelAt C a' σ' s (g e).1 (g e).2 = relabelAt C a σ s e.1 e.2 := by
  have hr := isEdgeEnd_iff_of_endSegment_eq (C := C) h' (hg e)
  by_cases he : IsEdgeEnd C a e
  · rw [relabelAt_of_isEdgeEnd σ' s (hr.2 he), relabelAt_of_isEdgeEnd σ s he, hL,
      idxOf_map_of_injective hinj]
  · rw [relabelAt_of_not_isEdgeEnd σ' s (mt hr.1 he), relabelAt_of_not_isEdgeEnd σ s he,
      hσ]

/-- **The relabelled states of a tangle with two more ends over `C`.**  Let a map `g` of the
ends keep the end segments and the states, and let the list of the ends over `C` of the second
tangle be the image of the list of the first with two ends `v`, `u` inserted at the place `k`.
Then relabelling the second tangle by the word `s` with two letters `b'`, `b` inserted at the
place `k` gives the relabelled states of the first tangle on the ends in the range of `g`, the
state `b'` on `v` and the state `b` on `u`. -/
theorem relabelAt_insert (h' : IsTangleParam I (I.boundary S) c' a')
    {g : Fin m × Bool → Fin m' × Bool} (hg : ∀ e, endSegment a' (g e) = endSegment a e)
    (hinj : Function.Injective g) {v u : Fin m' × Bool} (hv : ∀ e, g e ≠ v) (hu : ∀ e, g e ≠ u)
    (hvu : v ≠ u) {k : ℕ} (hk : k ≤ (edgeEndList C a).length)
    (hL : edgeEndList C a' =
      ((edgeEndList C a).take k).map g ++ v :: u :: ((edgeEndList C a).drop k).map g)
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ}
    (hσ : ∀ e, σ' (g e).1 (g e).2 = σ e.1 e.2) {s : List ℤˣ} (hs : k ≤ s.length) (b b' : ℤˣ) :
    (∀ e, relabelAt C a' σ' (s.take k ++ b' :: b :: s.drop k) (g e).1 (g e).2 =
        relabelAt C a σ s e.1 e.2) ∧
      relabelAt C a' σ' (s.take k ++ b' :: b :: s.drop k) v.1 v.2 = b' ∧
      relabelAt C a' σ' (s.take k ++ b' :: b :: s.drop k) u.1 u.2 = b := by
  obtain ⟨h1, h2, h3⟩ :=
    getD_idxOf_insert hinj hv hu hvu (1 : ℤˣ) b b' k (edgeEndList C a) s hk hs
  have hmv : IsEdgeEnd C a' v := mem_edgeEndList.1 (by rw [hL]; simp)
  have hmu : IsEdgeEnd C a' u := mem_edgeEndList.1 (by rw [hL]; simp)
  refine ⟨fun e => ?_, ?_, ?_⟩
  · have hr := isEdgeEnd_iff_of_endSegment_eq (C := C) h' (hg e)
    by_cases he : IsEdgeEnd C a e
    · rw [relabelAt_of_isEdgeEnd σ' _ (hr.2 he), relabelAt_of_isEdgeEnd σ s he, hL]
      exact h1 e
    · rw [relabelAt_of_not_isEdgeEnd σ' _ (mt hr.1 he),
        relabelAt_of_not_isEdgeEnd σ s he, hσ]
  · rw [relabelAt_of_isEdgeEnd σ' _ hmv, hL]
    exact h2
  · rw [relabelAt_of_isEdgeEnd σ' _ hmu, hL]
    exact h3

/-! ### The word over a boundary edge and the relabelled states depend only on the states -/

variable [T2Space S]

/-- **The word over a boundary edge depends only on the states**, not on the bands nor on their
parametrisation. -/
theorem edgeWord_eq_of_bandEnds_eq
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (h : IsTangleParam I (I.boundary S) c a) (h' : IsTangleParam I (I.boundary S) c' a')
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ}
    (hσ : bandEnds a σ = bandEnds a' σ') : edgeWord C a' σ' = edgeWord C a σ := by
  obtain ⟨g, hg, hτ⟩ := h.exists_equiv_of_bandEnds_eq h' hσ
  unfold edgeWord
  rw [edgeEndList_eq_map hC h h' hg fun e' _ => g.surjective e', List.map_map]
  exact List.map_congr_left fun e _ => hτ e

/-- **The relabelled states depend only on the states**, not on the bands nor on their
parametrisation. -/
theorem bandEnds_relabelAt_eq_of_bandEnds_eq
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (h : IsTangleParam I (I.boundary S) c a) (h' : IsTangleParam I (I.boundary S) c' a')
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ}
    (hσ : bandEnds a σ = bandEnds a' σ') (s : List ℤˣ) :
    bandEnds a' (relabelAt C a' σ' s) = bandEnds a (relabelAt C a σ s) := by
  obtain ⟨g, hg, hτ⟩ := h.exists_equiv_of_bandEnds_eq h' hσ
  exact bandEnds_eq_of_equiv g hg (relabelAt_map h' hg g.injective
    (edgeEndList_eq_map hC h h' hg fun e' _ => g.surjective e') hτ s)

/-- **Relabelling in terms of any parametrisation.**  For every parametrisation of the stated
tangle `T` of the surface, with the states `σ`: the tangle `T` has the word `μ` over the
boundary edge `C` and `T'` is `T` with `μ` replaced by `s` exactly when `μ` is the word of `σ`,
the word `s` has the length of `μ` and `T'` consists of the same bands with the states `σ`
relabelled by `s`. -/
theorem StatedTangle.isRelabelAt_iff [IsManifold I ∞ S]
    (hC : ∀ x ∈ C, x ∈ I.boundary S ∧ connectedComponentIn (I.boundary S) x = C)
    (h : IsTangleParam I (I.boundary S) c a) {σ : Fin m → Bool → ℤˣ}
    {T T' : StatedSurfaceTangle I S} (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    {μ s : List ℤˣ} :
    StatedTangle.IsRelabelAt C T T' μ s ↔ μ = edgeWord C a σ ∧ s.length = μ.length ∧
      T'.1 = (bandSystemSet c a, bandEnds a (relabelAt C a σ s)) := by
  constructor
  · rintro ⟨n₂, m₂, c₂, a₂, σ₂, h₂, hT₂, rfl, hs, hT'⟩
    have hB : bandSystemSet c₂ a₂ = bandSystemSet c a := congrArg Prod.fst (hT₂.symm.trans hT)
    have hσ : bandEnds a σ = bandEnds a₂ σ₂ := congrArg Prod.snd (hT.symm.trans hT₂)
    refine ⟨edgeWord_eq_of_bandEnds_eq hC h h₂ hσ, hs, ?_⟩
    rw [hT', hB, bandEnds_relabelAt_eq_of_bandEnds_eq hC h h₂ hσ]
  · rintro ⟨rfl, hs, hT'⟩
    exact ⟨n, m, c, a, σ, h, hT, rfl, hs, hT'⟩

end Param

end Skein
