import Canon.WKnot.FiniteType
import Canon.Lemmas.WKnot.GaussDiagram
import Canon.Lemmas.WKnot.ArrowSpace
import Canon.Lemmas.WKnot.Juxtaposition
import Canon.Lemmas.WKnot.Expansion

/-!
# The expansion of long w-knots is universal

* The Vassiliev filtration of the formal span of long w-knots, through resolutions of signed
  words (`WKnot.resW`).
* The inverse of the symbol map: arrow diagrams with `m` arrows go to the quotient of two
  consecutive steps of the filtration, compatibly with the TC, RI and 6T relations
  (`WKnot.exists_symbol_section`).
* `WKnot.expansionMap` is an expansion (`WKnot.isExpansion_expansionMap`), the symbol map is
  bijective (`WKnot.grSymbolMap`), and every weight system integrates
  (`WKnot.exists_invariant_of_weightSystem`).
-/

section

/-
The Vassiliev filtration of long w-knots through resolutions of signed words.
-/

/-!
## The Vassiliev filtration through resolutions of signed words

The step `m` of the Vassiliev filtration of the formal span of long w-knots is spanned by the
resolutions of the singular diagrams with at least `m` semi-virtual crossings.  Here these
resolutions are handled through `resW x M`, the resolution of a valid signed word `x` over any
type of arrow names in which the arrows of the finite set `M` are semi-virtual.

### Main results

* `WKnot.SingularDiagram.resolution_eq_resW`: the resolution of a singular diagram is the
  resolution of its word.
* `WKnot.resW_mem_vassilievFiltration`: the resolution of a valid word with `M.card`
  semi-virtual arrows lies in the step `M.card` of the filtration.
* `WKnot.resW_sub_resW_deleteArrow_mem`: a real arrow may be removed modulo the next step.
* `WKnot.resW_sub_resW_flip_mem`: the sign of a semi-virtual arrow may be changed modulo the
  next step.  The proof doubles the arrow by a parallel arrow of the opposite sign
  (`WKnot.doubleArrow`) and removes the pair by a second Reidemeister move.
* `WKnot.resW_sub_resW_positive_mem`: modulo the next step, the resolution of a word whose
  arrows have distinct names is the resolution of the word of its semi-virtual arrows, all made
  positive.
-/

namespace WKnot

section Double

open List

variable {ι : Type*} [DecidableEq ι]

/-- Put a parallel copy `a'` next to the arrow `a` of a word: a new tail right after the tail of
`a` and a new head right after the head of `a`. -/
def doubleArrow (a a' : ι) (w : List (ι ⊕ ι)) : List (ι ⊕ ι) :=
  w.flatMap fun l =>
    if l = Sum.inl a then [Sum.inl a, Sum.inl a']
    else if l = Sum.inr a then [Sum.inr a, Sum.inr a'] else [l]

/-- The tails of a word with a doubled arrow. -/
theorem tails_doubleArrow (a a' : ι) (w : List (ι ⊕ ι)) :
    tails (doubleArrow a a' w) = (tails w).flatMap fun b => if b = a then [a, a'] else [b] := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have e : doubleArrow a a' (l :: w) =
        (if l = Sum.inl a then [Sum.inl a, Sum.inl a']
          else if l = Sum.inr a then [Sum.inr a, Sum.inr a'] else [l]) ++ doubleArrow a a' w :=
      flatMap_cons
    rw [e, tails_append, ih]
    cases l with
    | inl b =>
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb]
    | inr b =>
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb]

/-- The heads of a word with a doubled arrow. -/
theorem heads_doubleArrow (a a' : ι) (w : List (ι ⊕ ι)) :
    heads (doubleArrow a a' w) = (heads w).flatMap fun b => if b = a then [a, a'] else [b] := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have e : doubleArrow a a' (l :: w) =
        (if l = Sum.inl a then [Sum.inl a, Sum.inl a']
          else if l = Sum.inr a then [Sum.inr a, Sum.inr a'] else [l]) ++ doubleArrow a a' w :=
      flatMap_cons
    rw [e, heads_append, ih]
    cases l with
    | inl b =>
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb]
    | inr b =>
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb]

/-- Doubling an arrow by an arrow that does not occur keeps a word valid. -/
theorem Valid.doubleArrow {w : List (ι ⊕ ι)} (h : Valid w) {a a' : ι} (ha' : a' ∉ tails w) :
    Valid (doubleArrow a a' w) := by
  refine ⟨?_, ?_⟩
  · rw [tails_doubleArrow, nodup_flatMap]
    refine ⟨fun b hb => ?_, h.1.imp_of_mem fun {b c} hb hc hbc => ?_⟩
    · by_cases e : b = a
      · subst e
        have : b ≠ a' := fun e => ha' (e ▸ hb)
        simp [this]
      · simp [e]
    · intro z hzb hzc
      have key : ∀ d ∈ tails w, z ∈ (if d = a then [a, a'] else [d]) → z = d ∨ z = a' := by
        intro d _ hz
        by_cases e : d = a
        · subst e; simpa using hz
        · left; simpa [e] using hz
      rcases key b hb hzb with rfl | rfl
      · rcases key c hc hzc with rfl | rfl
        · exact hbc rfl
        · exact ha' hb
      · rcases key c hc hzc with rfl | e
        · exact ha' hc
        · by_cases eb : b = a
          · by_cases ec : c = a
            · exact hbc (eb.trans ec.symm)
            · simp only [ec, if_false, mem_singleton] at hzc
              exact ha' (hzc ▸ hc)
          · simp only [eb, if_false, mem_singleton] at hzb
            exact ha' (hzb ▸ hb)
  · rw [tails_doubleArrow, heads_doubleArrow]
    exact h.2.flatMap_right _

/-- The letters of a word stay when an arrow is doubled. -/
theorem mem_doubleArrow_of_mem {a a' : ι} {w : List (ι ⊕ ι)} {l : ι ⊕ ι} (h : l ∈ w) :
    l ∈ doubleArrow a a' w := by
  refine mem_flatMap.2 ⟨l, h, ?_⟩
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp

/-- The tail of the new arrow stands right after the tail of the doubled arrow. -/
theorem pair_infix_doubleArrow_inl {a a' : ι} {w : List (ι ⊕ ι)} (h : Sum.inl a ∈ w) :
    [Sum.inl a, Sum.inl a'] <:+: doubleArrow a a' w := by
  obtain ⟨u, v, rfl⟩ := append_of_mem h
  unfold doubleArrow
  rw [flatMap_append, flatMap_cons, if_pos rfl]
  exact pair_infix_iff.2 ⟨_, _, rfl⟩

/-- The head of the new arrow stands right after the head of the doubled arrow. -/
theorem pair_infix_doubleArrow_inr {a a' : ι} {w : List (ι ⊕ ι)} (h : Sum.inr a ∈ w) :
    [Sum.inr a, Sum.inr a'] <:+: doubleArrow a a' w := by
  obtain ⟨u, v, rfl⟩ := append_of_mem h
  unfold doubleArrow
  rw [flatMap_append, flatMap_cons, if_neg (by simp), if_pos rfl]
  exact pair_infix_iff.2 ⟨_, _, rfl⟩

/-- Deleting the new arrow of a doubled arrow gives the word back. -/
theorem deleteArrow_doubleArrow_right {a a' : ι} {w : List (ι ⊕ ι)} (ha' : a' ∉ arrows w) :
    deleteArrow a' (doubleArrow a a' w) = w := by
  unfold deleteArrow doubleArrow
  rw [filter_flatMap]
  conv_rhs => rw [← flatMap_singleton' w]
  refine flatMap_congr fun l hl => ?_
  have hl' : arrowOf l ≠ a' := fun e => ha' (e ▸ arrowOf_mem_arrows hl)
  split_ifs with h1 h2
  · subst h1
    have : a ≠ a' := hl'
    simp [this]
  · subst h2
    have : a ≠ a' := hl'
    simp [this]
  · simp [hl']

/-- Deleting the doubled arrow leaves the word in which it is replaced by the new arrow. -/
theorem deleteArrow_doubleArrow_left {a a' : ι} {w : List (ι ⊕ ι)} (ha' : a' ∉ arrows w) :
    deleteArrow a (doubleArrow a a' w) =
      w.map (Sum.map (fun b => if b = a then a' else b) fun b => if b = a then a' else b) := by
  unfold deleteArrow doubleArrow
  rw [filter_flatMap, map_eq_flatMap]
  refine flatMap_congr fun l hl => ?_
  have hl' : arrowOf l ≠ a' := fun e => ha' (e ▸ arrowOf_mem_arrows hl)
  split_ifs with h1 h2
  · subst h1
    have : a ≠ a' := hl'
    simp [this.symm]
  · subst h2
    have : a ≠ a' := hl'
    simp [this.symm]
  · cases l with
    | inl b =>
      have hb : b ≠ a := fun e => h1 (e ▸ rfl)
      simp [hb]
    | inr b =>
      have hb : b ≠ a := fun e => h2 (e ▸ rfl)
      simp [hb]

/-- Deleting two arrows in either order gives the same word. -/
theorem deleteArrow_comm (a b : ι) (w : List (ι ⊕ ι)) :
    deleteArrow a (deleteArrow b w) = deleteArrow b (deleteArrow a w) :=
  filter_comm _ _ w

end Double

section Filtration

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The resolution of a singular diagram is the resolution of its word. -/
theorem SingularDiagram.resolution_eq_resW (K : SingularDiagram) :
    K.resolution = resW K.diagram.word (K.diagram.arrowSet K.semivirtual) :=
  (K.diagram.resW_arrowSet K.subset).symm

/-- A set of crossings of a diagram has as many arrows as elements. -/
theorem LongGaussDiagram.card_arrowSet (G : LongGaussDiagram) {M : Finset ℕ}
    (hM : M ⊆ range G.crossings) : (G.arrowSet M).card = M.card := by
  rw [G.arrowSet_eq_image hM, card_image_of_injective _ G.arrowAt_injective]

/-- (V1) The resolution of a valid signed word with `M.card` semi-virtual arrows lies in the
step `M.card` of the Vassiliev filtration. -/
theorem resW_mem_vassilievFiltration {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x)
    {M : Finset (ι × ℤˣ)} (hM : ∀ a ∈ M, a ∈ tails x) :
    resW x M ∈ vassilievFiltration M.card := by
  obtain ⟨hsub, hcard, he⟩ := resW_eq_sum hv hM
  refine Submodule.subset_span ⟨⟨LongGaussDiagram.ofWord x, _, hsub⟩, ?_, ?_⟩
  · exact hcard.ge
  · exact he

/-- (P1) A real arrow may be removed modulo the next step of the filtration. -/
theorem resW_sub_resW_deleteArrow_mem {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x)
    {M : Finset (ι × ℤˣ)} (hM : ∀ b ∈ M, b ∈ tails x) {a : ι × ℤˣ} (ha : a ∈ tails x)
    (haM : a ∉ M) :
    resW x M - resW (deleteArrow a x) M ∈ vassilievFiltration (M.card + 1) := by
  have h1 : resW x (insert a M) ∈ vassilievFiltration (insert a M).card :=
    resW_mem_vassilievFiltration hv fun b hb => by
      rcases mem_insert.1 hb with rfl | hb
      · exact ha
      · exact hM b hb
  rw [card_insert_of_notMem haM, resW_insert haM] at h1
  have h2 := Submodule.smul_mem _ (sgn a) h1
  rwa [smul_smul, sgn_mul_self, one_smul] at h2

omit [DecidableEq ι] in
/-- The opposite sign gives the opposite rational sign. -/
theorem sgn_neg (a : ι × ℤˣ) : sgn ((a.1, -a.2) : ι × ℤˣ) = -sgn a := by
  unfold sgn
  simp

/-- (P5) The sign of a semi-virtual arrow may be changed modulo the next step of the
filtration. -/
theorem resW_sub_resW_flip_mem {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x)
    {M : Finset (ι × ℤˣ)} (hM : ∀ b ∈ M, b ∈ tails x) {a : ι × ℤˣ} (ha : a ∈ M)
    (ha' : (a.1, -a.2) ∉ tails x) :
    resW x M - resW (x.map (Sum.map (fun b => if b = a then (a.1, -a.2) else b)
        fun b => if b = a then (a.1, -a.2) else b))
      (M.image fun b => if b = a then (a.1, -a.2) else b) ∈
        vassilievFiltration (M.card + 1) := by
  have hax : a ∈ tails x := hM a ha
  have hne : a ≠ (a.1, -a.2) := fun e => ha' (e ▸ hax)
  have ha'' : (a.1, -a.2) ∉ arrows x := fun h => ha' (hv.mem_arrows_iff.1 h)
  have hvy : Valid (doubleArrow a (a.1, -a.2) x) := hv.doubleArrow ha'
  have haN : a ∉ M.erase a := notMem_erase a M
  have ha'N : (a.1, -a.2) ∉ M.erase a := fun h => ha' (hM _ (mem_of_mem_erase h))
  have haN' : a ∉ insert (a.1, -a.2) (M.erase a) := fun h =>
    (mem_insert.1 h).elim hne haN
  have hMe : insert a (M.erase a) = M := insert_erase ha
  have himg : (M.image fun b => if b = a then (a.1, -a.2) else b) =
      insert (a.1, -a.2) (M.erase a) := by
    ext c
    simp only [mem_image, mem_insert, mem_erase]
    constructor
    · rintro ⟨b, hb, rfl⟩
      by_cases e : b = a
      · left; simp [e]
      · right; simp [e, hb]
    · rintro (rfl | ⟨hc, hcM⟩)
      · exact ⟨a, ha, by simp⟩
      · exact ⟨c, hcM, by simp [hc]⟩
  have h1 : Adjacent (doubleArrow a (a.1, -a.2) x) (Sum.inl a) (Sum.inl (a.1, -a.2)) :=
    Or.inl (pair_infix_doubleArrow_inl (mem_tails.1 hax))
  have h2 : Adjacent (doubleArrow a (a.1, -a.2) x) (Sum.inr a) (Sum.inr (a.1, -a.2)) :=
    Or.inl (pair_infix_doubleArrow_inr (hv.inr_mem_iff.2 (mem_tails.1 hax)))
  have r1 := resW_deleteArrow_pair hvy (a := a) (b := (a.1, -a.2)) rfl h1 h2 haN ha'N
  rw [deleteArrow_comm, deleteArrow_doubleArrow_right ha''] at r1
  have r2 := resW_insert ha'N (doubleArrow a (a.1, -a.2) x)
  rw [deleteArrow_doubleArrow_right ha'', ← r1, sgn_neg] at r2
  have r3 := resW_insert haN' (doubleArrow a (a.1, -a.2) x)
  rw [deleteArrow_doubleArrow_left ha'', r2] at r3
  have r4 := resW_insert haN x
  rw [hMe] at r4
  have hmem : resW (doubleArrow a (a.1, -a.2) x) (insert a (insert (a.1, -a.2) (M.erase a))) ∈
      vassilievFiltration (M.card + 1) := by
    have hc : (insert a (insert (a.1, -a.2) (M.erase a))).card = M.card + 1 := by
      rw [card_insert_of_notMem haN', card_insert_of_notMem ha'N, card_erase_of_mem ha]
      have : 0 < M.card := card_pos.2 ⟨a, ha⟩
      omega
    rw [← hc]
    refine resW_mem_vassilievFiltration hvy fun b hb => ?_
    rcases mem_insert.1 hb with rfl | hb
    · exact mem_tails.2 (mem_doubleArrow_of_mem (mem_tails.1 hax))
    · rcases mem_insert.1 hb with rfl | hb
      · exact mem_tails.2 (h1.elim (fun h => h.subset (by simp)) fun h => h.subset (by simp))
      · exact mem_tails.2 (mem_doubleArrow_of_mem (mem_tails.1 (hM b (mem_of_mem_erase hb))))
  have h3 := Submodule.smul_mem _ (sgn a) hmem
  rw [r3, smul_smul, sgn_mul_self, one_smul, neg_smul, ← smul_neg, neg_sub, ← r4] at h3
  rw [himg]
  exact h3

/-- Real arrows may be removed, one after the other, modulo the next step of the filtration. -/
theorem resW_sub_resW_eraseArrows_mem (T : Finset (ι × ℤˣ)) :
    ∀ {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))}, Valid x → ∀ {M : Finset (ι × ℤˣ)},
      (∀ b ∈ M, b ∈ tails x) → (∀ b ∈ T, b ∈ tails x) → Disjoint T M →
        resW x M - resW (eraseArrows T x) M ∈ vassilievFiltration (M.card + 1) := by
  induction T using Finset.induction_on with
  | empty =>
    intro x _ M _ _ _
    rw [eraseArrows_empty, sub_self]
    exact zero_mem _
  | insert a T haT ih =>
    intro x hv M hM hT hd
    have haM : a ∉ M := disjoint_left.1 hd (mem_insert_self a T)
    have hax : a ∈ tails x := hT a (mem_insert_self a T)
    rw [eraseArrows_insert]
    have h1 := resW_sub_resW_deleteArrow_mem hv hM hax haM
    have h2 : resW (deleteArrow a x) M - resW (eraseArrows T (deleteArrow a x)) M ∈
        vassilievFiltration (M.card + 1) := by
      refine ih (hv.deleteArrow a) (fun b hb => ?_) (fun b hb => ?_)
        (disjoint_of_subset_left (subset_insert a T) hd)
      · rw [tails_deleteArrow]
        exact List.mem_filter.2 ⟨hM b hb, by simpa using fun e : b = a => haM (e ▸ hb)⟩
      · rw [tails_deleteArrow]
        exact List.mem_filter.2 ⟨hT b (mem_insert_of_mem hb),
          by simpa using fun e : b = a => haT (e ▸ hb)⟩
    have h3 := add_mem h1 h2
    rwa [sub_add_sub_cancel] at h3

/-- The resolution of a valid signed word all of whose arrows are semi-virtual and have distinct
names is, modulo the next step of the filtration, the resolution of the word with all signs made
positive: the negative arrows are turned positive one after the other. -/
theorem resW_sub_resW_map_positive_mem (n : ℕ) :
    ∀ {z : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))}, Valid z → Set.InjOn Prod.fst (arrows z) →
      ∀ {M : Finset (ι × ℤˣ)}, (∀ b, b ∈ M ↔ b ∈ tails z) →
        (M.filter fun b => b.2 ≠ 1).card ≤ n →
          resW z M - resW (z.map (Sum.map (fun b => (b.1, (1 : ℤˣ))) fun b => (b.1, (1 : ℤˣ))))
            (M.image fun b => (b.1, (1 : ℤˣ))) ∈ vassilievFiltration (M.card + 1) := by
  have hpos : ∀ {z : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))}, Valid z →
      ∀ {M : Finset (ι × ℤˣ)}, (∀ b, b ∈ M ↔ b ∈ tails z) →
        (M.filter fun b => b.2 ≠ 1) = ∅ →
          resW z M - resW (z.map (Sum.map (fun b => (b.1, (1 : ℤˣ))) fun b => (b.1, (1 : ℤˣ))))
            (M.image fun b => (b.1, (1 : ℤˣ))) ∈ vassilievFiltration (M.card + 1) := by
    intro z hv M hM hE
    have hb : ∀ b ∈ M, ((b.1, (1 : ℤˣ)) : ι × ℤˣ) = b := fun b hb => by
      have : b.2 = 1 := by
        by_contra h
        exact notMem_empty b (hE ▸ mem_filter.2 ⟨hb, h⟩)
      rw [← this]
    have e1 : z.map (Sum.map (fun b => (b.1, (1 : ℤˣ))) fun b => (b.1, (1 : ℤˣ))) = z := by
      conv_rhs => rw [← List.map_id z]
      refine List.map_congr_left fun l hl => ?_
      have hl' : arrowOf l ∈ M := (hM _).2 (hv.mem_arrows_iff.1 (arrowOf_mem_arrows hl))
      cases l with
      | inl b => exact congrArg Sum.inl (hb b hl')
      | inr b => exact congrArg Sum.inr (hb b hl')
    have e2 : (M.image fun b => (b.1, (1 : ℤˣ))) = M := by
      conv_rhs => rw [← image_id (s := M)]
      exact image_congr fun b hb' => hb b hb'
    rw [e1, e2, sub_self]
    exact zero_mem _
  induction n with
  | zero =>
    intro z hv _ M hM hn
    exact hpos hv hM (card_eq_zero.1 (Nat.le_zero.1 hn))
  | succ n ih =>
    intro z hv hinj M hM hn
    by_cases hE : (M.filter fun b => b.2 ≠ 1) = ∅
    · exact hpos hv hM hE
    obtain ⟨a, haF⟩ := nonempty_iff_ne_empty.2 hE
    obtain ⟨ha, hs⟩ := mem_filter.1 haF
    have hs' : a.2 = -1 := (Int.units_eq_one_or a.2).resolve_left hs
    have hne : a ≠ (a.1, -a.2) := by
      intro e
      have e2 : a.2 = -a.2 := congrArg Prod.snd e
      rw [hs'] at e2
      exact absurd e2 (by decide)
    have haz : a ∈ arrows z := hv.mem_arrows_iff.2 ((hM a).1 ha)
    have ha'' : (a.1, -a.2) ∉ arrows z := fun h => hne (hinj haz h rfl)
    have ha' : (a.1, -a.2) ∉ tails z := fun h => ha'' (hv.mem_arrows_iff.2 h)
    have hP := resW_sub_resW_flip_mem hv (fun b hb => (hM b).1 hb) ha ha'
    have hfst : ∀ b : ι × ℤˣ, (if b = a then (a.1, -a.2) else b).1 = b.1 := fun b => by
      by_cases e : b = a
      · simp [e]
      · simp [e]
    have hf : Set.InjOn (fun b : ι × ℤˣ => if b = a then (a.1, -a.2) else b) (arrows z) := by
      intro b hb c hc e
      exact hinj hb hc (by rw [← hfst b, ← hfst c]; exact congrArg Prod.fst e)
    have hinj1 : Set.InjOn Prod.fst (arrows (z.map
        (Sum.map (fun b => if b = a then (a.1, -a.2) else b)
          fun b => if b = a then (a.1, -a.2) else b))) := by
      intro p hp q hq e
      obtain ⟨b, hb, rfl⟩ := arrows_map_subset _ _ hp
      obtain ⟨c, hc, rfl⟩ := arrows_map_subset _ _ hq
      rw [hfst, hfst] at e
      rw [hinj hb hc e]
    have hM1 : ∀ p, p ∈ (M.image fun b => if b = a then (a.1, -a.2) else b) ↔
        p ∈ tails (z.map (Sum.map (fun b => if b = a then (a.1, -a.2) else b)
          fun b => if b = a then (a.1, -a.2) else b)) := by
      intro p
      rw [tails_map, List.mem_map, mem_image]
      exact exists_congr fun b => and_congr_left fun _ => hM b
    have hn1 : ((M.image fun b => if b = a then (a.1, -a.2) else b).filter
        fun b => b.2 ≠ 1).card ≤ n := by
      have hsub : ((M.image fun b => if b = a then (a.1, -a.2) else b).filter
          fun b => b.2 ≠ 1) ⊆ (M.filter fun b => b.2 ≠ 1).erase a := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hp1
        by_cases e : b = a
        · rw [if_pos e, hs'] at hp2
          exact absurd rfl hp2
        · rw [if_neg e] at hp2 ⊢
          exact mem_erase.2 ⟨e, mem_filter.2 ⟨hb, hp2⟩⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem haF] at hc
      omega
    have hI := ih (hv.map_injOn hf) hinj1 hM1 hn1
    have hcard : (M.image fun b => if b = a then (a.1, -a.2) else b).card = M.card :=
      card_image_of_injOn fun b hb c hc e =>
        hf (hv.mem_arrows_iff.2 ((hM b).1 hb)) (hv.mem_arrows_iff.2 ((hM c).1 hc)) e
    have e1 : (z.map (Sum.map (fun b => if b = a then (a.1, -a.2) else b)
        fun b => if b = a then (a.1, -a.2) else b)).map
          (Sum.map (fun b => (b.1, (1 : ℤˣ))) fun b => (b.1, (1 : ℤˣ))) =
        z.map (Sum.map (fun b => (b.1, (1 : ℤˣ))) fun b => (b.1, (1 : ℤˣ))) := by
      rw [List.map_map]
      refine List.map_congr_left fun l _ => ?_
      cases l with
      | inl b => simp [hfst b]
      | inr b => simp [hfst b]
    have e2 : ((M.image fun b => if b = a then (a.1, -a.2) else b).image
        fun b => (b.1, (1 : ℤˣ))) = M.image fun b => (b.1, (1 : ℤˣ)) := by
      rw [image_image]
      refine image_congr fun b _ => ?_
      simp [hfst b]
    rw [hcard, e1, e2] at hI
    have h3 := add_mem hP hI
    rwa [sub_add_sub_cancel] at h3

/-- (N) Normal form: modulo the next step of the filtration, the resolution of a signed word
whose arrows have distinct names is the resolution of the word of its semi-virtual arrows,
all made positive. -/
theorem resW_sub_resW_positive_mem {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x)
    (hinj : Set.InjOn Prod.fst (arrows x)) {M : Finset (ι × ℤˣ)} (hM : ∀ b ∈ M, b ∈ tails x) :
    resW x M - resW ((x.filter fun l => decide (arrowOf l ∈ M)).map
        (Sum.map (fun b => (b.1, (1 : ℤˣ))) fun b => (b.1, (1 : ℤˣ))))
      (M.image fun b => (b.1, (1 : ℤˣ))) ∈ vassilievFiltration (M.card + 1) := by
  have e : eraseArrows ((tails x).toFinset \ M) x = x.filter fun l => decide (arrowOf l ∈ M) := by
    unfold eraseArrows
    refine List.filter_congr fun l hl => ?_
    have : arrowOf l ∈ tails x := hv.mem_arrows_iff.1 (arrowOf_mem_arrows hl)
    simp [this]
  have hA := resW_sub_resW_eraseArrows_mem ((tails x).toFinset \ M) hv hM
    (fun b hb => List.mem_toFinset.1 (mem_sdiff.1 hb).1) sdiff_disjoint
  rw [e] at hA
  have hB : resW (x.filter fun l => decide (arrowOf l ∈ M)) M -
      resW ((x.filter fun l => decide (arrowOf l ∈ M)).map
        (Sum.map (fun b => (b.1, (1 : ℤˣ))) fun b => (b.1, (1 : ℤˣ))))
      (M.image fun b => (b.1, (1 : ℤˣ))) ∈ vassilievFiltration (M.card + 1) := by
    refine resW_sub_resW_map_positive_mem _ (hv.filter fun a => decide (a ∈ M))
      (hinj.mono (arrows_filter_subset _ _)) (fun b => ?_) le_rfl
    rw [tails_filter_arrowOf (fun a => decide (a ∈ M)), List.mem_filter]
    simpa using hM b
  have h3 := add_mem hA hB
  rwa [sub_add_sub_cancel] at h3

end Filtration

end WKnot


end

section

/-!
## The inverse of the symbol map of long w-knots

Arrow diagrams with `m` arrows are sent to the quotient `F m / F (m + 1)` of two consecutive
steps of the Vassiliev filtration of long w-knots: a diagram goes to the class of the
resolution of its positive word, all of whose arrows are semi-virtual. This is compatible
with the TC, RI and 6T relations, so it defines a linear map on the part of degree `m` of
the space of arrow diagrams, and it sends the underlying arrow diagram of a singular diagram
with exactly `m` semi-virtual crossings to the class of its resolution.

### Main results

* `WKnot.resW_sixTerm_mem`: the 6T relation among resolutions of positive words, modulo the
  next step of the filtration. It comes from the third Reidemeister move: the two sides of
  the move have the same resolution, and expanding both in the three arrows of the triangle
  leaves the six terms and the two resolutions in which the three arrows are semi-virtual.
* `WKnot.ArrowDiagram.resolution_eq_of_tcPair`, `WKnot.ArrowDiagram.resolution_eq_of_riPair`:
  the TC and RI relations hold exactly among resolutions.
* `WKnot.SingularDiagram.resolution_sub_mem`: modulo the next step of the filtration the
  resolution of a singular diagram is the resolution of its underlying arrow diagram.
* `WKnot.exists_symbol_section`: the linear map from the part of degree `m` of the space of
  arrow diagrams to `F m / F (m + 1)`.
-/

namespace WKnot

open Finset

variable {ι : Type*} [DecidableEq ι]

/-! ### The 6T relation among resolutions -/

/-- Two consecutive letters of a word without repetitions are different. -/
theorem ne_of_pair_infix {α : Type*} {p q : α} {w : List α} (hw : w.Nodup)
    (h : [p, q] <:+: w) : p ≠ q := by
  obtain ⟨u, v, rfl⟩ := pair_infix_iff.1 h
  exact (nodup_pair hw).2.2.2.2

theorem swapLetters_nodup {w : List (ι ⊕ ι)} (hw : w.Nodup) (p q : ι ⊕ ι) :
    (swapLetters p q w).Nodup :=
  hw.map (Equiv.swap p q).injective

/-- The exchange of letters of a third Reidemeister move changes nothing once a letter of
each of the three exchanged pairs is removed. -/
theorem filter_triangleSwap {f : ι ⊕ ι → Bool} {w : List (ι ⊕ ι)} (hw : w.Nodup) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : [Sum.inl a, Sum.inl b] <:+: w)
    (h2 : [Sum.inr a, Sum.inl c] <:+: w) (h3 : [Sum.inr b, Sum.inr c] <:+: w)
    (f1 : ¬ (f (Sum.inl a) = true ∧ f (Sum.inl b) = true))
    (f2 : ¬ (f (Sum.inr a) = true ∧ f (Sum.inl c) = true))
    (f3 : ¬ (f (Sum.inr b) = true ∧ f (Sum.inr c) = true)) :
    (triangleSwap a b c w).filter f = w.filter f := by
  unfold triangleSwap
  have n1 := swapLetters_nodup hw (Sum.inr b) (Sum.inr c)
  have n2 := swapLetters_nodup n1 (Sum.inr a) (Sum.inl c)
  have i2 : [Sum.inr a, Sum.inl c] <:+: swapLetters (Sum.inr b) (Sum.inr c) w :=
    pair_infix_swapLetters h2 (by simp [hab]) (by simp [hac]) (by simp) (by simp)
  have i1 : [Sum.inl a, Sum.inl b] <:+:
      swapLetters (Sum.inr a) (Sum.inl c) (swapLetters (Sum.inr b) (Sum.inr c) w) :=
    pair_infix_swapLetters (pair_infix_swapLetters h1 (by simp) (by simp) (by simp) (by simp))
      (by simp) (by simp [hac]) (by simp) (by simp [hbc])
  rw [filter_swapLetters_of_pair n2 (Or.inl i1) f1, filter_swapLetters_of_pair n1 (Or.inl i2) f2,
    filter_swapLetters_of_pair hw (Or.inl h3) f3]

/-- After two of the three arrows of a triangle are removed, the exchange of letters of a
third Reidemeister move has no effect. -/
theorem deleteArrow_deleteArrow_triangleSwap {w : List (ι ⊕ ι)} (hw : w.Nodup) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : [Sum.inl a, Sum.inl b] <:+: w)
    (h2 : [Sum.inr a, Sum.inl c] <:+: w) (h3 : [Sum.inr b, Sum.inr c] <:+: w) {s t : ι}
    (k1 : a = s ∨ a = t ∨ b = s ∨ b = t) (k2 : a = s ∨ a = t ∨ c = s ∨ c = t)
    (k3 : b = s ∨ b = t ∨ c = s ∨ c = t) :
    deleteArrow t (deleteArrow s (triangleSwap a b c w)) = deleteArrow t (deleteArrow s w) := by
  unfold deleteArrow
  rw [List.filter_filter, List.filter_filter]
  refine filter_triangleSwap hw hab hac hbc h1 h2 h3 ?_ ?_ ?_
  · rcases k1 with rfl | rfl | rfl | rfl <;> simp
  · rcases k2 with rfl | rfl | rfl | rfl <;> simp
  · rcases k3 with rfl | rfl | rfl | rfl <;> simp

omit [DecidableEq ι] in
theorem sgn_eq_one {a : ι × ℤˣ} (h : a.2 = 1) : sgn a = 1 := by
  unfold sgn
  rw [h]
  norm_num

/-- Making a positive arrow semi-virtual, read backwards: the resolution is the resolution
without the arrow plus the resolution with the arrow semi-virtual. -/
theorem resW_eq_add_insert {a : ι × ℤˣ} (h : a.2 = 1) {M : Finset (ι × ℤˣ)} (ha : a ∉ M)
    (x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) :
    resW x M = resW (deleteArrow a x) M + resW x (insert a M) := by
  rw [resW_insert ha, sgn_eq_one h, one_smul]
  abel

/-- The sum of the three resolutions in which one of three positive arrows is removed and
the two others are semi-virtual, in terms of the resolutions in which at least two of them
are removed, none is removed or none is semi-virtual. -/
theorem resW_three_eq {a b c : ι × ℤˣ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a.2 = 1) (hb : b.2 = 1) (hc : c.2 = 1) {N : Finset (ι × ℤˣ)} (haN : a ∉ N)
    (hbN : b ∉ N) (hcN : c ∉ N) (z : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) :
    resW (deleteArrow c z) (insert a (insert b N)) +
        resW (deleteArrow b z) (insert a (insert c N)) +
        resW (deleteArrow a z) (insert b (insert c N)) =
      resW z N - resW z (insert a (insert b (insert c N))) -
        (resW (deleteArrow a (deleteArrow b (deleteArrow c z))) N +
          resW (deleteArrow b (deleteArrow c z)) (insert a N) +
          resW (deleteArrow a (deleteArrow c z)) (insert b N) +
          resW (deleteArrow a (deleteArrow b z)) (insert c N)) := by
  have hbc' : b ∉ insert c N := by simp [hbc, hbN]
  have hab' : a ∉ insert b N := by simp [hab, haN]
  have hac' : a ∉ insert c N := by simp [hac, haN]
  have habc : a ∉ insert b (insert c N) := by simp [hab, hac, haN]
  rw [resW_eq_add_insert hc hcN z, resW_eq_add_insert hb hbN (deleteArrow c z),
    resW_eq_add_insert hb hbc' z, resW_eq_add_insert ha haN (deleteArrow b (deleteArrow c z)),
    resW_eq_add_insert ha hab' (deleteArrow c z), resW_eq_add_insert ha hac' (deleteArrow b z),
    resW_eq_add_insert ha habc z]
  abel

/-- (P6) The 6T relation among resolutions of positive words with all arrows semi-virtual,
modulo the next step of the filtration. -/
theorem resW_sixTerm_mem {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x) {a b c : ι × ℤˣ}
    (hac : a ≠ c) (h1 : [Sum.inl a, Sum.inl b] <:+: x) (h2 : [Sum.inr a, Sum.inl c] <:+: x)
    (h3 : [Sum.inr b, Sum.inr c] <:+: x) (ha : a.2 = 1) (hb : b.2 = 1) (hc : c.2 = 1)
    {N : Finset (ι × ℤˣ)} (hN : ∀ t ∈ N, t ∈ tails x) (haN : a ∉ N) (hbN : b ∉ N)
    (hcN : c ∉ N) :
    (resW (deleteArrow c x) (insert a (insert b N)) +
        resW (deleteArrow b x) (insert a (insert c N)) +
        resW (deleteArrow a x) (insert b (insert c N))) -
      (resW (deleteArrow c (triangleSwap a b c x)) (insert a (insert b N)) +
        resW (deleteArrow b (triangleSwap a b c x)) (insert a (insert c N)) +
        resW (deleteArrow a (triangleSwap a b c x)) (insert b (insert c N))) ∈
      vassilievFiltration (N.card + 3) := by
  have hnd := hv.nodup
  have hab : a ≠ b := fun e => ne_of_pair_infix hnd h1 (congrArg Sum.inl e)
  have hbc : b ≠ c := fun e => ne_of_pair_infix hnd h3 (congrArg Sum.inr e)
  have ma : a ∈ tails x := mem_tails.2 (h1.subset (by simp))
  have mb : b ∈ tails x := mem_tails.2 (h1.subset (by simp))
  have mc : c ∈ tails x := mem_tails.2 (h2.subset (by simp))
  have hv' : Valid (triangleSwap a b c x) := hv.triangleSwap ma mb mc
  have hp : (tails (triangleSwap a b c x)).Perm (tails x) :=
    Perm.tails (triangleSwap_perm hv ma mb mc)
  have e0 : resW (triangleSwap a b c x) N = resW x N := by
    refine resW_triangleSwap hv hac (Or.inl h1) (Or.inl h2) (Or.inl h3) ?_ ?_ haN hbN hcN
    · rw [ha, hb, orderSign, orderSign, if_pos h2, if_pos h3]
    · rw [hb, hc, orderSign, orderSign, if_pos h1, if_pos h2]
  have d1 := deleteArrow_deleteArrow_triangleSwap hnd hab hac hbc h1 h2 h3 (s := c) (t := b)
    (by simp) (by simp) (by simp)
  have d2 := deleteArrow_deleteArrow_triangleSwap hnd hab hac hbc h1 h2 h3 (s := c) (t := a)
    (by simp) (by simp) (by simp)
  have d3 := deleteArrow_deleteArrow_triangleSwap hnd hab hac hbc h1 h2 h3 (s := b) (t := a)
    (by simp) (by simp) (by simp)
  have hcard : (insert a (insert b (insert c N))).card = N.card + 3 := by
    rw [card_insert_of_notMem (by simp [hab, hac, haN]),
      card_insert_of_notMem (by simp [hbc, hbN]), card_insert_of_notMem hcN]
  have hM : ∀ t ∈ insert a (insert b (insert c N)), t ∈ tails x := by
    intro t ht
    simp only [mem_insert] at ht
    rcases ht with rfl | rfl | rfl | ht
    exacts [ma, mb, mc, hN t ht]
  have m1 := resW_mem_vassilievFiltration hv hM
  have m2 := resW_mem_vassilievFiltration hv' fun t ht => hp.mem_iff.2 (hM t ht)
  rw [hcard] at m1 m2
  rw [resW_three_eq hab hac hbc ha hb hc haN hbN hcN x,
    resW_three_eq hab hac hbc ha hb hc haN hbN hcN (triangleSwap a b c x), e0, d1, d2, d3]
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
  exact Submodule.sub_mem _ m2 m1

/-! ### The resolution of an arrow diagram -/

/-- The positive signed word of an arrow diagram: every arrow gets the sign `1`. -/
def ArrowDiagram.posWord (D : ArrowDiagram) : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)) :=
  D.word.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ)))

/-- The resolution of an arrow diagram: the resolution of its positive word, all of whose
arrows are semi-virtual. -/
noncomputable def ArrowDiagram.resolution (D : ArrowDiagram) : LongWKnot →₀ ℚ :=
  resW D.posWord (tails D.posWord).toFinset

theorem toFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (l : List α) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext b
  simp

theorem toFinset_tails_deleteArrow (a : ι) (w : List (ι ⊕ ι)) :
    (tails (deleteArrow a w)).toFinset = (tails w).toFinset.erase a := by
  ext b
  rw [tails_deleteArrow, List.mem_toFinset, List.mem_filter, mem_erase, List.mem_toFinset,
    decide_eq_true_eq, and_comm]

theorem erase_eq_insert_insert {α : Type*} [DecidableEq α] {T N : Finset α} {p q r : α}
    (hN : ∀ t, t ∈ N ↔ t ∈ T ∧ t ≠ p ∧ t ≠ q ∧ t ≠ r) (hp : p ∈ T) (hq : q ∈ T) (hpr : p ≠ r)
    (hqr : q ≠ r) : T.erase r = insert p (insert q N) := by
  ext t
  simp only [mem_erase, mem_insert, hN]
  by_cases h1 : t = p
  · subst h1
    simp [hp, hpr]
  by_cases h2 : t = q
  · subst h2
    simp [hq, hqr]
  simp only [h1, h2, false_or, ne_eq, not_false_eq_true, true_and]
  tauto

omit [DecidableEq ι] in
theorem injOn_pos (s : Set ι) : Set.InjOn (fun i : ι => (i, (1 : ℤˣ))) s :=
  fun _ _ _ _ e => congrArg Prod.fst e

namespace ArrowDiagram

theorem valid_posWord (D : ArrowDiagram) : Valid D.posWord :=
  D.valid_word.map_injOn (injOn_pos _)

/-- The resolution of the diagram of a valid word over any names is the resolution of the
word made positive, all of whose arrows are semi-virtual. -/
theorem resolution_ofWord {u : List (ι ⊕ ι)} (hu : Valid u) :
    (ofWord u).resolution =
      resW (u.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ))))
        (tails (u.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ))))).toFinset := by
  have e : (ofWord u).posWord =
      (u.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ)))).map
        (Sum.map (fun b : ι × ℤˣ => ((tails u).idxOf b.1, b.2))
          fun b : ι × ℤˣ => ((tails u).idxOf b.1, b.2)) := by
    rw [posWord, word_ofWord hu, renumber_eq_map, List.map_map, List.map_map]
    exact List.map_congr_left fun l _ => by cases l <;> rfl
  rw [resolution, e, tails_map, toFinset_map]
  refine resW_map (fun b : ι × ℤˣ => ((tails u).idxOf b.1, b.2)) (fun _ => rfl) ?_
  have hsub : ∀ b ∈ arrows (u.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ)))) ∪
      ↑(tails (u.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ))))).toFinset,
      b.1 ∈ arrows u ∧ b.2 = 1 := by
    have h1 : ∀ b ∈ arrows (u.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ)))),
        b.1 ∈ arrows u ∧ b.2 = 1 := fun b hb => by
      obtain ⟨i, hi, rfl⟩ := arrows_map_subset _ u hb
      exact ⟨hi, rfl⟩
    rintro b (hb | hb)
    · exact h1 b hb
    · exact h1 b (mem_arrows_of_mem_tails (List.mem_toFinset.1 hb))
  intro b hb b' hb' h
  obtain ⟨h1, h2⟩ := hsub b hb
  obtain ⟨h1', h2'⟩ := hsub b' hb'
  exact Prod.ext (renumber_injOn hu h1 h1' (congrArg Prod.fst h)) (h2.trans h2'.symm)

/-- The resolution of an arrow diagram lies in the step of the Vassiliev filtration given by
its number of arrows. -/
theorem resolution_mem (D : ArrowDiagram) : D.resolution ∈ vassilievFiltration D.degree := by
  have h := resW_mem_vassilievFiltration D.valid_posWord
    (M := (tails D.posWord).toFinset) fun a ha => List.mem_toFinset.1 ha
  have hc : (tails D.posWord).toFinset.card = D.degree := by
    rw [List.toFinset_card_of_nodup D.valid_posWord.1, posWord, tails_map, List.length_map]
    rfl
  rw [hc] at h
  exact h

/-- The diagram of a rearrangement of the word of a diagram has the same resolution, as soon
as the positive words have the same resolutions. -/
theorem resolution_ofWord_of_perm {D : ArrowDiagram} {u : List (ℕ ⊕ ℕ)} (hp : u.Perm D.word)
    (h : ∀ M, resW (u.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ)))) M =
      resW D.posWord M) : (ofWord u).resolution = D.resolution := by
  rw [resolution_ofWord (D.valid_word.perm hp.symm), h, resolution]
  congr 1
  exact List.toFinset_eq_of_perm _ _ (Perm.tails (hp.map _))

/-- Diagrams that differ by a TC relation have the same resolution. -/
theorem resolution_eq_of_tcPair {D D' : ArrowDiagram} (h : TCPair D D') :
    D'.resolution = D.resolution := by
  obtain ⟨a, ha, b, hb, h, rfl⟩ := h
  have ha' := mem_tails.1 ha
  have hb' := mem_tails.1 hb
  refine resolution_ofWord_of_perm (swapLetters_perm ha' hb' D.valid_word.nodup) fun M => ?_
  have e : (swapLetters (Sum.inl a) (Sum.inl b) D.word).map
      (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ))) =
      swapLetters (Sum.inl (a, 1)) (Sum.inl (b, 1)) D.posWord :=
    (swapLetters_map (injOn_pos _) ha' hb').symm
  rw [e]
  exact resW_swapLetters_inl D.valid_posWord
    (h.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ)))) M

/-- Diagrams that differ by an RI relation have the same resolution. -/
theorem resolution_eq_of_riPair {D D' : ArrowDiagram} (h : RIPair D D') :
    D'.resolution = D.resolution := by
  obtain ⟨a, ha, h, rfl⟩ := h
  have ha' := mem_tails.1 ha
  have hb' := D.valid_word.inr_mem_iff.2 ha'
  refine resolution_ofWord_of_perm (swapLetters_perm ha' hb' D.valid_word.nodup) fun M => ?_
  have e : (swapLetters (Sum.inl a) (Sum.inr a) D.word).map
      (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ))) =
      swapLetters (Sum.inl (a, 1)) (Sum.inr (a, 1)) D.posWord :=
    (swapLetters_map (injOn_pos _) ha' hb').symm
  rw [e]
  exact resW_swapLetters_kink D.valid_posWord
    (Or.inl (h.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ))))) M

/-- The six resolutions of a 6T relation cancel modulo the step of the Vassiliev filtration
given by the number of arrows of the diagram of the triangle. -/
theorem resolution_sixTerms_mem {D : ArrowDiagram} {a b c : ℕ} (h : IsTriangle D.word a b c) :
    ((ofWord (deleteArrow c D.word)).resolution + (ofWord (deleteArrow b D.word)).resolution +
        (ofWord (deleteArrow a D.word)).resolution) -
      ((ofWord (deleteArrow c (triangleSwap a b c D.word))).resolution +
        (ofWord (deleteArrow b (triangleSwap a b c D.word))).resolution +
        (ofWord (deleteArrow a (triangleSwap a b c D.word))).resolution) ∈
      vassilievFiltration D.degree := by
  obtain ⟨hac, h1, h2, h3⟩ := h
  have hv := D.valid_word
  have hvx := D.valid_posWord
  have ma : a ∈ tails D.word := mem_tails.2 (h1.subset (by simp))
  have mb : b ∈ tails D.word := mem_tails.2 (h1.subset (by simp))
  have mc : c ∈ tails D.word := mem_tails.2 (h2.subset (by simp))
  have hv' := hv.triangleSwap ma mb mc
  have hp := triangleSwap_perm hv ma mb mc
  have i1 : [Sum.inl (a, (1 : ℤˣ)), Sum.inl (b, 1)] <:+: D.posWord :=
    h1.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ)))
  have i2 : [Sum.inr (a, (1 : ℤˣ)), Sum.inl (c, 1)] <:+: D.posWord :=
    h2.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ)))
  have i3 : [Sum.inr (b, (1 : ℤˣ)), Sum.inr (c, 1)] <:+: D.posWord :=
    h3.map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ)))
  have mA : (a, (1 : ℤˣ)) ∈ tails D.posWord := mem_tails.2 (i1.subset (by simp))
  have mB : (b, (1 : ℤˣ)) ∈ tails D.posWord := mem_tails.2 (i1.subset (by simp))
  have mC : (c, (1 : ℤˣ)) ∈ tails D.posWord := mem_tails.2 (i2.subset (by simp))
  have key : ∀ t ∈ tails D.word, (ofWord (deleteArrow t D.word)).resolution =
      resW (deleteArrow (t, 1) D.posWord) ((tails D.posWord).toFinset.erase (t, 1)) := by
    intro t ht
    have e : (deleteArrow t D.word).map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ))) =
        deleteArrow (t, 1) D.posWord :=
      (deleteArrow_map (injOn_pos _) (mem_arrows_of_mem_tails ht)).symm
    rw [resolution_ofWord (hv.deleteArrow t), e, toFinset_tails_deleteArrow]
  have key' : ∀ t ∈ tails D.word,
      (ofWord (deleteArrow t (triangleSwap a b c D.word))).resolution =
        resW (deleteArrow (t, 1) (triangleSwap (a, 1) (b, 1) (c, 1) D.posWord))
          ((tails D.posWord).toFinset.erase (t, 1)) := by
    intro t ht
    have e : (deleteArrow t (triangleSwap a b c D.word)).map
        (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ))) =
        deleteArrow (t, 1) (triangleSwap (a, 1) (b, 1) (c, 1) D.posWord) := by
      rw [posWord, triangleSwap_map hv ma mb mc (injOn_pos _)]
      exact (deleteArrow_map (injOn_pos _)
        (arrows_perm hp ▸ mem_arrows_of_mem_tails ht)).symm
    rw [resolution_ofWord (hv'.deleteArrow t), e, toFinset_tails_deleteArrow]
    congr 2
    exact List.toFinset_eq_of_perm _ _ (Perm.tails (triangleSwap_perm hvx mA mB mC))
  have hAB : ((a, 1) : ℕ × ℤˣ) ≠ (b, 1) := fun e =>
    ne_of_pair_infix hvx.nodup i1 (congrArg Sum.inl e)
  have hBC : ((b, 1) : ℕ × ℤˣ) ≠ (c, 1) := fun e =>
    ne_of_pair_infix hvx.nodup i3 (congrArg Sum.inr e)
  have hAC : ((a, 1) : ℕ × ℤˣ) ≠ (c, 1) := fun e => hac (congrArg Prod.fst e)
  have hN : ∀ t, t ∈ (tails D.posWord).toFinset \ {(a, 1), (b, 1), (c, 1)} ↔
      t ∈ (tails D.posWord).toFinset ∧ t ≠ (a, 1) ∧ t ≠ (b, 1) ∧ t ≠ (c, 1) := fun t => by
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
  have tA := List.mem_toFinset.2 mA
  have tB := List.mem_toFinset.2 mB
  have tC := List.mem_toFinset.2 mC
  have eC := erase_eq_insert_insert hN tA tB hAC hBC
  have eB := erase_eq_insert_insert (p := (a, 1)) (q := (c, 1)) (r := (b, 1))
    (fun t => (hN t).trans (by tauto)) tA tC hAB hBC.symm
  have eA := erase_eq_insert_insert (p := (b, 1)) (q := (c, 1)) (r := (a, 1))
    (fun t => (hN t).trans (by tauto)) tB tC hAB.symm hAC.symm
  have hcard : ((tails D.posWord).toFinset \ {(a, 1), (b, 1), (c, 1)}).card + 3 = D.degree := by
    have hc : (tails D.posWord).toFinset.card = D.degree := by
      rw [List.toFinset_card_of_nodup hvx.1, posWord, tails_map, List.length_map]
      rfl
    have h3 : ({(a, 1), (b, 1), (c, 1)} : Finset (ℕ × ℤˣ)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hAB, hAC]), card_insert_of_notMem (by simp [hBC]),
        card_singleton]
    have hsub : ({(a, 1), (b, 1), (c, 1)} : Finset (ℕ × ℤˣ)) ⊆ (tails D.posWord).toFinset := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [tA, tB, tC]
    have := card_le_card hsub
    rw [card_sdiff_of_subset hsub]
    omega
  have main := resW_sixTerm_mem hvx hAC i1 i2 i3 rfl rfl rfl
    (N := (tails D.posWord).toFinset \ {(a, 1), (b, 1), (c, 1)})
    (fun t ht => List.mem_toFinset.1 (mem_sdiff.1 ht).1) (fun h => ((hN _).1 h).2.1 rfl)
    (fun h => ((hN _).1 h).2.2.1 rfl) (fun h => ((hN _).1 h).2.2.2 rfl)
  rw [hcard, ← eC, ← eB, ← eA] at main
  rw [key c mc, key b mb, key a ma, key' c mc, key' b mb, key' a ma]
  exact main

end ArrowDiagram

/-! ### The inverse of the symbol map -/

/-- The linear map from formal combinations of arrow diagrams to formal combinations of long
w-knots that sends a diagram with `m` arrows to its resolution and every other diagram to
`0`. -/
noncomputable def resolutionOfDegree (m : ℕ) : (ArrowDiagram →₀ ℚ) →ₗ[ℚ] (LongWKnot →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun D : ArrowDiagram => if D.degree = m then D.resolution else 0

theorem resolutionOfDegree_single (m : ℕ) (D : ArrowDiagram) (c : ℚ) :
    resolutionOfDegree m (Finsupp.single D c) = if D.degree = m then c • D.resolution else 0 := by
  rw [resolutionOfDegree, Finsupp.linearCombination_single, smul_ite, smul_zero]

/-- The resolutions of the diagrams with `m` arrows lie in the step `m` of the Vassiliev
filtration. -/
theorem resolutionOfDegree_mem (m : ℕ) (r : ArrowDiagram →₀ ℚ) :
    resolutionOfDegree m r ∈ vassilievFiltration m := by
  induction r using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | single D c =>
    rw [resolutionOfDegree_single]
    split_ifs with h
    · exact Submodule.smul_mem _ _ (h ▸ D.resolution_mem)
    · exact Submodule.zero_mem _

/-- The TC, RI and 6T relations among diagrams with `m` arrows hold among their resolutions
modulo the step `m + 1` of the Vassiliev filtration. -/
theorem resolutionOfDegree_mem_of_mem (m : ℕ) {r : ArrowDiagram →₀ ℚ}
    (hr : r ∈ arrowRelations) : resolutionOfDegree m r ∈ vassilievFiltration (m + 1) := by
  rcases hr with ⟨D, D', h, rfl⟩ | ⟨D, a, b, c, h, rfl⟩
  · have hd : D'.degree = D.degree :=
      h.elim ArrowSpace.degree_eq_of_tcPair ArrowSpace.degree_eq_of_riPair
    have hr : D'.resolution = D.resolution :=
      h.elim ArrowDiagram.resolution_eq_of_tcPair ArrowDiagram.resolution_eq_of_riPair
    rw [map_sub, resolutionOfDegree_single, resolutionOfDegree_single, hd, hr, sub_self]
    exact Submodule.zero_mem _
  · have hd := ArrowSpace.degree_sixTerms h
    simp only [sixTerms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hd
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
    have e : ∀ E : ArrowDiagram, E.degree + 1 = D.degree → (E.degree = m ↔ D.degree = m + 1) :=
      fun E hE => by omega
    rw [sum_sixTerms, sixComb]
    simp only [map_add, map_sub, resolutionOfDegree_single, one_smul, e _ d1, e _ d2, e _ d3,
      e _ d4, e _ d5, e _ d6]
    split_ifs with hD
    · have key := ArrowDiagram.resolution_sixTerms_mem h
      rw [hD] at key
      convert key using 1
      abel
    · simp

/-- The underlying arrow diagram has one arrow for each semi-virtual crossing. -/
theorem SingularDiagram.degree_arrowDiagram (K : SingularDiagram) :
    K.arrowDiagram.degree = K.semivirtual.card := by
  have h : K.arrowDiagram = ArrowDiagram.ofWord
      ((K.diagram.word.filter fun x => decide ((arrowOf x).1 ∈ K.semivirtual)).map
        (Sum.map Prod.fst Prod.fst)) := rfl
  rw [h, ArrowDiagram.degree_ofWord (K.diagram.valid_filter_map_fst K.semivirtual),
    K.diagram.length_tails_filter_map_fst K.subset]

/-- Modulo the next step of the Vassiliev filtration, the resolution of a singular diagram is
the resolution of its underlying arrow diagram. -/
theorem SingularDiagram.resolution_sub_mem (K : SingularDiagram) :
    K.resolution - K.arrowDiagram.resolution ∈
      vassilievFiltration (K.semivirtual.card + 1) := by
  have hv := K.diagram.valid_word
  have hu := K.diagram.valid_filter_map_fst K.semivirtual
  have hA : ∀ b ∈ K.diagram.arrowSet K.semivirtual, b ∈ tails K.diagram.word :=
    fun b hb => (LongGaussDiagram.mem_arrowSet.1 hb).1
  have hinj : Set.InjOn Prod.fst (arrows K.diagram.word) := fun a ha b hb e =>
    K.diagram.fst_injOn_tails_word a (hv.mem_arrows_iff.1 ha) b (hv.mem_arrows_iff.1 hb) e
  have key := resW_sub_resW_positive_mem hv hinj hA
  rw [← K.resolution_eq_resW, K.diagram.card_arrowSet K.subset] at key
  have e1 : K.arrowDiagram = ArrowDiagram.ofWord
      ((K.diagram.word.filter fun x => decide ((arrowOf x).1 ∈ K.semivirtual)).map
        (Sum.map Prod.fst Prod.fst)) := rfl
  have e2 : (K.diagram.word.filter fun l => decide (arrowOf l ∈ K.diagram.arrowSet K.semivirtual)) =
      K.diagram.word.filter fun x => decide ((arrowOf x).1 ∈ K.semivirtual) := by
    refine List.filter_congr fun l hl => ?_
    have hl' : arrowOf l ∈ tails K.diagram.word := hv.mem_arrows_iff.1 (arrowOf_mem_arrows hl)
    simp only [LongGaussDiagram.mem_arrowSet, hl', true_and]
  have e3 : ((K.diagram.word.filter fun x => decide ((arrowOf x).1 ∈ K.semivirtual)).map
      (Sum.map Prod.fst Prod.fst)).map (Sum.map (fun i => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ))) =
      (K.diagram.word.filter fun x => decide ((arrowOf x).1 ∈ K.semivirtual)).map
        (Sum.map (fun b => (b.1, (1 : ℤˣ))) fun b => (b.1, (1 : ℤˣ))) := by
    rw [List.map_map]
    exact List.map_congr_left fun l _ => by cases l <;> rfl
  have e4 : (tails (K.diagram.word.filter
      fun x => decide ((arrowOf x).1 ∈ K.semivirtual))).toFinset =
      K.diagram.arrowSet K.semivirtual := by
    ext b
    rw [K.diagram.tails_filter_mem, List.mem_toFinset, List.mem_filter,
      LongGaussDiagram.mem_arrowSet, decide_eq_true_eq]
  rw [e1, ArrowDiagram.resolution_ofWord hu, e3, tails_map, toFinset_map, e4]
  rw [e2] at key
  exact key

/-- The inverse of the symbol map: a linear map from the part of degree `m` of the space of
arrow diagrams to the quotient of two consecutive steps of the Vassiliev filtration that
sends the underlying arrow diagram of a singular diagram with exactly `m` semi-virtual
crossings to the class of its resolution. -/
theorem exists_symbol_section (m : ℕ) :
    ∃ ρ : ↥(ArrowSpace.degreePart m) →ₗ[ℚ]
        (↥(vassilievFiltration m) ⧸
          (vassilievFiltration (m + 1)).submoduleOf (vassilievFiltration m)),
      ∀ (K : SingularDiagram) (y : ArrowSpace.degreePart m) (x : vassilievFiltration m),
        K.semivirtual.card = m → (y : ArrowSpace) = K.symbol →
          (x : LongWKnot →₀ ℚ) = K.resolution → ρ y = Submodule.Quotient.mk x := by
  have hq : Submodule.span ℚ arrowRelations ≤ LinearMap.ker
      (((vassilievFiltration (m + 1)).submoduleOf (vassilievFiltration m)).mkQ ∘ₗ
        (resolutionOfDegree m).codRestrict (vassilievFiltration m) (resolutionOfDegree_mem m)) := by
    refine Submodule.span_le.2 fun r hr => ?_
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact (Submodule.Quotient.mk_eq_zero _).2 (resolutionOfDegree_mem_of_mem m hr)
  let ρ : ArrowSpace →ₗ[ℚ] (↥(vassilievFiltration m) ⧸
      (vassilievFiltration (m + 1)).submoduleOf (vassilievFiltration m)) :=
    Submodule.liftQ _ _ hq
  refine ⟨ρ.comp (ArrowSpace.degreePart m).subtype, ?_⟩
  intro K y x hK hy hx
  rw [LinearMap.comp_apply, Submodule.subtype_apply, hy]
  refine (Submodule.Quotient.eq _).2 ?_
  change resolutionOfDegree m (Finsupp.single K.arrowDiagram 1) - (x : LongWKnot →₀ ℚ) ∈
    vassilievFiltration (m + 1)
  rw [resolutionOfDegree_single, if_pos (K.degree_arrowDiagram.trans hK), one_smul, hx, ← neg_sub]
  exact Submodule.neg_mem _ (hK ▸ K.resolution_sub_mem)

end WKnot


end

section

/-!
## The expansion of long w-knots and the Vassiliev filtration

The linear map `expansionMap` is an expansion in the sense of `WKnot.IsExpansion`. Its term
of degree `m` induces a map `grSymbolMap m` from the quotient of two consecutive steps of the
Vassiliev filtration to the part of degree `m` of the space of arrow diagrams, and this map
is bijective: it is onto because every arrow diagram is the underlying diagram of a singular
diagram, and one to one because the arrow relations hold among resolutions modulo the next
step of the filtration (`exists_symbol_section`).
-/

namespace WKnot

open Finset

/-- The underlying arrow diagram of a singular diagram is the class of the word of its
semi-virtual arrows. -/
theorem SingularDiagram.symbol_eq_ofWord (K : SingularDiagram) :
    K.symbol = ArrowSpace.ofWord
      (K.diagram.word.filter fun l => decide (arrowOf l ∈ K.diagram.arrowSet K.semivirtual)) := by
  have hv := K.diagram.valid_word
  have hf : (K.diagram.word.filter fun l => decide (arrowOf l ∈ K.diagram.arrowSet K.semivirtual)) =
      K.diagram.word.filter fun l => decide ((arrowOf l).1 ∈ K.semivirtual) := by
    refine List.filter_congr fun l hl => ?_
    have : arrowOf l ∈ tails K.diagram.word := hv.mem_arrows_iff.1 (arrowOf_mem_arrows hl)
    simp [LongGaussDiagram.mem_arrowSet, this]
  have he : (Sum.elim (fun a => Sum.inl a.1) (fun a => Sum.inr a.1) :
      (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ) → ℕ ⊕ ℕ) = Sum.map Prod.fst Prod.fst := by
    funext l
    cases l <;> rfl
  rw [hf]
  unfold SingularDiagram.symbol SingularDiagram.arrowDiagram
  rw [he]
  refine ArrowSpace.ofWord_map Prod.fst
    (K.diagram.word.filter fun l => decide ((arrowOf l).1 ∈ K.semivirtual)) ?_
  intro a ha b hb hab
  have ha' := hv.mem_arrows_iff.1 (arrows_filter_subset _ _ ha)
  have hb' := hv.mem_arrows_iff.1 (arrows_filter_subset _ _ hb)
  exact K.diagram.fst_injOn_tails_word a ha' b hb' hab

/-- The expansion by cabling is an expansion. -/
theorem isExpansion_expansionMap : IsExpansion expansionMap := by
  intro K
  have hres := K.resolution_eq_resW
  have hcard := K.diagram.card_arrowSet K.subset
  have hM : ∀ a ∈ K.diagram.arrowSet K.semivirtual, a ∈ tails K.diagram.word :=
    fun a ha => (LongGaussDiagram.mem_arrowSet.1 ha).1
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [hres]
    exact expansionMap_resW_of_lt K.diagram.valid_word hM (by rw [hcard]; exact mem_range.1 hk)
  · rw [hres, ← hcard, expansionMap_resW_card K.diagram.valid_word hM, K.symbol_eq_ofWord]

/-- Every arrow diagram is the underlying arrow diagram of a singular diagram all of whose
crossings are semi-virtual. -/
theorem exists_singularDiagram_symbol (D : ArrowDiagram) :
    ∃ K : SingularDiagram, K.semivirtual.card = D.degree ∧ K.symbol = ArrowSpace.of D := by
  have hg : IsGaussWord D.posWord := by
    unfold IsGaussWord ArrowDiagram.posWord
    rw [tails_map, heads_map, List.map_map]
    have e : (Prod.fst ∘ fun i : ℕ => (i, (1 : ℤˣ))) = id := rfl
    rw [e, List.map_id, List.length_map]
    exact ⟨D.isArrowWord.1, D.isArrowWord.2.map _⟩
  have hc : (⟨D.posWord, hg⟩ : LongGaussDiagram).crossings = D.degree := by
    show (tails D.posWord).length = _
    unfold ArrowDiagram.posWord
    rw [tails_map, List.length_map]
    rfl
  refine ⟨⟨⟨D.posWord, hg⟩, range D.degree, by rw [hc]⟩, card_range _, ?_⟩
  unfold SingularDiagram.symbol SingularDiagram.arrowDiagram
  congr 1
  have hfil : D.posWord.filter (fun x => decide ((arrowOf x).1 ∈ range D.degree)) =
      D.posWord := by
    rw [List.filter_eq_self]
    intro l hl
    unfold ArrowDiagram.posWord at hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    have h1 : arrowOf l0 ∈ tails D.word :=
      D.valid_word.mem_arrows_iff.1 (arrowOf_mem_arrows hl0)
    rw [D.isArrowWord.1, List.mem_range] at h1
    have h2 : (arrowOf (Sum.map (fun i : ℕ => (i, (1 : ℤˣ))) (fun i => (i, (1 : ℤˣ))) l0)).1 =
        arrowOf l0 := by
      cases l0 <;> rfl
    simpa [h2, ArrowDiagram.degree] using h1
  show ArrowDiagram.ofWord ((D.posWord.filter _).map _) = D
  rw [hfil]
  unfold ArrowDiagram.posWord
  rw [List.map_map]
  have e : (Sum.elim (fun a : ℕ × ℤˣ => (Sum.inl a.1 : ℕ ⊕ ℕ)) (fun a => Sum.inr a.1)) ∘
      (Sum.map (fun i : ℕ => (i, (1 : ℤˣ))) fun i => (i, (1 : ℤˣ))) = id := by
    funext l
    cases l <;> rfl
  rw [e, List.map_id, ArrowDiagram.ofWord_word]

/-- The expansion vanishes on the step `m` of the Vassiliev filtration in the degrees below
`m`. -/
theorem expansionMap_apply_eq_zero_of_mem {m : ℕ} {x : LongWKnot →₀ ℚ}
    (hx : x ∈ vassilievFiltration m) {k : ℕ} (hk : k < m) : expansionMap x k = 0 := by
  unfold vassilievFiltration at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨K, hK, rfl⟩ := hy
    exact (isExpansion_expansionMap K).1 k (mem_range.2 (lt_of_lt_of_le hk hK))
  | zero => rw [map_zero, ArrowSpace.Completion.zero_apply]
  | add y z _ _ hy hz => rw [map_add, ArrowSpace.Completion.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, ArrowSpace.Completion.smul_apply, hy, smul_zero]

/-- The term of degree `m` of the expansion, on the step `m` of the Vassiliev filtration. -/
noncomputable def symbolMap (m : ℕ) : ↥(vassilievFiltration m) →ₗ[ℚ] ↥(ArrowSpace.degreePart m) :=
  (ArrowSpace.Completion.term m ∘ₗ expansionMap).domRestrict (vassilievFiltration m)

/-- The value of `symbolMap m` is the term of degree `m` of the expansion. -/
theorem symbolMap_apply (m : ℕ) (x : vassilievFiltration m) :
    symbolMap m x = expansionMap (x : LongWKnot →₀ ℚ) m :=
  rfl

/-- The term of degree `m` of the expansion vanishes on the next step of the Vassiliev
filtration. -/
theorem submoduleOf_le_ker_symbolMap (m : ℕ) :
    (vassilievFiltration (m + 1)).submoduleOf (vassilievFiltration m) ≤
      LinearMap.ker (symbolMap m) := by
  intro x hx
  rw [LinearMap.mem_ker, symbolMap_apply]
  exact expansionMap_apply_eq_zero_of_mem (Submodule.mem_comap.1 hx) (Nat.lt_succ_self m)

/-- The map induced by the expansion from the quotient of two consecutive steps of the
Vassiliev filtration to the part of degree `m` of the space of arrow diagrams. -/
noncomputable def grSymbolMap (m : ℕ) :
    (↥(vassilievFiltration m) ⧸
        (vassilievFiltration (m + 1)).submoduleOf (vassilievFiltration m)) →ₗ[ℚ]
      ↥(ArrowSpace.degreePart m) :=
  Submodule.liftQ _ (symbolMap m) (submoduleOf_le_ker_symbolMap m)

/-- The value of `grSymbolMap m` on the class of `x` is the term of degree `m` of the
expansion of `x`. -/
theorem grSymbolMap_mk (m : ℕ) (x : vassilievFiltration m) :
    grSymbolMap m (Submodule.Quotient.mk x) = expansionMap (x : LongWKnot →₀ ℚ) m :=
  rfl

/-- The map `grSymbolMap m` is onto: every arrow diagram of degree `m` is the term of degree
`m` of the expansion of the resolution of a singular diagram. -/
theorem grSymbolMap_surjective (m : ℕ) : Function.Surjective (grSymbolMap m) := by
  have key : ∀ z ∈ ArrowSpace.degreePart m, ∃ q, (grSymbolMap m q : ArrowSpace) = z := by
    intro z hz
    unfold ArrowSpace.degreePart at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, hD, rfl⟩ := hy
      obtain ⟨K, hK, hs⟩ := exists_singularDiagram_symbol D
      subst hD
      refine ⟨Submodule.Quotient.mk ⟨K.resolution,
        Submodule.subset_span ⟨K, by rw [hK], rfl⟩⟩, ?_⟩
      have h2 := (isExpansion_expansionMap K).2
      rw [hK, hs] at h2
      rw [grSymbolMap_mk]
      exact h2
    | zero => exact ⟨0, by rw [map_zero]; rfl⟩
    | add y z _ _ hy hz =>
      obtain ⟨q, rfl⟩ := hy
      obtain ⟨q', rfl⟩ := hz
      exact ⟨q + q', by rw [map_add]; rfl⟩
    | smul c y _ hy =>
      obtain ⟨q, rfl⟩ := hy
      exact ⟨c • q, by rw [map_smul]; rfl⟩
  intro z
  obtain ⟨q, hq⟩ := key z z.2
  exact ⟨q, Subtype.ext hq⟩

/-- The map `grSymbolMap m` is one to one: the map that sends an arrow diagram to the class
of the resolution of a singular diagram above it is a left inverse. -/
theorem grSymbolMap_injective (m : ℕ) : Function.Injective (grSymbolMap m) := by
  obtain ⟨ρ, hρ⟩ := exists_symbol_section m
  have key : ∀ (x : LongWKnot →₀ ℚ) (hx : x ∈ vassilievFiltration m),
      ρ (grSymbolMap m (Submodule.Quotient.mk ⟨x, hx⟩)) = Submodule.Quotient.mk ⟨x, hx⟩ := by
    intro x hx
    refine Submodule.span_induction
      (p := fun x hx => ρ (grSymbolMap m (Submodule.Quotient.mk ⟨x, hx⟩)) =
        Submodule.Quotient.mk ⟨x, hx⟩) ?_ ?_ ?_ ?_ hx
    · rintro y ⟨K, hK, rfl⟩
      by_cases hm : K.semivirtual.card = m
      · subst hm
        refine hρ K _ _ rfl ?_ rfl
        rw [grSymbolMap_mk]
        exact (isExpansion_expansionMap K).2
      · have h1 : K.resolution ∈ vassilievFiltration (m + 1) :=
          Submodule.subset_span ⟨K, lt_of_le_of_ne hK (Ne.symm hm), rfl⟩
        have h0 : (Submodule.Quotient.mk ⟨K.resolution, Submodule.subset_span ⟨K, hK, rfl⟩⟩ :
            ↥(vassilievFiltration m) ⧸
              (vassilievFiltration (m + 1)).submoduleOf (vassilievFiltration m)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 h1
        rw [h0, map_zero, map_zero]
    · exact (congrArg ρ (map_zero (grSymbolMap m))).trans (map_zero ρ)
    · intro y z hy hz ihy ihz
      have e : (Submodule.Quotient.mk ⟨y + z, Submodule.add_mem _ hy hz⟩ :
          ↥(vassilievFiltration m) ⧸
            (vassilievFiltration (m + 1)).submoduleOf (vassilievFiltration m)) =
          Submodule.Quotient.mk ⟨y, hy⟩ + Submodule.Quotient.mk ⟨z, hz⟩ := rfl
      rw [e, map_add, map_add, ihy, ihz]
    · intro c y hy ihy
      have e : (Submodule.Quotient.mk ⟨c • y, Submodule.smul_mem _ c hy⟩ :
          ↥(vassilievFiltration m) ⧸
            (vassilievFiltration (m + 1)).submoduleOf (vassilievFiltration m)) =
          c • Submodule.Quotient.mk ⟨y, hy⟩ := rfl
      rw [e, map_smul, map_smul, ihy]
  intro q q' h
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
  have h1 := key x.1 x.2
  have h2 := key x'.1 x'.2
  rw [← h1, ← h2]
  exact congrArg ρ h

/-- Every weight system integrates: a linear functional on the part of degree `m` of the space
of arrow diagrams is the `m`-th derivative of an invariant of type `m`, namely of its composite
with the term of degree `m` of the expansion. -/
theorem exists_invariant_of_weightSystem (m : ℕ) (W : ↥(ArrowSpace.degreePart m) →ₗ[ℚ] ℚ) :
    ∃ V : (LongWKnot →₀ ℚ) →ₗ[ℚ] ℚ,
      (∀ x ∈ vassilievFiltration (m + 1), V x = 0) ∧
        ∀ (K : SingularDiagram) (y : ArrowSpace.degreePart m),
          K.semivirtual.card = m → (y : ArrowSpace) = K.symbol → V K.resolution = W y := by
  refine ⟨W ∘ₗ ArrowSpace.Completion.term m ∘ₗ expansionMap, fun x hx => ?_, fun K y hK hy => ?_⟩
  · show W (expansionMap x m) = 0
    rw [expansionMap_apply_eq_zero_of_mem hx (Nat.lt_succ_self m), map_zero]
  · subst hK
    show W (expansionMap K.resolution K.semivirtual.card) = W y
    exact congrArg W (Subtype.ext ((isExpansion_expansionMap K).2.trans hy.symm))

end WKnot


end
