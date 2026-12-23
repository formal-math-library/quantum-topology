import Canon.WKnot.Word
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Lattice
import Mathlib.Data.Set.Function

/-!
# Words of arrow ends

Lemmas on words over `ι ⊕ ι` (`Sum.inl a` the tail and `Sum.inr a` the head of the arrow
`a`): tails and heads, valid words, renumbering and its independence of the names of the
arrows, exchanging two letters and deleting an arrow.
-/

namespace WKnot

open List

variable {ι κ : Type*}

/-! ### Tails and heads -/

@[simp] theorem arrowOf_inl (a : ι) : arrowOf (Sum.inl a : ι ⊕ ι) = a := rfl

@[simp] theorem arrowOf_inr (a : ι) : arrowOf (Sum.inr a : ι ⊕ ι) = a := rfl

@[simp] theorem tails_nil : tails ([] : List (ι ⊕ ι)) = [] := rfl

@[simp] theorem heads_nil : heads ([] : List (ι ⊕ ι)) = [] := rfl

@[simp] theorem tails_cons_inl (a : ι) (w : List (ι ⊕ ι)) :
    tails (Sum.inl a :: w) = a :: tails w := rfl

@[simp] theorem tails_cons_inr (a : ι) (w : List (ι ⊕ ι)) :
    tails (Sum.inr a :: w) = tails w := rfl

@[simp] theorem heads_cons_inl (a : ι) (w : List (ι ⊕ ι)) :
    heads (Sum.inl a :: w) = heads w := rfl

@[simp] theorem heads_cons_inr (a : ι) (w : List (ι ⊕ ι)) :
    heads (Sum.inr a :: w) = a :: heads w := rfl

@[simp] theorem tails_append (u v : List (ι ⊕ ι)) : tails (u ++ v) = tails u ++ tails v :=
  filterMap_append

@[simp] theorem heads_append (u v : List (ι ⊕ ι)) : heads (u ++ v) = heads u ++ heads v :=
  filterMap_append

@[simp] theorem mem_tails {a : ι} {w : List (ι ⊕ ι)} : a ∈ tails w ↔ Sum.inl a ∈ w := by
  simp [tails, Sum.getLeft?_eq_some_iff]

@[simp] theorem mem_heads {a : ι} {w : List (ι ⊕ ι)} : a ∈ heads w ↔ Sum.inr a ∈ w := by
  simp [heads, Sum.getRight?_eq_some_iff]

theorem tails_map (f : ι → κ) (w : List (ι ⊕ ι)) :
    tails (w.map (Sum.map f f)) = (tails w).map f := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [ih]

theorem heads_map (f : ι → κ) (w : List (ι ⊕ ι)) :
    heads (w.map (Sum.map f f)) = (heads w).map f := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [ih]

theorem tails_flatMap {α : Type*} (σ : α → List (ι ⊕ ι)) (l : List α) :
    tails (l.flatMap σ) = l.flatMap fun x => tails (σ x) :=
  filterMap_flatMap

theorem heads_flatMap {α : Type*} (σ : α → List (ι ⊕ ι)) (l : List α) :
    heads (l.flatMap σ) = l.flatMap fun x => heads (σ x) :=
  filterMap_flatMap

theorem tails_filter_arrowOf (p : ι → Bool) (w : List (ι ⊕ ι)) :
    tails (w.filter fun x => p (arrowOf x)) = (tails w).filter p := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl a => by_cases h : p a <;> simp [h, ih]
    | inr a => by_cases h : p a <;> simp [h, ih]

theorem heads_filter_arrowOf (p : ι → Bool) (w : List (ι ⊕ ι)) :
    heads (w.filter fun x => p (arrowOf x)) = (heads w).filter p := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x with
    | inl a => by_cases h : p a <;> simp [h, ih]
    | inr a => by_cases h : p a <;> simp [h, ih]

theorem Perm.tails {u v : List (ι ⊕ ι)} (h : u ~ v) : tails u ~ tails v :=
  h.filterMap _

theorem Perm.heads {u v : List (ι ⊕ ι)} (h : u ~ v) : heads u ~ heads v :=
  h.filterMap _

/-- A word is a rearrangement of its tails followed by its heads. -/
theorem perm_tails_heads (w : List (ι ⊕ ι)) :
    w ~ (tails w).map Sum.inl ++ (heads w).map Sum.inr := by
  induction w with
  | nil => exact Perm.refl _
  | cons x w ih =>
    cases x with
    | inl a => simpa using ih
    | inr a =>
      simp only [tails_cons_inr, heads_cons_inr, map_cons]
      exact (ih.cons _).trans perm_middle.symm

/-- A word has no repeated letter as soon as its tails and its heads have none. -/
theorem nodup_of_nodup_tails_heads {w : List (ι ⊕ ι)} (ht : (tails w).Nodup)
    (hh : (heads w).Nodup) : w.Nodup := by
  induction w with
  | nil => exact nodup_nil
  | cons x w ih =>
    cases x with
    | inl a =>
      simp only [tails_cons_inl, nodup_cons, heads_cons_inl, mem_tails] at ht hh ⊢
      exact ⟨ht.1, ih ht.2 hh⟩
    | inr a =>
      simp only [tails_cons_inr, nodup_cons, heads_cons_inr, mem_heads] at ht hh ⊢
      exact ⟨hh.1, ih ht hh.2⟩

/-! ### Valid words -/

/-- A word over `ι ⊕ ι` is valid when every arrow that occurs in it has exactly one tail
and one head: the tails are distinct and the heads are a rearrangement of the tails. -/
def Valid (w : List (ι ⊕ ι)) : Prop :=
  (tails w).Nodup ∧ (heads w).Perm (tails w)

theorem Valid.nodup_tails {w : List (ι ⊕ ι)} (h : Valid w) : (tails w).Nodup := h.1

theorem Valid.nodup_heads {w : List (ι ⊕ ι)} (h : Valid w) : (heads w).Nodup :=
  h.2.nodup_iff.2 h.1

theorem Valid.nodup {w : List (ι ⊕ ι)} (h : Valid w) : w.Nodup :=
  nodup_of_nodup_tails_heads h.1 h.nodup_heads

theorem Valid.inr_mem_iff {w : List (ι ⊕ ι)} (h : Valid w) {a : ι} :
    Sum.inr a ∈ w ↔ Sum.inl a ∈ w := by
  rw [← mem_heads, ← mem_tails, h.2.mem_iff]

theorem valid_nil : Valid ([] : List (ι ⊕ ι)) := ⟨nodup_nil, Perm.refl _⟩

theorem Valid.perm {u v : List (ι ⊕ ι)} (h : Valid u) (p : u ~ v) : Valid v :=
  ⟨(Perm.tails p).nodup_iff.1 h.1, (Perm.heads p).symm.trans (h.2.trans (Perm.tails p))⟩

theorem Valid.filter {w : List (ι ⊕ ι)} (h : Valid w) (p : ι → Bool) :
    Valid (w.filter fun x => p (arrowOf x)) := by
  refine ⟨?_, ?_⟩
  · rw [tails_filter_arrowOf]; exact h.1.filter _
  · rw [tails_filter_arrowOf, heads_filter_arrowOf]; exact h.2.filter _

theorem Valid.map {w : List (ι ⊕ ι)} (h : Valid w) {f : ι → κ}
    (hf : ∀ a ∈ tails w, ∀ b ∈ tails w, f a = f b → a = b) :
    Valid (w.map (Sum.map f f)) := by
  refine ⟨?_, ?_⟩
  · rw [tails_map]; exact h.1.map_on hf
  · rw [tails_map, heads_map]; exact h.2.map f

/-- The arrows that occur in a word, with a tail or with a head. -/
def arrows (w : List (ι ⊕ ι)) : Set ι :=
  {a | Sum.inl a ∈ w ∨ Sum.inr a ∈ w}

theorem arrowOf_mem_arrows {w : List (ι ⊕ ι)} {x : ι ⊕ ι} (hx : x ∈ w) : arrowOf x ∈ arrows w := by
  cases x with
  | inl a => exact Or.inl hx
  | inr a => exact Or.inr hx

theorem mem_arrows_of_mem_tails {w : List (ι ⊕ ι)} {a : ι} (h : a ∈ tails w) : a ∈ arrows w :=
  Or.inl (mem_tails.1 h)

theorem Valid.mem_arrows_iff {w : List (ι ⊕ ι)} (h : Valid w) {a : ι} :
    a ∈ arrows w ↔ a ∈ tails w := by
  simp only [arrows, Set.mem_ofPred_eq, h.inr_mem_iff, or_self, mem_tails]

theorem arrows_map_subset (f : ι → κ) (w : List (ι ⊕ ι)) :
    arrows (w.map (Sum.map f f)) ⊆ f '' arrows w := by
  rintro b (hb | hb)
  · obtain ⟨x, hx, hxb⟩ := List.mem_map.1 hb
    cases x with
    | inl a => exact ⟨a, Or.inl hx, by simpa using hxb⟩
    | inr a => simp at hxb
  · obtain ⟨x, hx, hxb⟩ := List.mem_map.1 hb
    cases x with
    | inl a => simp at hxb
    | inr a => exact ⟨a, Or.inr hx, by simpa using hxb⟩

theorem Valid.map_injOn {w : List (ι ⊕ ι)} (h : Valid w) {f : ι → κ}
    (hf : Set.InjOn f (arrows w)) : Valid (w.map (Sum.map f f)) :=
  h.map fun _ ha _ hb e => hf (mem_arrows_of_mem_tails ha) (mem_arrows_of_mem_tails hb) e

/-! ### Renumbering -/

section Renumber

theorem idxOf_map_of_injOn [BEq ι] [LawfulBEq ι] [BEq κ] [LawfulBEq κ] {f : ι → κ} {l : List ι}
    {a : ι} (hf : ∀ b ∈ l, f a = f b → a = b) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [map_cons]
    by_cases hab : a = b
    · subst hab; rw [idxOf_cons_self, idxOf_cons_self]
    · have h1 : f b ≠ f a := fun e => hab (hf b mem_cons_self e.symm)
      have h2 : b ≠ a := fun e => hab e.symm
      rw [idxOf_cons_ne _ h1, idxOf_cons_ne _ h2, ih fun c hc => hf c (mem_cons_of_mem _ hc)]

theorem map_idxOf_eq_range_iff [BEq ι] [LawfulBEq ι] {l : List ι} :
    l.map (fun a => l.idxOf a) = List.range l.length ↔ l.Nodup := by
  constructor
  · intro h
    have : (l.map fun a => l.idxOf a).Nodup := h ▸ nodup_range
    exact Nodup.of_map _ this
  · intro h
    refine ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp [h.idxOf_getElem]

/-- A list whose ranks in a list without repetitions are a rearrangement of the ranks of
that list is a rearrangement of it. -/
theorem perm_of_map_idxOf_perm [BEq ι] [LawfulBEq ι] {l m : List ι} (hl : l.Nodup)
    (h : (m.map fun a => l.idxOf a) ~ (l.map fun a => l.idxOf a)) : m ~ l := by
  have hmem : ∀ a ∈ m, a ∈ l := by
    intro a ha
    have : l.idxOf a ∈ l.map fun a => l.idxOf a := h.mem_iff.1 (mem_map_of_mem ha)
    rw [map_idxOf_eq_range_iff.2 hl, List.mem_range] at this
    exact idxOf_lt_length_iff.1 this
  have h' := h.map fun i => l[i]?
  rw [map_map, map_map] at h'
  have e1 : m.map ((fun i => l[i]?) ∘ fun a => l.idxOf a) = m.map some :=
    map_congr_left fun a ha => by simp [getElem?_idxOf (hmem a ha)]
  have e2 : l.map ((fun i => l[i]?) ∘ fun a => l.idxOf a) = l.map some :=
    map_congr_left fun a ha => by simp [getElem?_idxOf ha]
  rw [e1, e2] at h'
  exact (map_perm_map_iff (Option.some_injective _)).1 h'

variable [DecidableEq ι] [DecidableEq κ]

theorem renumber_eq_map (w : List (ι ⊕ ι)) :
    renumber w = w.map (Sum.map (fun a => (tails w).idxOf a) fun a => (tails w).idxOf a) :=
  rfl

/-- Renaming the arrows of a word injectively does not change its renumbering. -/
theorem renumber_map (f : ι → κ) (w : List (ι ⊕ ι)) (hf : Set.InjOn f (arrows w)) :
    renumber (w.map (Sum.map f f)) = renumber w := by
  rw [renumber_eq_map, renumber_eq_map, tails_map, map_map]
  refine map_congr_left fun x hx => ?_
  have key : ∀ a ∈ arrows w, ((tails w).map f).idxOf (f a) = (tails w).idxOf a := fun a ha =>
    idxOf_map_of_injOn fun b hb e => hf ha (mem_arrows_of_mem_tails hb) e
  cases x with
  | inl a => simp [key a (Or.inl hx)]
  | inr a => simp [key a (Or.inr hx)]

theorem tails_renumber (w : List (ι ⊕ ι)) :
    tails (renumber w) = (tails w).map fun a => (tails w).idxOf a := by
  rw [renumber_eq_map, tails_map]

theorem heads_renumber (w : List (ι ⊕ ι)) :
    heads (renumber w) = (heads w).map fun a => (tails w).idxOf a := by
  rw [renumber_eq_map, heads_map]

/-- The tails of the renumbering of a word are numbered `0, 1, …` in order and its heads are
a rearrangement of its tails exactly when the word is valid. -/
theorem renumber_isArrowWord_iff {w : List (ι ⊕ ι)} :
    (tails (renumber w) = List.range (tails (renumber w)).length ∧
      (heads (renumber w)).Perm (tails (renumber w))) ↔ Valid w := by
  unfold Valid
  rw [tails_renumber, heads_renumber, length_map, map_idxOf_eq_range_iff]
  exact and_congr_right fun hnd => ⟨perm_of_map_idxOf_perm hnd, fun h => h.map _⟩

theorem renumber_injOn {w : List (ι ⊕ ι)} (h : Valid w) :
    Set.InjOn (fun a => (tails w).idxOf a) (arrows w) := by
  intro a ha b hb e
  exact (idxOf_inj (h.mem_arrows_iff.1 ha)).1 e

theorem idxOf_range {n a : ℕ} (h : a < n) : (List.range n).idxOf a = a := by
  have := nodup_range.idxOf_getElem (xs := List.range n) a (by simpa using h)
  simpa using this

end Renumber

/-- A valid word whose tails are numbered `0, 1, …` in order is its own renumbering. -/
theorem renumber_eq_self {w : List (ℕ ⊕ ℕ)} (h : tails w = List.range (tails w).length)
    (hp : (heads w).Perm (tails w)) : renumber w = w := by
  rw [renumber_eq_map]
  conv_rhs => rw [← List.map_id w]
  refine map_congr_left fun x hx => ?_
  have key : ∀ a ∈ tails w, (tails w).idxOf a = a := by
    intro a ha
    rw [h] at ha ⊢
    exact idxOf_range (List.mem_range.1 ha)
  cases x with
  | inl a => simp [key a (mem_tails.2 hx)]
  | inr a => simp [key a (hp.mem_iff.1 (mem_heads.2 hx))]

theorem arrows_perm {u v : List (ι ⊕ ι)} (h : u ~ v) : arrows u = arrows v := by
  ext a
  simp only [arrows, Set.mem_ofPred_eq, h.mem_iff]

theorem arrows_filter_subset (p : ι ⊕ ι → Bool) (w : List (ι ⊕ ι)) :
    arrows (w.filter p) ⊆ arrows w := by
  rintro a (h | h)
  · exact Or.inl (List.mem_of_mem_filter h)
  · exact Or.inr (List.mem_of_mem_filter h)

/-- `Sum.map f f` is injective on the letters of a word on whose arrows `f` is injective. -/
theorem map_letter_injOn {f : ι → κ} {w : List (ι ⊕ ι)} (hf : Set.InjOn f (arrows w))
    {x y : ι ⊕ ι} (hx : x ∈ w) (hy : y ∈ w) (h : Sum.map f f x = Sum.map f f y) : x = y := by
  cases x with
  | inl a =>
    cases y with
    | inl b => simp only [Sum.map_inl, Sum.inl.injEq] at h; rw [hf (Or.inl hx) (Or.inl hy) h]
    | inr b => simp at h
  | inr a =>
    cases y with
    | inl b => simp at h
    | inr b => simp only [Sum.map_inr, Sum.inr.injEq] at h; rw [hf (Or.inr hx) (Or.inr hy) h]

/-! ### Renumbering signed words -/

section RenumberSigned

variable [DecidableEq ι] [DecidableEq κ]

theorem renumberSigned_eq_map (w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) :
    renumberSigned w = w.map (Sum.map (fun a => ((tails w).idxOf a, a.2))
      fun a => ((tails w).idxOf a, a.2)) :=
  rfl

theorem tails_renumberSigned (w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) :
    tails (renumberSigned w) = (tails w).map fun a => ((tails w).idxOf a, a.2) := by
  rw [renumberSigned_eq_map, tails_map]

theorem heads_renumberSigned (w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) :
    heads (renumberSigned w) = (heads w).map fun a => ((tails w).idxOf a, a.2) := by
  rw [renumberSigned_eq_map, heads_map]

/-- The tails of the renumbering of a signed word are numbered `0, 1, …` in order and its
heads are a rearrangement of its tails exactly when the word is valid. -/
theorem renumberSigned_isGaussWord_iff {w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} :
    ((tails (renumberSigned w)).map Prod.fst = List.range (tails (renumberSigned w)).length ∧
      (heads (renumberSigned w)).Perm (tails (renumberSigned w))) ↔ Valid w := by
  unfold Valid
  rw [tails_renumberSigned, heads_renumberSigned, length_map, map_map]
  have : (Prod.fst ∘ fun a : ι × ℤˣ => ((tails w).idxOf a, a.2)) = fun a => (tails w).idxOf a :=
    rfl
  rw [this, map_idxOf_eq_range_iff]
  refine and_congr_right fun hnd => ⟨fun h => ?_, fun h => h.map _⟩
  refine perm_of_map_idxOf_perm hnd ?_
  have h' := h.map Prod.fst
  rwa [map_map, map_map, this] at h'

theorem renumberSigned_injOn {w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (h : Valid w) :
    Set.InjOn (fun a : ι × ℤˣ => ((tails w).idxOf a, a.2)) (arrows w) := by
  intro a ha b hb e
  exact (idxOf_inj (h.mem_arrows_iff.1 ha)).1 (congrArg Prod.fst e)

/-- Renaming the arrows of a signed word injectively, keeping the signs, does not change its
renumbering. -/
theorem renumberSigned_map (f : ι × ℤˣ → κ × ℤˣ) (hs : ∀ a, (f a).2 = a.2)
    (w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))) (hf : Set.InjOn f (arrows w)) :
    renumberSigned (w.map (Sum.map f f)) = renumberSigned w := by
  rw [renumberSigned_eq_map, renumberSigned_eq_map, tails_map, map_map]
  refine map_congr_left fun x hx => ?_
  have key : ∀ a ∈ arrows w, ((tails w).map f).idxOf (f a) = (tails w).idxOf a := fun a ha =>
    idxOf_map_of_injOn fun b hb e => hf ha (mem_arrows_of_mem_tails hb) e
  cases x with
  | inl a => simp [key a (Or.inl hx), hs]
  | inr a => simp [key a (Or.inr hx), hs]

/-- In a word whose tails carry the numbers `0, 1, …` in order, the rank of a tail is its
number. -/
theorem idxOf_tails_of_map_fst_eq_range {w : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))}
    (h : (tails w).map Prod.fst = List.range (tails w).length) {a : ℕ × ℤˣ} (ha : a ∈ tails w) :
    (tails w).idxOf a = a.1 := by
  have hlt : (tails w).idxOf a < (tails w).length := idxOf_lt_length_iff.2 ha
  have h1 : ((tails w).map Prod.fst)[(tails w).idxOf a]'(by simpa using hlt) = a.1 := by
    rw [getElem_map, getElem_idxOf hlt]
  have h2 : (List.range (tails w).length)[(tails w).idxOf a]'(by simpa using hlt) =
      (tails w).idxOf a := by simp
  rw [← h2, ← h1]
  congr 1
  exact h.symm

/-- A valid signed word whose tails carry the numbers `0, 1, …` in order is its own
renumbering. -/
theorem renumberSigned_eq_self {w : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))}
    (h : (tails w).map Prod.fst = List.range (tails w).length) (hp : (heads w).Perm (tails w)) :
    renumberSigned w = w := by
  rw [renumberSigned_eq_map]
  conv_rhs => rw [← List.map_id w]
  refine map_congr_left fun x hx => ?_
  cases x with
  | inl a => simp [idxOf_tails_of_map_fst_eq_range h (mem_tails.2 hx)]
  | inr a => simp [idxOf_tails_of_map_fst_eq_range h (hp.mem_iff.1 (mem_heads.2 hx))]

theorem valid_of_map_fst_eq_range {w : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))}
    (h : (tails w).map Prod.fst = List.range (tails w).length) (hp : (heads w).Perm (tails w)) :
    Valid w :=
  ⟨Nodup.of_map _ (h ▸ nodup_range), hp⟩

end RenumberSigned

theorem valid_of_tails_eq_range {w : List (ℕ ⊕ ℕ)}
    (h : tails w = List.range (tails w).length) (hp : (heads w).Perm (tails w)) : Valid w :=
  ⟨h ▸ nodup_range, hp⟩

/-! ### Exchanging and deleting letters -/

section Operations

variable [DecidableEq ι] [DecidableEq κ]

theorem pair_infix_iff {α : Type*} {x y : α} {w : List α} :
    [x, y] <:+: w ↔ ∃ u v, w = u ++ x :: y :: v := by
  constructor
  · rintro ⟨u, v, rfl⟩
    exact ⟨u, v, by simp⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨u, v, by simp⟩

theorem swapLetters_append (x y : ι ⊕ ι) (u v : List (ι ⊕ ι)) :
    swapLetters x y (u ++ v) = swapLetters x y u ++ swapLetters x y v :=
  map_append

theorem swapLetters_of_not_mem {x y : ι ⊕ ι} {u : List (ι ⊕ ι)} (hx : x ∉ u) (hy : y ∉ u) :
    swapLetters x y u = u := by
  unfold swapLetters
  conv_rhs => rw [← List.map_id u]
  refine map_congr_left fun z hz => ?_
  exact Equiv.swap_apply_of_ne_of_ne (fun e => hx (e ▸ hz)) (fun e => hy (e ▸ hz))

/-- Exchanging two consecutive letters that occur nowhere else. -/
theorem swapLetters_pair {x y : ι ⊕ ι} {u v : List (ι ⊕ ι)} (hxu : x ∉ u) (hyu : y ∉ u)
    (hxv : x ∉ v) (hyv : y ∉ v) :
    swapLetters x y (u ++ x :: y :: v) = u ++ y :: x :: v := by
  rw [swapLetters_append, swapLetters_of_not_mem hxu hyu]
  change u ++ (Equiv.swap x y x :: Equiv.swap x y y :: swapLetters x y v) = _
  rw [swapLetters_of_not_mem hxv hyv, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem nodup_pair {α : Type*} {x y : α} {u v : List α} (h : (u ++ x :: y :: v).Nodup) :
    x ∉ u ∧ y ∉ u ∧ x ∉ v ∧ y ∉ v ∧ x ≠ y := by
  rw [nodup_append] at h
  obtain ⟨-, h2, h3⟩ := h
  rw [nodup_cons, nodup_cons] at h2
  refine ⟨fun hx => h3 x hx x mem_cons_self rfl,
    fun hy => h3 y hy y (mem_cons_of_mem _ mem_cons_self) rfl,
    fun hx => h2.1 (mem_cons_of_mem _ hx), h2.2.1, fun e => h2.1 (e ▸ mem_cons_self)⟩

theorem swapLetters_map {f : ι → κ} {w : List (ι ⊕ ι)} (hf : Set.InjOn f (arrows w))
    {x y : ι ⊕ ι} (hx : x ∈ w) (hy : y ∈ w) :
    swapLetters (Sum.map f f x) (Sum.map f f y) (w.map (Sum.map f f)) =
      (swapLetters x y w).map (Sum.map f f) := by
  unfold swapLetters
  rw [map_map, map_map]
  refine map_congr_left fun z hz => ?_
  simp only [Function.comp_apply]
  by_cases hzx : z = x
  · subst hzx; simp
  by_cases hzy : z = y
  · subst hzy; simp
  rw [Equiv.swap_apply_of_ne_of_ne hzx hzy, Equiv.swap_apply_of_ne_of_ne]
  · exact fun e => hzx (map_letter_injOn hf hz hx e)
  · exact fun e => hzy (map_letter_injOn hf hz hy e)

theorem deleteArrow_map {f : ι → κ} {w : List (ι ⊕ ι)} (hf : Set.InjOn f (arrows w))
    {a : ι} (ha : a ∈ arrows w) :
    deleteArrow (f a) (w.map (Sum.map f f)) = (deleteArrow a w).map (Sum.map f f) := by
  unfold deleteArrow
  rw [filter_map]
  congr 1
  refine filter_congr fun x hx => ?_
  have : arrowOf (Sum.map f f x) = f (arrowOf x) := by cases x <;> rfl
  simp only [Function.comp_apply, this, ne_eq, decide_eq_decide, not_iff_not]
  exact ⟨fun e => hf (arrowOf_mem_arrows hx) ha e, fun e => by rw [e]⟩

theorem deleteArrow_eq_filter (a : ι) (w : List (ι ⊕ ι)) :
    deleteArrow a w = w.filter fun x => (fun b => decide (b ≠ a)) (arrowOf x) := rfl

theorem Valid.deleteArrow {w : List (ι ⊕ ι)} (h : Valid w) (a : ι) : Valid (deleteArrow a w) :=
  h.filter fun b => decide (b ≠ a)

theorem tails_deleteArrow (a : ι) (w : List (ι ⊕ ι)) :
    tails (deleteArrow a w) = (tails w).filter fun b => b ≠ a :=
  tails_filter_arrowOf (fun b => decide (b ≠ a)) w

theorem deleteArrow_append (a : ι) (u v : List (ι ⊕ ι)) :
    deleteArrow a (u ++ v) = deleteArrow a u ++ deleteArrow a v :=
  filter_append ..

theorem deleteArrow_of_not_mem {a : ι} {u : List (ι ⊕ ι)} (h : a ∉ arrows u) :
    deleteArrow a u = u := by
  unfold deleteArrow
  rw [filter_eq_self]
  intro x hx
  have : arrowOf x ≠ a := fun e => h (e ▸ arrowOf_mem_arrows hx)
  simpa using this

/-- Exchanging two letters of a word without repetitions rearranges the word. -/
theorem swapLetters_perm {x y : ι ⊕ ι} {w : List (ι ⊕ ι)} (hx : x ∈ w) (hy : y ∈ w)
    (hw : w.Nodup) : swapLetters x y w ~ w := by
  unfold swapLetters
  rw [perm_ext_iff_of_nodup (hw.map (Equiv.swap x y).injective) hw]
  intro z
  rw [mem_map]
  constructor
  · rintro ⟨z', hz', rfl⟩
    by_cases h1 : z' = x
    · subst h1; simpa using hy
    by_cases h2 : z' = y
    · subst h2; simpa using hx
    rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · intro hz
    refine ⟨Equiv.swap x y z, ?_, by simp⟩
    by_cases h1 : z = x
    · subst h1; simpa using hy
    by_cases h2 : z = y
    · subst h2; simpa using hx
    rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem Valid.swapLetters {w : List (ι ⊕ ι)} (h : Valid w) {x y : ι ⊕ ι} (hx : x ∈ w)
    (hy : y ∈ w) : Valid (swapLetters x y w) :=
  h.perm (swapLetters_perm hx hy h.nodup).symm

/-- The exchange of letters of a third Reidemeister move rearranges a valid word. -/
theorem triangleSwap_perm {w : List (ι ⊕ ι)} (h : Valid w) {a b c : ι} (ha : a ∈ tails w)
    (hb : b ∈ tails w) (hc : c ∈ tails w) : triangleSwap a b c w ~ w := by
  have ha' := mem_tails.1 ha
  have hb' := mem_tails.1 hb
  have hc' := mem_tails.1 hc
  have p1 : swapLetters (Sum.inr b) (Sum.inr c) w ~ w :=
    swapLetters_perm (h.inr_mem_iff.2 hb') (h.inr_mem_iff.2 hc') h.nodup
  have p2 : swapLetters (Sum.inr a) (Sum.inl c) (swapLetters (Sum.inr b) (Sum.inr c) w) ~
      swapLetters (Sum.inr b) (Sum.inr c) w :=
    swapLetters_perm (p1.mem_iff.2 (h.inr_mem_iff.2 ha')) (p1.mem_iff.2 hc')
      (p1.nodup_iff.2 h.nodup)
  have p3 : triangleSwap a b c w ~
      swapLetters (Sum.inr a) (Sum.inl c) (swapLetters (Sum.inr b) (Sum.inr c) w) :=
    swapLetters_perm ((p2.trans p1).mem_iff.2 ha') ((p2.trans p1).mem_iff.2 hb')
      ((p2.trans p1).nodup_iff.2 h.nodup)
  exact p3.trans (p2.trans p1)

theorem Valid.triangleSwap {w : List (ι ⊕ ι)} (h : Valid w) {a b c : ι} (ha : a ∈ tails w)
    (hb : b ∈ tails w) (hc : c ∈ tails w) : Valid (triangleSwap a b c w) :=
  h.perm (triangleSwap_perm h ha hb hc).symm

end Operations

end WKnot
