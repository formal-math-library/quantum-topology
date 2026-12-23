import Canon.Lemmas.WKnot.ArrowClass
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Canon.Lemmas.WKnot.ExpSum

/-!
# The third Reidemeister move for the expansion by cabling

* Frames with three sites, and the linear map from the free algebra on three kinds of arrows
  to the space of arrow diagrams that fills the sites (`WKnot.exists_triangleMap`).
* The sum over the cablings of the three arrows of a third Reidemeister move is the same
  before and after the move (`WKnot.expSum_cable_triangleSwap`).
-/

section

/-!
## Three strands in a frame: the map from the free algebra on three kinds of arrows

A frame is a word of arrow ends with three marked sites, one on each of three parallel
strands. A list of arrows of three kinds (from the strand `0` to the strand `1`, from `0` to
`2`, from `1` to `2`) fills the sites: the site of a strand receives, in the order of the
list, the ends that the arrows have on this strand. This file shows that the class of the
filled frame in the space of arrow diagrams depends on the kinds of the arrows only, and that
it defines a linear map on the free algebra on three generators in which, in every context,
the first two generators commute (TC) and their sum commutes with the third (6T and TC).
-/

namespace WKnot

open List

variable {κ : Type*} [DecidableEq κ]

/-- The ends on the strand `i` of an arrow `p = (kind, tag)` between three strands: an arrow
of kind `0` runs from the strand `0` to the strand `1`, an arrow of kind `1` from the strand
`0` to the strand `2`, an arrow of kind `2` from the strand `1` to the strand `2`. -/
def triEnds (i : Fin 3) (p : Fin 3 × ℕ) : List ((Fin 3 × ℕ) ⊕ (Fin 3 × ℕ)) :=
  if p.1 = 0 then (if i = 0 then [Sum.inl p] else if i = 1 then [Sum.inr p] else [])
  else if p.1 = 1 then (if i = 0 then [Sum.inl p] else if i = 2 then [Sum.inr p] else [])
  else (if i = 1 then [Sum.inl p] else if i = 2 then [Sum.inr p] else [])

/-- The word of a frame `f` with three sites `Sum.inr 0`, `Sum.inr 1`, `Sum.inr 2`, in which
the site `i` is filled with the ends on the strand `i` of the arrows of the list `m`, in the
order of `m`. The letters of the frame keep their names under `Sum.inl`, the arrows of `m`
are named by `Sum.inr`. -/
def triWord (f : List ((κ ⊕ κ) ⊕ Fin 3)) (m : List (Fin 3 × ℕ)) :
    List ((κ ⊕ (Fin 3 × ℕ)) ⊕ (κ ⊕ (Fin 3 × ℕ))) :=
  f.flatMap (Sum.elim (fun l => [Sum.map Sum.inl Sum.inl l])
    fun i => (m.flatMap (triEnds i)).map (Sum.map Sum.inr Sum.inr))

/-- The generator of kind `i` of the free algebra on three kinds of arrows. -/
noncomputable def triGen (i : Fin 3) : MonoidAlgebra ℚ (FreeMonoid (Fin 3)) :=
  MonoidAlgebra.of ℚ (FreeMonoid (Fin 3)) (FreeMonoid.of i)

/-! ### Frames with three sites filled by arbitrary words -/

section Fill

variable {τ τ' : Type*}

/-- The word of a frame `f` whose three sites are filled with the words `s 0`, `s 1`, `s 2`:
the letters of the frame keep their names under `Sum.inl`, the arrows of the words `s i` are
named by `Sum.inr`. -/
def fillFrame (f : List ((κ ⊕ κ) ⊕ Fin 3)) (s : Fin 3 → List (τ ⊕ τ)) :
    List ((κ ⊕ τ) ⊕ (κ ⊕ τ)) :=
  f.flatMap (Sum.elim (fun l => [Sum.map Sum.inl Sum.inl l])
    fun i => (s i).map (Sum.map Sum.inr Sum.inr))

omit [DecidableEq κ] in
/-- The frame filled with a list of arrows is the frame whose site `i` is filled with the
ends of the arrows on the strand `i`. -/
theorem triWord_eq_fillFrame (f : List ((κ ⊕ κ) ⊕ Fin 3)) (m : List (Fin 3 × ℕ)) :
    triWord f m = fillFrame f fun i => m.flatMap (triEnds i) := rfl

omit [DecidableEq κ] in
/-- Renaming the arrows of the words that fill the sites. -/
theorem fillFrame_map (f : List ((κ ⊕ κ) ⊕ Fin 3)) (s : Fin 3 → List (τ ⊕ τ)) (g : τ → τ') :
    (fillFrame f s).map (Sum.map (Sum.map id g) (Sum.map id g)) =
      fillFrame f fun i => (s i).map (Sum.map g g) := by
  unfold fillFrame
  rw [map_flatMap]
  refine flatMap_congr fun x _ => ?_
  rcases x with (l | l) | i
  · rfl
  · rfl
  · simp only [Sum.elim_inr, map_map]
    refine map_congr_left fun z _ => ?_
    cases z <;> rfl

/-- Deleting an arrow of the words that fill the sites. -/
theorem deleteArrow_fillFrame [DecidableEq τ] (f : List ((κ ⊕ κ) ⊕ Fin 3))
    (s : Fin 3 → List (τ ⊕ τ)) (t : τ) :
    deleteArrow (Sum.inr t) (fillFrame f s) = fillFrame f fun i => deleteArrow t (s i) := by
  unfold fillFrame deleteArrow
  rw [filter_flatMap]
  refine flatMap_congr fun x _ => ?_
  rcases x with (l | l) | i
  · simp [arrowOf]
  · simp [arrowOf]
  · simp only [Sum.elim_inr, filter_map]
    congr 1
    refine filter_congr fun z _ => ?_
    rcases z with a | a <;> by_cases h : a = t <;> simp [arrowOf, h]

/-- Exchanging two letters of the words that fill the sites. -/
theorem swapLetters_fillFrame [DecidableEq τ] (f : List ((κ ⊕ κ) ⊕ Fin 3))
    (s : Fin 3 → List (τ ⊕ τ)) (x y : τ ⊕ τ) :
    swapLetters (Sum.map Sum.inr Sum.inr x) (Sum.map Sum.inr Sum.inr y) (fillFrame f s) =
      fillFrame f fun i => swapLetters x y (s i) := by
  have hinj : Function.Injective (Sum.map (Sum.inr : τ → κ ⊕ τ) (Sum.inr : τ → κ ⊕ τ)) :=
    Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩
  unfold fillFrame swapLetters
  rw [map_flatMap]
  refine flatMap_congr fun z _ => ?_
  rcases z with l | i
  · simp only [Sum.elim_inl, map_cons, map_nil, cons.injEq, and_true]
    exact Equiv.swap_apply_of_ne_of_ne (map_inl_ne_map_inr l x) (map_inl_ne_map_inr l y)
  · simp only [Sum.elim_inr, map_map]
    exact map_congr_left fun z _ => hinj.swap_apply x y z

omit [DecidableEq κ] in
/-- A list over a sum type is a rearrangement of its left entries followed by its right
entries. -/
theorem perm_lefts_rights {α β : Type*} (l : List (α ⊕ β)) :
    l ~ (l.filterMap Sum.getLeft?).map Sum.inl ++ (l.filterMap Sum.getRight?).map Sum.inr := by
  induction l with
  | nil => exact Perm.refl _
  | cons x l ih =>
    cases x with
    | inl a =>
      simp only [filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, map_cons, cons_append]
      exact ih.cons _
    | inr b =>
      simp only [filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, map_cons]
      exact (ih.cons _).trans perm_middle.symm

omit [DecidableEq κ] in
/-- A filled frame is a rearrangement of the letters of the frame followed by the three
words that fill the sites. -/
theorem fillFrame_perm {f : List ((κ ⊕ κ) ⊕ Fin 3)}
    (hs : (f.filterMap Sum.getRight?).Perm [0, 1, 2]) (s : Fin 3 → List (τ ⊕ τ)) :
    fillFrame f s ~ (f.filterMap Sum.getLeft?).map (Sum.map Sum.inl Sum.inl) ++
      (s 0 ++ s 1 ++ s 2).map (Sum.map Sum.inr Sum.inr) := by
  unfold fillFrame
  refine ((perm_lefts_rights f).flatMap_right _).trans ?_
  rw [flatMap_append, flatMap_map, flatMap_map]
  refine Perm.append ?_ ?_
  · simp only [Sum.elim_inl]
    rw [← map_eq_flatMap]
  · refine (hs.flatMap_right _).trans ?_
    simp

omit [DecidableEq κ] in
/-- A frame with valid letters and three sites, filled with three words whose juxtaposition
is valid, is a valid word. -/
theorem valid_fillFrame {f : List ((κ ⊕ κ) ⊕ Fin 3)} (hf : Valid (f.filterMap Sum.getLeft?))
    (hs : (f.filterMap Sum.getRight?).Perm [0, 1, 2]) {s : Fin 3 → List (τ ⊕ τ)}
    (h : Valid (s 0 ++ s 1 ++ s 2)) : Valid (fillFrame f s) :=
  (valid_append_map hf h).perm (fillFrame_perm hs s).symm

omit [DecidableEq κ] in
/-- Two consecutive letters of the word at a site are consecutive in the filled frame. -/
theorem infix_fillFrame {f : List ((κ ⊕ κ) ⊕ Fin 3)} {s : Fin 3 → List (τ ⊕ τ)} {i : Fin 3}
    (hi : Sum.inr i ∈ f) {x y : τ ⊕ τ} (h : [x, y] <:+: s i) :
    [Sum.map Sum.inr Sum.inr x, Sum.map Sum.inr Sum.inr y] <:+: fillFrame f s := by
  obtain ⟨f1, f2, rfl⟩ := append_of_mem hi
  obtain ⟨u, v, e⟩ := pair_infix_iff.1 h
  refine pair_infix_iff.2 ⟨fillFrame f1 s ++ u.map (Sum.map Sum.inr Sum.inr),
    v.map (Sum.map Sum.inr Sum.inr) ++ fillFrame f2 s, ?_⟩
  simp [fillFrame, e]

omit [DecidableEq κ] in
/-- An arrow named by `Sum.inr` in a filled frame is an arrow of one of the words that fill
the sites. -/
theorem exists_mem_arrows_of_fillFrame {f : List ((κ ⊕ κ) ⊕ Fin 3)}
    {s : Fin 3 → List (τ ⊕ τ)} {t : τ} (h : Sum.inr t ∈ arrows (fillFrame f s)) :
    ∃ i, t ∈ arrows (s i) := by
  have h' : Sum.inl (Sum.inr t) ∈ fillFrame f s ∨ Sum.inr (Sum.inr t) ∈ fillFrame f s := h
  simp only [fillFrame, mem_flatMap] at h'
  rcases h' with ⟨z, -, hz⟩ | ⟨z, -, hz⟩
  · rcases z with l | i
    · cases l <;> simp at hz
    · simp only [Sum.elim_inr, List.mem_map] at hz
      obtain ⟨w, hw, e⟩ := hz
      cases w with
      | inl a =>
        simp only [Sum.map_inl, Sum.inl.injEq, Sum.inr.injEq] at e
        exact ⟨i, Or.inl (e ▸ hw)⟩
      | inr a => simp at e
  · rcases z with l | i
    · cases l <;> simp at hz
    · simp only [Sum.elim_inr, List.mem_map] at hz
      obtain ⟨w, hw, e⟩ := hz
      cases w with
      | inl a => simp at e
      | inr a =>
        simp only [Sum.map_inr, Sum.inr.injEq] at e
        exact ⟨i, Or.inr (e ▸ hw)⟩

/-- The class of a filled frame does not change when the arrows of the words that fill the
sites are renamed injectively. -/
theorem ofWord_fillFrame_map [DecidableEq τ] [DecidableEq τ'] (f : List ((κ ⊕ κ) ⊕ Fin 3))
    {s : Fin 3 → List (τ ⊕ τ)} {g : τ → τ'} {S : Set τ} (hS : ∀ i, arrows (s i) ⊆ S)
    (hg : Set.InjOn g S) :
    ArrowSpace.ofWord (fillFrame f fun i => (s i).map (Sum.map g g)) =
      ArrowSpace.ofWord (fillFrame f s) := by
  rw [← fillFrame_map, ArrowSpace.ofWord_map]
  intro a ha b hb e
  rcases a with k | t <;> rcases b with k' | t'
  · simpa using e
  · simp at e
  · simp at e
  · obtain ⟨i, hi⟩ := exists_mem_arrows_of_fillFrame ha
    obtain ⟨j, hj⟩ := exists_mem_arrows_of_fillFrame hb
    simp only [Sum.map_inr, Sum.inr.injEq] at e
    rw [hg (hS i hi) (hS j hj) e]

end Fill

/-! ### Sites filled with the ends of arrows of three kinds -/

/-- The ends of an arrow on a strand are letters of this arrow. -/
theorem arrowOf_of_mem_triEnds {i : Fin 3} {p : Fin 3 × ℕ} {x : (Fin 3 × ℕ) ⊕ (Fin 3 × ℕ)}
    (h : x ∈ triEnds i p) : arrowOf x = p := by
  unfold triEnds at h
  split_ifs at h <;> simp at h <;> subst h <;> rfl

/-- The only arrow that occurs among the ends of an arrow is this arrow. -/
theorem eq_of_mem_arrows_triEnds {i : Fin 3} {p t : Fin 3 × ℕ} (h : t ∈ arrows (triEnds i p)) :
    t = p := by
  rcases h with h | h <;> exact arrowOf_of_mem_triEnds h

/-- The arrows that occur in the word at a site belong to the list that fills the frame. -/
theorem arrows_flatMap_triEnds_subset (m : List (Fin 3 × ℕ)) (i : Fin 3) :
    arrows (m.flatMap (triEnds i)) ⊆ {p | p ∈ m} := by
  intro t ht
  have : ∃ x ∈ m.flatMap (triEnds i), arrowOf x = t := by
    rcases ht with h | h
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, rfl⟩
  obtain ⟨x, hx, rfl⟩ := this
  obtain ⟨p, hp, hxp⟩ := mem_flatMap.1 hx
  rw [arrowOf_of_mem_triEnds hxp]
  exact hp

/-- A letter whose arrow is not in the list does not occur in the word at a site. -/
theorem not_mem_flatMap_triEnds {m : List (Fin 3 × ℕ)} {i : Fin 3}
    {x : (Fin 3 × ℕ) ⊕ (Fin 3 × ℕ)} (h : arrowOf x ∉ m) : x ∉ m.flatMap (triEnds i) :=
  fun hx => h (arrows_flatMap_triEnds_subset m i (arrowOf_mem_arrows hx))

/-- The ends of an arrow on a strand depend on its tag only through the names. -/
theorem triEnds_map {g : Fin 3 × ℕ → Fin 3 × ℕ} {p : Fin 3 × ℕ} (h : (g p).1 = p.1)
    (i : Fin 3) : triEnds i (g p) = (triEnds i p).map (Sum.map g g) := by
  unfold triEnds
  rw [h]
  split_ifs <;> rfl

/-- Every arrow has its tail on one strand and its head on a later strand. -/
theorem triEnds_append (p : Fin 3 × ℕ) :
    triEnds 0 p ++ triEnds 1 p ++ triEnds 2 p = [Sum.inl p, Sum.inr p] := by
  unfold triEnds
  by_cases h0 : p.1 = 0 <;> by_cases h1 : p.1 = 1 <;> simp [h0, h1]

/-- The word in which each arrow of a list without repetitions has its tail followed by its
head is valid. -/
theorem valid_flatMap_pair {m : List (Fin 3 × ℕ)} (hm : m.Nodup) :
    Valid (m.flatMap fun p => [(Sum.inl p : (Fin 3 × ℕ) ⊕ (Fin 3 × ℕ)), Sum.inr p]) := by
  have ht : tails (m.flatMap fun p => [(Sum.inl p : (Fin 3 × ℕ) ⊕ (Fin 3 × ℕ)), Sum.inr p]) =
      m := by
    rw [tails_flatMap]
    simp
  have hh : heads (m.flatMap fun p => [(Sum.inl p : (Fin 3 × ℕ) ⊕ (Fin 3 × ℕ)), Sum.inr p]) =
      m := by
    rw [heads_flatMap]
    simp
  refine ⟨ht.symm ▸ hm, ?_⟩
  rw [ht, hh]

/-- The juxtaposition of the three words that fill the sites is valid. -/
theorem valid_flatMap_triEnds {m : List (Fin 3 × ℕ)} (hm : m.Nodup) :
    Valid (m.flatMap (triEnds 0) ++ m.flatMap (triEnds 1) ++ m.flatMap (triEnds 2)) := by
  refine (valid_flatMap_pair hm).perm (Perm.symm ?_)
  refine ((flatMap_append_perm m _ _).append_right _).trans ?_
  refine (flatMap_append_perm m _ _).trans ?_
  rw [flatMap_congr fun p _ => triEnds_append p]

omit [DecidableEq κ] in
/-- A frame filled with arrows with distinct names is a valid word. -/
theorem valid_triWord {f : List ((κ ⊕ κ) ⊕ Fin 3)} (hf : Valid (f.filterMap Sum.getLeft?))
    (hs : (f.filterMap Sum.getRight?).Perm [0, 1, 2]) {m : List (Fin 3 × ℕ)} (hm : m.Nodup) :
    Valid (triWord f m) :=
  valid_fillFrame hf hs (valid_flatMap_triEnds hm)

/-- A list without repetitions is carried to any list of the same length by a map of its
entries. -/
theorem exists_map_eq_of_nodup {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {l' : List α}, l.length = l'.length →
      ∃ g : α → α, l.map g = l' := by
  intro l
  induction l with
  | nil =>
    intro _ l' h
    exact ⟨id, by simpa using (length_eq_zero_iff.1 h.symm).symm⟩
  | cons a l ih =>
    intro hl l' h
    cases l' with
    | nil => simp at h
    | cons b l' =>
      obtain ⟨g, hg⟩ := ih hl.of_cons (l' := l') (by simpa using h)
      refine ⟨Function.update g a b, ?_⟩
      rw [map_cons, Function.update_self, ← hg]
      congr 1
      refine map_congr_left fun c hc => ?_
      have hne : c ≠ a := fun e => (nodup_cons.1 hl).1 (e ▸ hc)
      exact Function.update_of_ne hne _ _

/-- The class of a filled frame does not depend on the tags of the arrows. -/
theorem ofWord_triWord_congr (f : List ((κ ⊕ κ) ⊕ Fin 3)) {m m' : List (Fin 3 × ℕ)}
    (hm : m.Nodup) (hm' : m'.Nodup) (h : m.map Prod.fst = m'.map Prod.fst) :
    ArrowSpace.ofWord (triWord f m) = ArrowSpace.ofWord (triWord f m') := by
  obtain ⟨g, rfl⟩ := exists_map_eq_of_nodup hm (by simpa using congrArg length h)
  have hk : ∀ p ∈ m, (g p).1 = p.1 := by
    rw [map_map] at h
    exact fun p hp => (map_inj_left.1 h p hp).symm
  have hinj : Set.InjOn g {p | p ∈ m} := fun a ha b hb e => inj_on_of_nodup_map hm' ha hb e
  have e : triWord f (m.map g) =
      fillFrame f fun i => (m.flatMap (triEnds i)).map (Sum.map g g) := by
    rw [triWord_eq_fillFrame]
    congr 1
    funext i
    rw [flatMap_map, map_flatMap]
    exact flatMap_congr fun p hp => triEnds_map (hk p hp) i
  rw [e, ofWord_fillFrame_map f (fun i => arrows_flatMap_triEnds_subset m i) hinj,
    triWord_eq_fillFrame]

/-! ### Deleting and exchanging arrows of a filled frame -/

/-- Deleting an arrow from the word at a site is deleting it from the list of arrows. -/
theorem deleteArrow_flatMap_triEnds (t : Fin 3 × ℕ) (m : List (Fin 3 × ℕ)) (i : Fin 3) :
    deleteArrow t (m.flatMap (triEnds i)) = (m.filter (· ≠ t)).flatMap (triEnds i) := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    rw [flatMap_cons, deleteArrow_append, ih]
    by_cases hp : p = t
    · subst hp
      have e : deleteArrow p (triEnds i p) = [] := by
        unfold deleteArrow
        rw [filter_eq_nil_iff]
        intro x hx
        simp [arrowOf_of_mem_triEnds hx]
      rw [e, filter_cons_of_neg (by simp)]
      rfl
    · have e : deleteArrow t (triEnds i p) = triEnds i p :=
        deleteArrow_of_not_mem fun h => hp (eq_of_mem_arrows_triEnds h).symm
      rw [e, filter_cons_of_pos (by simpa using hp), flatMap_cons]

/-- Deleting an arrow of a filled frame is deleting it from the list of arrows. -/
theorem deleteArrow_triWord (f : List ((κ ⊕ κ) ⊕ Fin 3)) (m : List (Fin 3 × ℕ))
    (t : Fin 3 × ℕ) :
    deleteArrow (Sum.inr t) (triWord f m) = triWord f (m.filter (· ≠ t)) := by
  rw [triWord_eq_fillFrame, deleteArrow_fillFrame, triWord_eq_fillFrame]
  congr 1
  funext i
  exact deleteArrow_flatMap_triEnds t m i

/-- Removing an entry of a list without repetitions by filtering. -/
theorem filter_ne_of_nodup {α : Type*} [DecidableEq α] {u v : List α} {x : α}
    (h : (u ++ x :: v).Nodup) : (u ++ x :: v).filter (· ≠ x) = u ++ v := by
  rw [nodup_append] at h
  obtain ⟨-, h2, h3⟩ := h
  have hu : ∀ y ∈ u, y ≠ x := fun y hy e => h3 y hy x mem_cons_self e
  have hv : ∀ y ∈ v, y ≠ x := fun y hy e => (nodup_cons.1 h2).1 (e ▸ hy)
  rw [filter_append, filter_cons_of_neg (by simp), filter_eq_self.2 (by simpa using hu),
    filter_eq_self.2 (by simpa using hv)]

/-- Exchanging two letters whose arrows lie in the middle block of a list of arrows. -/
theorem swapLetters_flatMap_triEnds {M1 M2 : List (Fin 3 × ℕ)}
    {x y : (Fin 3 × ℕ) ⊕ (Fin 3 × ℕ)} (hx1 : arrowOf x ∉ M1) (hx2 : arrowOf x ∉ M2)
    (hy1 : arrowOf y ∉ M1) (hy2 : arrowOf y ∉ M2) (i : Fin 3)
    (W : List ((Fin 3 × ℕ) ⊕ (Fin 3 × ℕ))) :
    swapLetters x y (M1.flatMap (triEnds i) ++ W ++ M2.flatMap (triEnds i)) =
      M1.flatMap (triEnds i) ++ swapLetters x y W ++ M2.flatMap (triEnds i) := by
  rw [swapLetters_append, swapLetters_append,
    swapLetters_of_not_mem (not_mem_flatMap_triEnds hx1) (not_mem_flatMap_triEnds hy1),
    swapLetters_of_not_mem (not_mem_flatMap_triEnds hx2) (not_mem_flatMap_triEnds hy2)]

/-- The TC relation in the form: two consecutive tails may be exchanged. -/
theorem ArrowSpace.ofWord_swapLetters_tails {ι : Type*} [DecidableEq ι] {w : List (ι ⊕ ι)}
    (h : Valid w) {a b : ι} (hi : [Sum.inl a, Sum.inl b] <:+: w) :
    ArrowSpace.ofWord (swapLetters (Sum.inl a) (Sum.inl b) w) = ArrowSpace.ofWord w := by
  obtain ⟨u, v, rfl⟩ := pair_infix_iff.1 hi
  obtain ⟨h1, h2, h3, h4, -⟩ := nodup_pair h.nodup
  rw [swapLetters_pair h1 h2 h3 h4, ArrowSpace.ofWord_swap_tails h]

/-- The word at a site of a list of arrows with a distinguished middle block. -/
theorem flatMap_triEnds_block (M1 B M2 : List (Fin 3 × ℕ)) (i : Fin 3) :
    (M1 ++ (B ++ M2)).flatMap (triEnds i) =
      M1.flatMap (triEnds i) ++ B.flatMap (triEnds i) ++ M2.flatMap (triEnds i) := by
  simp

/-- The TC relation for a filled frame: consecutive arrows of the kinds `0` and `1` may be
exchanged. -/
theorem ofWord_triWord_swap {f : List ((κ ⊕ κ) ⊕ Fin 3)}
    (hf : Valid (f.filterMap Sum.getLeft?)) (hs : (f.filterMap Sum.getRight?).Perm [0, 1, 2])
    {M1 M2 : List (Fin 3 × ℕ)} {p q : ℕ} (hn : (M1 ++ (0, p) :: (1, q) :: M2).Nodup) :
    ArrowSpace.ofWord (triWord f (M1 ++ (0, p) :: (1, q) :: M2)) =
      ArrowSpace.ofWord (triWord f (M1 ++ (1, q) :: (0, p) :: M2)) := by
  obtain ⟨hP1, hQ1, hP2, hQ2, -⟩ := nodup_pair hn
  have h0 : Sum.inr (0 : Fin 3) ∈ f := by
    have : (0 : Fin 3) ∈ f.filterMap Sum.getRight? := hs.mem_iff.2 (by simp)
    simpa [Sum.getRight?_eq_some_iff] using this
  have hv := valid_triWord hf hs hn
  have hi : [Sum.inl (Sum.inr ((0 : Fin 3), p)), Sum.inl (Sum.inr ((1 : Fin 3), q))] <:+:
      triWord f (M1 ++ (0, p) :: (1, q) :: M2) := by
    refine infix_fillFrame (i := 0) h0 (x := Sum.inl (0, p)) (y := Sum.inl (1, q)) ?_
    refine pair_infix_iff.2 ⟨M1.flatMap (triEnds 0), M2.flatMap (triEnds 0), ?_⟩
    simp [triEnds]
  rw [← ArrowSpace.ofWord_swapLetters_tails hv hi]
  have e : swapLetters (Sum.inl (Sum.inr ((0 : Fin 3), p))) (Sum.inl (Sum.inr ((1 : Fin 3), q)))
      (triWord f (M1 ++ (0, p) :: (1, q) :: M2)) =
      triWord f (M1 ++ (1, q) :: (0, p) :: M2) := by
    rw [triWord_eq_fillFrame, triWord_eq_fillFrame]
    refine (swapLetters_fillFrame f _ (Sum.inl (0, p)) (Sum.inl (1, q))).trans ?_
    congr 1
    funext i
    have e1 : (M1 ++ (0, p) :: (1, q) :: M2).flatMap (triEnds i) = _ :=
      flatMap_triEnds_block M1 [(0, p), (1, q)] M2 i
    have e2 : (M1 ++ (1, q) :: (0, p) :: M2).flatMap (triEnds i) = _ :=
      flatMap_triEnds_block M1 [(1, q), (0, p)] M2 i
    rw [e1, e2, swapLetters_flatMap_triEnds hP1 hP2 hQ1 hQ2]
    congr 2
    fin_cases i <;> simp [triEnds, swapLetters, Equiv.swap_apply_def]
  rw [e]

/-- The exchange of letters of a third Reidemeister move on three consecutive arrows of the
kinds `0`, `1`, `2` of a filled frame reverses their order. -/
theorem triangleSwap_triWord (f : List ((κ ⊕ κ) ⊕ Fin 3)) {M1 M2 : List (Fin 3 × ℕ)}
    {p q r : ℕ} (hn : (M1 ++ (0, p) :: (1, q) :: (2, r) :: M2).Nodup) :
    triangleSwap (Sum.inr (0, p)) (Sum.inr (1, q)) (Sum.inr (2, r))
        (triWord f (M1 ++ (0, p) :: (1, q) :: (2, r) :: M2)) =
      triWord f (M1 ++ (2, r) :: (1, q) :: (0, p) :: M2) := by
  obtain ⟨hP1, hQ1, hP2', hQ2', -⟩ := nodup_pair hn
  have hn' : ((M1 ++ [((0 : Fin 3), p)]) ++ (1, q) :: (2, r) :: M2).Nodup := by simpa using hn
  obtain ⟨-, hR1', -, hR2, -⟩ := nodup_pair hn'
  have hR1 : ((2 : Fin 3), r) ∉ M1 := fun h => hR1' (mem_append_left _ h)
  have hP2 : ((0 : Fin 3), p) ∉ M2 := fun h => hP2' (mem_cons_of_mem _ h)
  have hQ2 : ((1 : Fin 3), q) ∉ M2 := fun h => hQ2' (mem_cons_of_mem _ h)
  rw [triWord_eq_fillFrame, triWord_eq_fillFrame]
  unfold triangleSwap
  refine (congrArg _ (congrArg _
    (swapLetters_fillFrame f _ (Sum.inr (1, q)) (Sum.inr (2, r))))).trans ?_
  refine (congrArg _ (swapLetters_fillFrame f _ (Sum.inr (0, p)) (Sum.inl (2, r)))).trans ?_
  refine (swapLetters_fillFrame f _ (Sum.inl (0, p)) (Sum.inl (1, q))).trans ?_
  congr 1
  funext i
  have e1 : (M1 ++ (0, p) :: (1, q) :: (2, r) :: M2).flatMap (triEnds i) = _ :=
    flatMap_triEnds_block M1 [(0, p), (1, q), (2, r)] M2 i
  have e2 : (M1 ++ (2, r) :: (1, q) :: (0, p) :: M2).flatMap (triEnds i) = _ :=
    flatMap_triEnds_block M1 [(2, r), (1, q), (0, p)] M2 i
  rw [e1, e2, swapLetters_flatMap_triEnds hQ1 hQ2 hR1 hR2,
    swapLetters_flatMap_triEnds hP1 hP2 hR1 hR2, swapLetters_flatMap_triEnds hP1 hP2 hQ1 hQ2]
  congr 2
  fin_cases i <;> simp [triEnds, swapLetters, Equiv.swap_apply_def]

/-- The 6T relation for a filled frame, for three consecutive arrows of the kinds `0`, `1`,
`2`. -/
theorem ofWord_triWord_sixTerm {f : List ((κ ⊕ κ) ⊕ Fin 3)}
    (hf : Valid (f.filterMap Sum.getLeft?)) (hs : (f.filterMap Sum.getRight?).Perm [0, 1, 2])
    {M1 M2 : List (Fin 3 × ℕ)} {p q r : ℕ}
    (hn : (M1 ++ (0, p) :: (1, q) :: (2, r) :: M2).Nodup) :
    ArrowSpace.ofWord (triWord f (M1 ++ (0, p) :: (1, q) :: M2)) +
        ArrowSpace.ofWord (triWord f (M1 ++ (0, p) :: (2, r) :: M2)) +
          ArrowSpace.ofWord (triWord f (M1 ++ (1, q) :: (2, r) :: M2)) =
      ArrowSpace.ofWord (triWord f (M1 ++ (1, q) :: (0, p) :: M2)) +
        ArrowSpace.ofWord (triWord f (M1 ++ (2, r) :: (0, p) :: M2)) +
          ArrowSpace.ofWord (triWord f (M1 ++ (2, r) :: (1, q) :: M2)) := by
  have hsite : ∀ i : Fin 3, Sum.inr i ∈ f := by
    intro i
    have : i ∈ f.filterMap Sum.getRight? := hs.mem_iff.2 (by fin_cases i <;> simp)
    simpa [Sum.getRight?_eq_some_iff] using this
  have hv := valid_triWord hf hs hn
  have h1 : [Sum.inl (Sum.inr ((0 : Fin 3), p)), Sum.inl (Sum.inr ((1 : Fin 3), q))] <:+:
      triWord f (M1 ++ (0, p) :: (1, q) :: (2, r) :: M2) := by
    refine infix_fillFrame (i := 0) (hsite 0) (x := Sum.inl (0, p)) (y := Sum.inl (1, q)) ?_
    refine pair_infix_iff.2 ⟨M1.flatMap (triEnds 0), M2.flatMap (triEnds 0), ?_⟩
    simp [triEnds]
  have h2 : [Sum.inr (Sum.inr ((0 : Fin 3), p)), Sum.inl (Sum.inr ((2 : Fin 3), r))] <:+:
      triWord f (M1 ++ (0, p) :: (1, q) :: (2, r) :: M2) := by
    refine infix_fillFrame (i := 1) (hsite 1) (x := Sum.inr (0, p)) (y := Sum.inl (2, r)) ?_
    refine pair_infix_iff.2 ⟨M1.flatMap (triEnds 1), M2.flatMap (triEnds 1), ?_⟩
    simp [triEnds]
  have h3 : [Sum.inr (Sum.inr ((1 : Fin 3), q)), Sum.inr (Sum.inr ((2 : Fin 3), r))] <:+:
      triWord f (M1 ++ (0, p) :: (1, q) :: (2, r) :: M2) := by
    refine infix_fillFrame (i := 2) (hsite 2) (x := Sum.inr (1, q)) (y := Sum.inr (2, r)) ?_
    refine pair_infix_iff.2 ⟨M1.flatMap (triEnds 2), M2.flatMap (triEnds 2), ?_⟩
    simp [triEnds]
  have key := ArrowSpace.ofWord_sixTerm hv (a := Sum.inr ((0 : Fin 3), p))
    (b := Sum.inr ((1 : Fin 3), q)) (c := Sum.inr ((2 : Fin 3), r)) (by simp) h1 h2 h3
  have hn' : (M1 ++ (2, r) :: (1, q) :: (0, p) :: M2).Nodup := by
    refine (Perm.nodup_iff (Perm.append_left M1 ?_)).1 hn
    exact ((Perm.swap _ _ _).trans ((Perm.swap _ _ _).cons _)).trans (Perm.swap _ _ _)
  have d1 : (M1 ++ (0, p) :: (1, q) :: (2, r) :: M2).filter (· ≠ ((2 : Fin 3), r)) =
      M1 ++ (0, p) :: (1, q) :: M2 := by
    have := filter_ne_of_nodup (u := M1 ++ [((0 : Fin 3), p), (1, q)]) (v := M2)
      (x := ((2 : Fin 3), r)) (by simpa using hn)
    simpa using this
  have d2 : (M1 ++ (0, p) :: (1, q) :: (2, r) :: M2).filter (· ≠ ((1 : Fin 3), q)) =
      M1 ++ (0, p) :: (2, r) :: M2 := by
    have := filter_ne_of_nodup (u := M1 ++ [((0 : Fin 3), p)]) (v := (2, r) :: M2)
      (x := ((1 : Fin 3), q)) (by simpa using hn)
    simpa using this
  have d3 : (M1 ++ (0, p) :: (1, q) :: (2, r) :: M2).filter (· ≠ ((0 : Fin 3), p)) =
      M1 ++ (1, q) :: (2, r) :: M2 := filter_ne_of_nodup hn
  have d4 : (M1 ++ (2, r) :: (1, q) :: (0, p) :: M2).filter (· ≠ ((2 : Fin 3), r)) =
      M1 ++ (1, q) :: (0, p) :: M2 := filter_ne_of_nodup hn'
  have d5 : (M1 ++ (2, r) :: (1, q) :: (0, p) :: M2).filter (· ≠ ((1 : Fin 3), q)) =
      M1 ++ (2, r) :: (0, p) :: M2 := by
    have := filter_ne_of_nodup (u := M1 ++ [((2 : Fin 3), r)]) (v := (0, p) :: M2)
      (x := ((1 : Fin 3), q)) (by simpa using hn')
    simpa using this
  have d6 : (M1 ++ (2, r) :: (1, q) :: (0, p) :: M2).filter (· ≠ ((0 : Fin 3), p)) =
      M1 ++ (2, r) :: (1, q) :: M2 := by
    have := filter_ne_of_nodup (u := M1 ++ [((2 : Fin 3), r), (1, q)]) (v := M2)
      (x := ((0 : Fin 3), p)) (by simpa using hn')
    simpa using this
  rw [triangleSwap_triWord f hn] at key
  simp only [deleteArrow_triWord] at key
  rwa [d1, d2, d3, d4, d5, d6] at key

/-! ### The linear map -/

/-- A list whose entries are paired with their positions has no repetitions. -/
theorem nodup_zipIdx {α : Type*} (l : List α) (n : ℕ) : (l.zipIdx n).Nodup := by
  refine Nodup.of_map Prod.snd ?_
  rw [zipIdx_map_snd]
  exact nodup_range'

/-- The class of a filled frame is that of the frame filled with the kinds of the arrows,
tagged by their positions. -/
theorem ofWord_triWord_zipIdx (f : List ((κ ⊕ κ) ⊕ Fin 3)) {M : List (Fin 3 × ℕ)}
    (hM : M.Nodup) :
    ArrowSpace.ofWord (triWord f (M.map Prod.fst).zipIdx) = ArrowSpace.ofWord (triWord f M) :=
  ofWord_triWord_congr f (nodup_zipIdx _ _) hM (zipIdx_map_fst _ _)

/-- Two lists of kinds, with three arrows of the kinds `0`, `1`, `2` between them, can be
tagged so that no arrow is repeated. -/
theorem exists_nodup_tags (l1 l2 : List (Fin 3)) :
    ∃ (M1 M2 : List (Fin 3 × ℕ)) (p q r : ℕ),
      (M1 ++ (0, p) :: (1, q) :: (2, r) :: M2).Nodup ∧ M1.map Prod.fst = l1 ∧
        M2.map Prod.fst = l2 := by
  refine ⟨l1.zipIdx, l2.zipIdx (l1.length + 3), l1.length, l1.length + 1, l1.length + 2, ?_,
    zipIdx_map_fst _ _, zipIdx_map_fst _ _⟩
  have h := nodup_zipIdx (l1 ++ 0 :: 1 :: 2 :: l2) 0
  simpa [zipIdx_append, zipIdx_cons] using h

/-- The TC relation for frames filled with lists of kinds: consecutive arrows of the kinds
`0` and `1` may be exchanged. -/
theorem ofWord_triWord_zipIdx_swap {f : List ((κ ⊕ κ) ⊕ Fin 3)}
    (hf : Valid (f.filterMap Sum.getLeft?)) (hs : (f.filterMap Sum.getRight?).Perm [0, 1, 2])
    (l1 l2 : List (Fin 3)) :
    ArrowSpace.ofWord (triWord f (l1 ++ 0 :: 1 :: l2).zipIdx) =
      ArrowSpace.ofWord (triWord f (l1 ++ 1 :: 0 :: l2).zipIdx) := by
  obtain ⟨M1, M2, p, q, r, hn, rfl, rfl⟩ := exists_nodup_tags l1 l2
  have hn1 : (M1 ++ (0, p) :: (1, q) :: M2).Nodup := hn.sublist (by simp)
  have hn2 : (M1 ++ (1, q) :: (0, p) :: M2).Nodup :=
    (Perm.nodup_iff (Perm.append_left M1 (Perm.swap _ _ _))).1 hn1
  have e1 := ofWord_triWord_zipIdx f hn1
  have e2 := ofWord_triWord_zipIdx f hn2
  simp only [map_append, map_cons] at e1 e2
  rw [e1, e2, ofWord_triWord_swap hf hs hn1]

/-- The 6T relation for frames filled with lists of kinds, simplified by the TC relation:
the sum of an arrow of the kind `0` and an arrow of the kind `1` may be exchanged with a
consecutive arrow of the kind `2`. -/
theorem ofWord_triWord_zipIdx_sixTerm {f : List ((κ ⊕ κ) ⊕ Fin 3)}
    (hf : Valid (f.filterMap Sum.getLeft?)) (hs : (f.filterMap Sum.getRight?).Perm [0, 1, 2])
    (l1 l2 : List (Fin 3)) :
    ArrowSpace.ofWord (triWord f (l1 ++ 0 :: 2 :: l2).zipIdx) +
        ArrowSpace.ofWord (triWord f (l1 ++ 1 :: 2 :: l2).zipIdx) =
      ArrowSpace.ofWord (triWord f (l1 ++ 2 :: 0 :: l2).zipIdx) +
        ArrowSpace.ofWord (triWord f (l1 ++ 2 :: 1 :: l2).zipIdx) := by
  obtain ⟨M1, M2, p, q, r, hn, rfl, rfl⟩ := exists_nodup_tags l1 l2
  have hn1 : (M1 ++ (0, p) :: (1, q) :: M2).Nodup := hn.sublist (by simp)
  have hn2 : (M1 ++ (0, p) :: (2, r) :: M2).Nodup := hn.sublist (by simp)
  have hn3 : (M1 ++ (1, q) :: (2, r) :: M2).Nodup := hn.sublist (by simp)
  have hn4 : (M1 ++ (2, r) :: (0, p) :: M2).Nodup :=
    (Perm.nodup_iff (Perm.append_left M1 (Perm.swap _ _ _))).1 hn2
  have hn5 : (M1 ++ (2, r) :: (1, q) :: M2).Nodup :=
    (Perm.nodup_iff (Perm.append_left M1 (Perm.swap _ _ _))).1 hn3
  have e2 := ofWord_triWord_zipIdx f hn2
  have e3 := ofWord_triWord_zipIdx f hn3
  have e4 := ofWord_triWord_zipIdx f hn4
  have e5 := ofWord_triWord_zipIdx f hn5
  simp only [map_append, map_cons] at e2 e3 e4 e5
  rw [e2, e3, e4, e5]
  have key := ofWord_triWord_sixTerm hf hs hn
  rw [ofWord_triWord_swap hf hs hn1, add_assoc, add_assoc] at key
  exact add_left_cancel key

/-- A linear map on a monoid algebra takes equal values on `u * c * v` and `u * c' * v` for
all `u`, `v` as soon as it does so for the elements `u`, `v` of the monoid. -/
theorem map_mul_mul_eq_of_single {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℚ V]
    (Ψ : MonoidAlgebra ℚ G →ₗ[ℚ] V) (c c' : MonoidAlgebra ℚ G)
    (h : ∀ m m' : G, Ψ (MonoidAlgebra.single m 1 * c * MonoidAlgebra.single m' 1) =
      Ψ (MonoidAlgebra.single m 1 * c' * MonoidAlgebra.single m' 1))
    (u v : MonoidAlgebra ℚ G) : Ψ (u * c * v) = Ψ (u * c' * v) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | single m a =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | single m' a' =>
      have e : ∀ (g : G) (t : ℚ), MonoidAlgebra.single g t =
          t • (MonoidAlgebra.single g 1 : MonoidAlgebra ℚ G) := by
        intro g t
        simp
      rw [e m a, e m' a']
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, h]

/-- Filling a frame with three sites is a linear map from the free algebra on three kinds of
arrows to the space of arrow diagrams; in every context, arrows of the kinds `0` and `1`
commute (TC) and the sum of the kinds `0` and `1` commutes with the kind `2` (6T and TC). -/
theorem exists_triangleMap (f : List ((κ ⊕ κ) ⊕ Fin 3))
    (hf : Valid (f.filterMap Sum.getLeft?)) (hs : (f.filterMap Sum.getRight?).Perm [0, 1, 2]) :
    ∃ Ψ : MonoidAlgebra ℚ (FreeMonoid (Fin 3)) →ₗ[ℚ] ArrowSpace,
      (∀ m : List (Fin 3 × ℕ), m.Nodup →
        Ψ (MonoidAlgebra.of ℚ (FreeMonoid (Fin 3)) (FreeMonoid.ofList (m.map Prod.fst))) =
          ArrowSpace.ofWord (triWord f m)) ∧
      (∀ u v, Ψ (u * (triGen 0 * triGen 1) * v) = Ψ (u * (triGen 1 * triGen 0) * v)) ∧
      ∀ u v, Ψ (u * ((triGen 0 + triGen 1) * triGen 2) * v) =
        Ψ (u * (triGen 2 * (triGen 0 + triGen 1)) * v) := by
  let b : FreeMonoid (Fin 3) → ArrowSpace := fun w =>
    ArrowSpace.ofWord (triWord f (FreeMonoid.toList w).zipIdx)
  let Ψ : MonoidAlgebra ℚ (FreeMonoid (Fin 3)) →ₗ[ℚ] ArrowSpace :=
    (Finsupp.linearCombination ℚ b) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  have hΨ : ∀ (w : FreeMonoid (Fin 3)) (c : ℚ), Ψ (MonoidAlgebra.single w c) = c • b w := by
    intro w c
    simp [Ψ, Finsupp.linearCombination_single]
  have hb : ∀ (m m' : FreeMonoid (Fin 3)) (l : List (Fin 3)),
      b (m * FreeMonoid.ofList l * m') =
        ArrowSpace.ofWord (triWord f (FreeMonoid.toList m ++ l ++ FreeMonoid.toList m').zipIdx) :=
    fun m m' l => by simp [b, FreeMonoid.toList_mul]
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · intro m hm
    rw [MonoidAlgebra.of_apply, hΨ, one_smul]
    simpa [b] using ofWord_triWord_zipIdx f hm
  · refine map_mul_mul_eq_of_single Ψ _ _ fun m m' => ?_
    have e1 : MonoidAlgebra.single m 1 * (triGen 0 * triGen 1) * MonoidAlgebra.single m' 1 =
        MonoidAlgebra.single (m * FreeMonoid.ofList [0, 1] * m') (1 : ℚ) := by
      simp [triGen, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_assoc]
    have e2 : MonoidAlgebra.single m 1 * (triGen 1 * triGen 0) * MonoidAlgebra.single m' 1 =
        MonoidAlgebra.single (m * FreeMonoid.ofList [1, 0] * m') (1 : ℚ) := by
      simp [triGen, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_assoc]
    rw [e1, e2, hΨ, hΨ, hb, hb]
    simpa using ofWord_triWord_zipIdx_swap hf hs (FreeMonoid.toList m) (FreeMonoid.toList m')
  · refine map_mul_mul_eq_of_single Ψ _ _ fun m m' => ?_
    have e1 : MonoidAlgebra.single m 1 * ((triGen 0 + triGen 1) * triGen 2) *
        MonoidAlgebra.single m' 1 =
        MonoidAlgebra.single (m * FreeMonoid.ofList [0, 2] * m') (1 : ℚ) +
          MonoidAlgebra.single (m * FreeMonoid.ofList [1, 2] * m') (1 : ℚ) := by
      simp [triGen, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_assoc, add_mul,
        mul_add]
    have e2 : MonoidAlgebra.single m 1 * (triGen 2 * (triGen 0 + triGen 1)) *
        MonoidAlgebra.single m' 1 =
        MonoidAlgebra.single (m * FreeMonoid.ofList [2, 0] * m') (1 : ℚ) +
          MonoidAlgebra.single (m * FreeMonoid.ofList [2, 1] * m') (1 : ℚ) := by
      simp [triGen, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_assoc, add_mul,
        mul_add]
    rw [e1, e2, map_add, map_add, hΨ, hΨ, hΨ, hΨ, hb, hb, hb, hb]
    simpa using ofWord_triWord_zipIdx_sixTerm hf hs (FreeMonoid.toList m) (FreeMonoid.toList m')

end WKnot


end

section

/-!
## The third Reidemeister move and sums over cablings

Let `a`, `b`, `c` be the three arrows of a third Reidemeister move in a valid signed word: the
tails of `a` and `b`, the head of `a` and the tail of `c`, and the heads of `b` and `c` stand
next to each other. The theorem `WKnot.expSum_cable_triangleSwap` says that the sum over the
numbers of copies of `a`, `b`, `c`, weighted by `sign ^ j / j!`, of the classes of the cabled
words is the same before and after the move.

The proof renames the copies of `a`, `b`, `c` to arrows of the kinds `0`, `1`, `2` between
the three sites of one frame (`WKnot.exists_triangleMap`), so that the cabled word is the
image of a monomial `A ^ i * B ^ j * C ^ l`, in an order given by the position of the
triangle, under a linear map on the free algebra; the move reverses the monomial. The two
sums are then equal by the identities `WKnot.exp_triple_comm` and
`WKnot.exp_triple_comm_neg` for exponentials.
-/

namespace WKnot

open Finset

variable {ι : Type*} [DecidableEq ι]

/-! ### Substitutions that differ at two consecutive letters -/

/-- Two substitutions that agree off two letters which stand next to each other in a word
without repetitions, and replace the two letters together by the same list, give the same
word. -/
private theorem flatMap_eq_of_adjacent {α β : Type*} {x : List α} (hx : x.Nodup) {p q : α}
    (h : [p, q] <:+: x ∨ [q, p] <:+: x) {σ τ : α → List β}
    (hτ : ∀ l ∈ x, l ≠ p → l ≠ q → τ l = σ l)
    (h1 : [p, q] <:+: x → σ p ++ σ q = τ p ++ τ q)
    (h2 : [q, p] <:+: x → σ q ++ σ p = τ q ++ τ p) : x.flatMap σ = x.flatMap τ := by
  rcases h with h | h
  · obtain ⟨u, v, e1, e2⟩ := flatMap_pair_infix h σ
    rw [e1, e2 τ hτ hx, List.append_assoc u (σ p) (σ q), h1 h, List.append_assoc u (τ p) (τ q)]
  · obtain ⟨u, v, e1, e2⟩ := flatMap_pair_infix h σ
    rw [e1, e2 τ (fun l hl hq hp => hτ l hl hp hq) hx, List.append_assoc u (σ q) (σ p), h2 h,
      List.append_assoc u (τ q) (τ p)]

/-- Two substitutions that agree off two letters which stand next to each other in a word
without repetitions, and replace the two letters together by blocks of tails that are
rearrangements of each other, give words of the same class. -/
private theorem ofWord_flatMap_eq_of_adjacent {α κ : Type*} [DecidableEq κ] {x : List α}
    (hx : x.Nodup) {p q : α} (h : [p, q] <:+: x ∨ [q, p] <:+: x) {σ τ : α → List (κ ⊕ κ)}
    (hτ : ∀ l ∈ x, l ≠ p → l ≠ q → τ l = σ l) {s₁ s₂ t₁ t₂ : List κ}
    (hσp : σ p = s₁.map Sum.inl) (hσq : σ q = s₂.map Sum.inl) (hτp : τ p = t₁.map Sum.inl)
    (hτq : τ q = t₂.map Sum.inl) (hst : (s₁ ++ s₂).Perm (t₁ ++ t₂))
    (hval : Valid (x.flatMap σ)) :
    ArrowSpace.ofWord (x.flatMap σ) = ArrowSpace.ofWord (x.flatMap τ) := by
  rcases h with h | h
  · obtain ⟨u, v, e1, e2⟩ := flatMap_pair_infix h σ
    have e3 := e2 τ hτ hx
    rw [hσp, hσq, List.append_assoc u, ← List.map_append] at e1
    rw [hτp, hτq, List.append_assoc u, ← List.map_append] at e3
    rw [e1] at hval ⊢
    rw [e3]
    exact ArrowSpace.ofWord_perm_tails hst hval
  · obtain ⟨u, v, e1, e2⟩ := flatMap_pair_infix h σ
    have e3 := e2 τ (fun l hl hq hp => hτ l hl hp hq) hx
    rw [hσp, hσq, List.append_assoc u, ← List.map_append] at e1
    rw [hτp, hτq, List.append_assoc u, ← List.map_append] at e3
    rw [e1] at hval ⊢
    rw [e3]
    exact ArrowSpace.ofWord_perm_tails
      ((List.perm_append_comm.trans hst).trans List.perm_append_comm) hval

/-! ### The six letters of a triangle -/

section Six

variable (a b c : ι)

/-- The substitution that takes prescribed values at the six letters of the arrows `a`, `b`,
`c` and the values of `base` at all other letters. The six values are listed in the order
tail of `a`, tail of `b`, head of `a`, tail of `c`, head of `b`, head of `c`, that is, by the
three pairs of a triangle. -/
private def sixSub {β : Type*} (base : ι ⊕ ι → List β) (v₁ v₂ v₃ v₄ v₅ v₆ : List β)
    (l : ι ⊕ ι) : List β :=
  if l = Sum.inl a then v₁ else if l = Sum.inl b then v₂ else if l = Sum.inr a then v₃
  else if l = Sum.inl c then v₄ else if l = Sum.inr b then v₅ else if l = Sum.inr c then v₆
  else base l

/-- The exchange of letters of a third Reidemeister move, as a map on letters. -/
private def triPerm (l : ι ⊕ ι) : ι ⊕ ι :=
  Equiv.swap (Sum.inl a) (Sum.inl b)
    (Equiv.swap (Sum.inr a) (Sum.inl c) (Equiv.swap (Sum.inr b) (Sum.inr c) l))

variable {a b c}

/-- The exchange of letters of a third Reidemeister move is the image of the word under the
map `triPerm`. -/
private theorem triangleSwap_eq_map (x : List (ι ⊕ ι)) :
    triangleSwap a b c x = x.map (triPerm a b c) := by
  simp only [triangleSwap, swapLetters, List.map_map]
  rfl

variable {β : Type*} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)

include hab hac hbc in
/-- Precomposing with the exchange of letters exchanges the two values of each pair. -/
private theorem sixSub_triPerm (base : ι ⊕ ι → List β) (v₁ v₂ v₃ v₄ v₅ v₆ : List β)
    (l : ι ⊕ ι) :
    sixSub a b c base v₁ v₂ v₃ v₄ v₅ v₆ (triPerm a b c l) =
      sixSub a b c base v₂ v₁ v₄ v₃ v₆ v₅ l := by
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  rcases l with y | y
  · by_cases h1 : y = a
    · subst h1
      simp [sixSub, triPerm, Equiv.swap_apply_def, hac, hba]
    by_cases h2 : y = b
    · subst h2
      simp [sixSub, triPerm, Equiv.swap_apply_def, hbc, hba]
    by_cases h3 : y = c
    · subst h3
      simp [sixSub, triPerm, Equiv.swap_apply_def, hca, hcb]
    · simp [sixSub, triPerm, Equiv.swap_apply_def, h1, h2, h3]
  · by_cases h1 : y = a
    · subst h1
      simp [sixSub, triPerm, Equiv.swap_apply_def, hab, hac, hca, hcb]
    by_cases h2 : y = b
    · subst h2
      simp [sixSub, triPerm, Equiv.swap_apply_def, hba, hca, hcb]
    by_cases h3 : y = c
    · subst h3
      simp [sixSub, triPerm, Equiv.swap_apply_def, hca, hcb, hba]
    · simp [sixSub, triPerm, Equiv.swap_apply_def, h1, h2, h3]

/-- Two substitutions with prescribed values agree off the first pair if their other values
agree. -/
private theorem sixSub_congr₁ (base : ι ⊕ ι → List β) (v₁ v₂ w₁ w₂ v₃ v₄ v₅ v₆ : List β)
    (l : ι ⊕ ι) (h1 : l ≠ Sum.inl a) (h2 : l ≠ Sum.inl b) :
    sixSub a b c base w₁ w₂ v₃ v₄ v₅ v₆ l = sixSub a b c base v₁ v₂ v₃ v₄ v₅ v₆ l := by
  simp [sixSub, h1, h2]

/-- Two substitutions with prescribed values agree off the second pair if their other values
agree. -/
private theorem sixSub_congr₂ (base : ι ⊕ ι → List β) (v₁ v₂ v₃ v₄ w₃ w₄ v₅ v₆ : List β)
    (l : ι ⊕ ι) (h1 : l ≠ Sum.inr a) (h2 : l ≠ Sum.inl c) :
    sixSub a b c base v₁ v₂ w₃ w₄ v₅ v₆ l = sixSub a b c base v₁ v₂ v₃ v₄ v₅ v₆ l := by
  simp [sixSub, h1, h2]

/-- Two substitutions with prescribed values agree off the third pair if their other values
agree. -/
private theorem sixSub_congr₃ (base : ι ⊕ ι → List β) (v₁ v₂ v₃ v₄ v₅ v₆ w₅ w₆ : List β)
    (l : ι ⊕ ι) (h1 : l ≠ Sum.inr b) (h2 : l ≠ Sum.inr c) :
    sixSub a b c base v₁ v₂ v₃ v₄ w₅ w₆ l = sixSub a b c base v₁ v₂ v₃ v₄ v₅ v₆ l := by
  simp [sixSub, h1, h2]

include hab hac hbc in
/-- The values of a substitution with prescribed values at the six letters. -/
private theorem sixSub_apply (base : ι ⊕ ι → List β) (v₁ v₂ v₃ v₄ v₅ v₆ : List β) :
    sixSub a b c base v₁ v₂ v₃ v₄ v₅ v₆ (Sum.inl a) = v₁ ∧
    sixSub a b c base v₁ v₂ v₃ v₄ v₅ v₆ (Sum.inl b) = v₂ ∧
    sixSub a b c base v₁ v₂ v₃ v₄ v₅ v₆ (Sum.inr a) = v₃ ∧
    sixSub a b c base v₁ v₂ v₃ v₄ v₅ v₆ (Sum.inl c) = v₄ ∧
    sixSub a b c base v₁ v₂ v₃ v₄ v₅ v₆ (Sum.inr b) = v₅ ∧
    sixSub a b c base v₁ v₂ v₃ v₄ v₅ v₆ (Sum.inr c) = v₆ := by
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sixSub, hba, hca, hcb]

/-- Any operation on lists, applied to the values of a substitution with prescribed values. -/
private theorem sixSub_comp {γ : Type*} (Φ : List β → List γ) (base : ι ⊕ ι → List β)
    (v₁ v₂ v₃ v₄ v₅ v₆ : List β) (l : ι ⊕ ι) :
    Φ (sixSub a b c base v₁ v₂ v₃ v₄ v₅ v₆ l) =
      sixSub a b c (fun l => Φ (base l)) (Φ v₁) (Φ v₂) (Φ v₃) (Φ v₄) (Φ v₅) (Φ v₆) l := by
  unfold sixSub
  split_ifs <;> rfl

end Six

/-! ### Blocks of parallel arrows of one kind -/

/-- The arrows `(i, 0), …, (i, n - 1)` of the kind `i`. -/
private def kindBlock (i : Fin 3) (n : ℕ) : List (Fin 3 × ℕ) :=
  (List.range n).map fun r => (i, r)

/-- The tails of the `n` arrows of the kind `i`, as letters of a filled frame. -/
private def tailBlock (κ : Type*) (i : Fin 3) (n : ℕ) :
    List ((κ ⊕ (Fin 3 × ℕ)) ⊕ (κ ⊕ (Fin 3 × ℕ))) :=
  ((kindBlock i n).map Sum.inr).map Sum.inl

/-- The heads of the `n` arrows of the kind `i`, as letters of a filled frame. -/
private def headBlock (κ : Type*) (i : Fin 3) (n : ℕ) :
    List ((κ ⊕ (Fin 3 × ℕ)) ⊕ (κ ⊕ (Fin 3 × ℕ))) :=
  ((kindBlock i n).map Sum.inr).map Sum.inr

/-- What fills the site `i` of a frame for the list `m` of arrows. -/
private def siteFill (κ : Type*) (i : Fin 3) (m : List (Fin 3 × ℕ)) :
    List ((κ ⊕ (Fin 3 × ℕ)) ⊕ (κ ⊕ (Fin 3 × ℕ))) :=
  (m.flatMap (triEnds i)).map (Sum.map Sum.inr Sum.inr)

/-- Filling a site with a concatenation of lists of arrows. -/
private theorem siteFill_append (κ : Type*) (i : Fin 3) (m₁ m₂ : List (Fin 3 × ℕ)) :
    siteFill κ i (m₁ ++ m₂) = siteFill κ i m₁ ++ siteFill κ i m₂ := by
  simp [siteFill]

/-- The ends of the arrows of one kind on the three strands. -/
private theorem siteFill_kindBlock (κ : Type*) (n : ℕ) :
    (siteFill κ 0 (kindBlock 0 n) = tailBlock κ 0 n ∧
      siteFill κ 1 (kindBlock 0 n) = headBlock κ 0 n ∧ siteFill κ 2 (kindBlock 0 n) = []) ∧
    (siteFill κ 0 (kindBlock 1 n) = tailBlock κ 1 n ∧ siteFill κ 1 (kindBlock 1 n) = [] ∧
      siteFill κ 2 (kindBlock 1 n) = headBlock κ 1 n) ∧
    siteFill κ 0 (kindBlock 2 n) = [] ∧ siteFill κ 1 (kindBlock 2 n) = tailBlock κ 2 n ∧
      siteFill κ 2 (kindBlock 2 n) = headBlock κ 2 n := by
  simp [siteFill, kindBlock, tailBlock, headBlock, triEnds, List.flatMap_map,
    ← List.map_eq_flatMap, Function.comp_def]

/-! ### The cabled word as a substitution with six prescribed values -/

section Cable

variable (a b c : ι)

/-- The names of the arrows of a cabled word as arrows of a filled frame: the copies of `a`,
`b`, `c` become the arrows of the kinds `0`, `1`, `2`, and the other arrows keep their
names. -/
private def triName (y : ι × ℕ) : (ι × ℕ) ⊕ (Fin 3 × ℕ) :=
  if y.1 = a then Sum.inr (0, y.2) else if y.1 = b then Sum.inr (1, y.2)
  else if y.1 = c then Sum.inr (2, y.2) else Sum.inl y

/-- The block of copies of a letter, as letters of a filled frame. -/
private def cableBase (k : ι → ℕ) (l : ι ⊕ ι) :
    List (((ι × ℕ) ⊕ (Fin 3 × ℕ)) ⊕ ((ι × ℕ) ⊕ (Fin 3 × ℕ))) :=
  (cableBlock k l).map (Sum.map Sum.inl Sum.inl)

variable {a b c} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)

/-- The renaming `triName` is injective. -/
private theorem triName_injective : Function.Injective (triName a b c) := by
  rintro ⟨y, r⟩ ⟨y', r'⟩ h
  unfold triName at h
  simp only at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;>
    simp_all

include hab hac hbc in
/-- The blocks of a cabled word, renamed, are the values of a substitution with six
prescribed values. -/
private theorem map_triName_cableBlock {k K : ι → ℕ}
    (hK : ∀ y, y ≠ a → y ≠ b → y ≠ c → K y = k y) (l : ι ⊕ ι) :
    (cableBlock K l).map (Sum.map (triName a b c) (triName a b c)) =
      sixSub a b c (cableBase k) (tailBlock (ι × ℕ) 0 (K a)) (tailBlock (ι × ℕ) 1 (K b))
        (headBlock (ι × ℕ) 0 (K a)) (tailBlock (ι × ℕ) 2 (K c)) (headBlock (ι × ℕ) 1 (K b))
        (headBlock (ι × ℕ) 2 (K c)) l := by
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  rcases l with y | y
  · by_cases h1 : y = a
    · subst h1
      simp [sixSub, cableBlock, arrowOf, triName, tailBlock, kindBlock]
    by_cases h2 : y = b
    · subst h2
      simp [sixSub, cableBlock, arrowOf, triName, tailBlock, kindBlock, hba]
    by_cases h3 : y = c
    · subst h3
      simp [sixSub, cableBlock, arrowOf, triName, tailBlock, kindBlock, hca, hcb]
    · simp [sixSub, cableBlock, arrowOf, triName, cableBase, h1, h2, h3, hK y h1 h2 h3]
  · by_cases h1 : y = a
    · subst h1
      simp [sixSub, cableBlock, arrowOf, triName, headBlock, kindBlock]
    by_cases h2 : y = b
    · subst h2
      simp [sixSub, cableBlock, arrowOf, triName, headBlock, kindBlock, hba]
    by_cases h3 : y = c
    · subst h3
      simp [sixSub, cableBlock, arrowOf, triName, headBlock, kindBlock, hca, hcb]
    · simp [sixSub, cableBlock, arrowOf, triName, cableBase, h1, h2, h3, hK y h1 h2 h3]

end Cable

/-! ### The frame of a triangle in a cabled word -/

/-- In a word without repetitions, a substitution that is empty off three distinct letters of
the word gives a rearrangement of its three values. -/
private theorem flatMap_perm_three {α β : Type*} [DecidableEq α] {x : List α} (hx : x.Nodup)
    {p₁ p₂ p₃ : α} (h1 : p₁ ∈ x) (h2 : p₂ ∈ x) (h3 : p₃ ∈ x) (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃)
    (h23 : p₂ ≠ p₃) (g : α → List β) (hg : ∀ l ∈ x, l ≠ p₁ → l ≠ p₂ → l ≠ p₃ → g l = []) :
    (x.flatMap g).Perm (g p₁ ++ g p₂ ++ g p₃) := by
  have hx1 : (x.erase p₁).Nodup := hx.erase _
  have hx2 : ((x.erase p₁).erase p₂).Nodup := hx1.erase _
  have h2' : p₂ ∈ x.erase p₁ := hx.mem_erase_iff.2 ⟨h12.symm, h2⟩
  have h3' : p₃ ∈ (x.erase p₁).erase p₂ :=
    hx1.mem_erase_iff.2 ⟨h23.symm, hx.mem_erase_iff.2 ⟨h13.symm, h3⟩⟩
  have e : x.Perm (p₁ :: p₂ :: p₃ :: ((x.erase p₁).erase p₂).erase p₃) :=
    (List.perm_cons_erase h1).trans
      (((List.perm_cons_erase h2').trans ((List.perm_cons_erase h3').cons _)).cons _)
  refine (e.flatMap_right g).trans ?_
  have hnil : (((x.erase p₁).erase p₂).erase p₃).flatMap g = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro l hl
    obtain ⟨n3, hl⟩ := hx2.mem_erase_iff.1 hl
    obtain ⟨n2, hl⟩ := hx1.mem_erase_iff.1 hl
    obtain ⟨n1, hl⟩ := hx.mem_erase_iff.1 hl
    exact hg l hl n1 n2 n3
  simp [hnil]

section Frame

variable (a b c : ι) (k : ι → ℕ) (x : List (ι ⊕ ι))

/-- The frame of a triangle `a`, `b`, `c` in a cabled word: the three pairs of letters of the
triangle are replaced by the three sites, and every other letter by its block of copies. -/
private def triFrame : List (((ι × ℕ) ⊕ (ι × ℕ)) ⊕ Fin 3) :=
  x.flatMap (sixSub a b c (fun l => (cableBlock k l).map Sum.inl) [Sum.inr 0] [] [Sum.inr 1] []
    [Sum.inr 2] [])

variable {a b c}

/-- The frame of a triangle, filled with a list of arrows, is a substitution with six
prescribed values into the word. -/
private theorem triWord_triFrame (m : List (Fin 3 × ℕ)) :
    triWord (triFrame a b c k x) m =
      x.flatMap (sixSub a b c (cableBase k) (siteFill (ι × ℕ) 0 m) [] (siteFill (ι × ℕ) 1 m) []
        (siteFill (ι × ℕ) 2 m) []) := by
  unfold triWord triFrame
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun l _ => ?_
  rw [sixSub_comp (fun v => v.flatMap _)]
  have e : (fun l => ((cableBlock k l).map Sum.inl).flatMap
      (Sum.elim (fun l => [Sum.map Sum.inl Sum.inl l])
        fun i => (m.flatMap (triEnds i)).map (Sum.map Sum.inr Sum.inr))) = cableBase k := by
    funext l
    simp [cableBase, List.flatMap_map, ← List.map_eq_flatMap]
  rw [e]
  simp [siteFill]

/-- A cabling in which the arrows `a`, `b`, `c` have no copies, as a substitution with six
prescribed values. -/
private theorem cableBlock_eq_sixSub_nil {k K : ι → ℕ}
    (hK : ∀ y, y ≠ a → y ≠ b → y ≠ c → K y = k y) (ha : K a = 0) (hb : K b = 0) (hc : K c = 0)
    (l : ι ⊕ ι) : cableBlock K l = sixSub a b c (cableBlock k) [] [] [] [] [] [] l := by
  rcases l with y | y
  · by_cases h1 : y = a
    · subst h1
      simp [sixSub, cableBlock, arrowOf, ha]
    by_cases h2 : y = b
    · subst h2
      simp [sixSub, cableBlock, arrowOf, hb]
    by_cases h3 : y = c
    · subst h3
      simp [sixSub, cableBlock, arrowOf, hc]
    · simp [sixSub, cableBlock, arrowOf, h1, h2, h3, hK y h1 h2 h3]
  · by_cases h1 : y = a
    · subst h1
      simp [sixSub, cableBlock, arrowOf, ha]
    by_cases h2 : y = b
    · subst h2
      simp [sixSub, cableBlock, arrowOf, hb]
    by_cases h3 : y = c
    · subst h3
      simp [sixSub, cableBlock, arrowOf, hc]
    · simp [sixSub, cableBlock, arrowOf, h1, h2, h3, hK y h1 h2 h3]

/-- The letters of the frame of a triangle in a valid word form a valid word. -/
private theorem valid_triFrame {x : List (ι ⊕ ι)} (hv : Valid x) :
    Valid ((triFrame a b c k x).filterMap Sum.getLeft?) := by
  have e : (triFrame a b c k x).filterMap Sum.getLeft? =
      x.flatMap (cableBlock fun y => if y = a ∨ y = b ∨ y = c then 0 else k y) := by
    unfold triFrame
    rw [List.filterMap_flatMap]
    refine List.flatMap_congr fun l _ => ?_
    rw [sixSub_comp (fun v => v.filterMap Sum.getLeft?),
      cableBlock_eq_sixSub_nil (a := a) (b := b) (c := c) (k := k)
        (fun y h1 h2 h3 => by simp [h1, h2, h3]) (by simp) (by simp) (by simp)]
    have e' : (fun l => ((cableBlock k l).map Sum.inl).filterMap
        (Sum.getLeft? (β := Fin 3))) = cableBlock k := by
      funext l
      simp [List.filterMap_map, Function.comp_def]
    rw [e']
    simp [List.filterMap_cons]
  rw [e]
  exact valid_flatMap_cableBlock hv _

/-- The frame of a triangle has the three sites, once each. -/
private theorem perm_triFrame (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {x : List (ι ⊕ ι)}
    (hx : x.Nodup) (h1 : Sum.inl a ∈ x) (h2 : Sum.inr a ∈ x) (h3 : Sum.inr b ∈ x) :
    ((triFrame a b c k x).filterMap Sum.getRight?).Perm [0, 1, 2] := by
  have e : (triFrame a b c k x).filterMap Sum.getRight? =
      x.flatMap (sixSub a b c (fun _ => []) [0] [] [1] [] [2] []) := by
    unfold triFrame
    rw [List.filterMap_flatMap]
    refine List.flatMap_congr fun l _ => ?_
    rw [sixSub_comp (fun v => v.filterMap Sum.getRight?)]
    have e' : (fun l => ((cableBlock k l).map Sum.inl).filterMap
        (Sum.getRight? (β := Fin 3))) = fun _ => [] := by
      funext l
      simp [List.filterMap_map, Function.comp_def]
    rw [e']
    simp
  rw [e]
  obtain ⟨e1, -, e3, -, e5, -⟩ := sixSub_apply hab hac hbc (fun _ => ([] : List (Fin 3)))
    [0] [] [1] [] [2] []
  have key := flatMap_perm_three hx h1 h2 h3 (by simp) (by simp) (by simp [hab])
    (sixSub a b c (fun _ => ([] : List (Fin 3))) [0] [] [1] [] [2] []) (fun l _ n1 n2 n3 => by
      unfold sixSub
      split_ifs <;> first | rfl | contradiction)
  rw [e1, e3, e5] at key
  exact key

end Frame

/-! ### A cabled triangle as a filled frame -/

section Key

variable {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {x : List (ι ⊕ ι)} (hx : x.Nodup)
  (h1 : Adjacent x (Sum.inl a) (Sum.inl b)) (h2 : Adjacent x (Sum.inr a) (Sum.inl c))
  (h3 : Adjacent x (Sum.inr b) (Sum.inr c)) (k : ι → ℕ)

include hab hac hbc hx h1 h2 h3 in
/-- A substitution with six prescribed values into a word with a triangle has the class of
the filled frame, if the two tail blocks together are a rearrangement of what fills the first
site, and the values at the second and at the third pair, in the order of the word, are what
fills the second and the third site. -/
private theorem ofWord_sixSub_eq_triWord (m : List (Fin 3 × ℕ))
    {v₁ v₂ v₃ v₄ v₅ v₆ : List (((ι × ℕ) ⊕ (Fin 3 × ℕ)) ⊕ ((ι × ℕ) ⊕ (Fin 3 × ℕ)))}
    (hval : Valid (x.flatMap (sixSub a b c (cableBase k) v₁ v₂ v₃ v₄ v₅ v₆)))
    {s₁ s₂ s₀ : List ((ι × ℕ) ⊕ (Fin 3 × ℕ))} (hv₁ : v₁ = s₁.map Sum.inl)
    (hv₂ : v₂ = s₂.map Sum.inl) (hs₀ : siteFill (ι × ℕ) 0 m = s₀.map Sum.inl)
    (hperm : (s₁ ++ s₂).Perm s₀)
    (h2a : [Sum.inr a, Sum.inl c] <:+: x → v₃ ++ v₄ = siteFill (ι × ℕ) 1 m)
    (h2b : [Sum.inl c, Sum.inr a] <:+: x → v₄ ++ v₃ = siteFill (ι × ℕ) 1 m)
    (h3a : [Sum.inr b, Sum.inr c] <:+: x → v₅ ++ v₆ = siteFill (ι × ℕ) 2 m)
    (h3b : [Sum.inr c, Sum.inr b] <:+: x → v₆ ++ v₅ = siteFill (ι × ℕ) 2 m) :
    ArrowSpace.ofWord (x.flatMap (sixSub a b c (cableBase k) v₁ v₂ v₃ v₄ v₅ v₆)) =
      ArrowSpace.ofWord (triWord (triFrame a b c k x) m) := by
  have eA : x.flatMap (sixSub a b c (cableBase k) v₁ v₂ v₃ v₄ v₅ v₆) =
      x.flatMap (sixSub a b c (cableBase k) v₁ v₂ (siteFill (ι × ℕ) 1 m) [] v₅ v₆) := by
    obtain ⟨-, -, e3, e4, -, -⟩ := sixSub_apply hab hac hbc (cableBase k) v₁ v₂ v₃ v₄ v₅ v₆
    obtain ⟨-, -, e3', e4', -, -⟩ := sixSub_apply hab hac hbc (cableBase k) v₁ v₂
      (siteFill (ι × ℕ) 1 m) [] v₅ v₆
    refine flatMap_eq_of_adjacent hx h2
      (fun l _ n1 n2 => sixSub_congr₂ _ _ _ _ _ _ _ _ _ l n1 n2) ?_ ?_
    · intro h
      rw [e3, e4, e3', e4', h2a h, List.append_nil]
    · intro h
      rw [e3, e4, e3', e4', h2b h, List.nil_append]
  have eB : x.flatMap (sixSub a b c (cableBase k) v₁ v₂ (siteFill (ι × ℕ) 1 m) [] v₅ v₆) =
      x.flatMap (sixSub a b c (cableBase k) v₁ v₂ (siteFill (ι × ℕ) 1 m) []
        (siteFill (ι × ℕ) 2 m) []) := by
    obtain ⟨-, -, -, -, e5, e6⟩ := sixSub_apply hab hac hbc (cableBase k) v₁ v₂
      (siteFill (ι × ℕ) 1 m) [] v₅ v₆
    obtain ⟨-, -, -, -, e5', e6'⟩ := sixSub_apply hab hac hbc (cableBase k) v₁ v₂
      (siteFill (ι × ℕ) 1 m) [] (siteFill (ι × ℕ) 2 m) []
    refine flatMap_eq_of_adjacent hx h3
      (fun l _ n1 n2 => sixSub_congr₃ _ _ _ _ _ _ _ _ _ l n1 n2) ?_ ?_
    · intro h
      rw [e5, e6, e5', e6', h3a h, List.append_nil]
    · intro h
      rw [e5, e6, e5', e6', h3b h, List.nil_append]
  rw [eA, eB] at hval ⊢
  rw [triWord_triFrame]
  obtain ⟨e1, e2, -, -, -, -⟩ := sixSub_apply hab hac hbc (cableBase k) v₁ v₂
    (siteFill (ι × ℕ) 1 m) [] (siteFill (ι × ℕ) 2 m) []
  obtain ⟨e1', e2', -, -, -, -⟩ := sixSub_apply hab hac hbc (cableBase k)
    (siteFill (ι × ℕ) 0 m) [] (siteFill (ι × ℕ) 1 m) [] (siteFill (ι × ℕ) 2 m) []
  refine ofWord_flatMap_eq_of_adjacent hx h1
    (fun l _ n1 n2 => sixSub_congr₁ _ _ _ _ _ _ _ _ _ l n1 n2) (s₁ := s₁) (s₂ := s₂) (t₁ := s₀)
    (t₂ := []) (e1.trans hv₁) (e2.trans hv₂) (e1'.trans hs₀) e2' ?_ hval
  rw [List.append_nil]
  exact hperm

end Key

/-! ### The monomials of the four positions of a triangle -/

/-- The list of arrows for a triangle with `i`, `j`, `l` parallel arrows of the kinds `0`, `1`,
`2`: the flag `α` says that the kind `0` comes before the kind `2` on the second strand, the
flag `β` that the kind `1` comes before the kind `2` on the third strand. -/
private def triMono (α β : Bool) (i j l : ℕ) : List (Fin 3 × ℕ) :=
  if α then (if β then kindBlock 0 i ++ kindBlock 1 j ++ kindBlock 2 l
    else kindBlock 0 i ++ kindBlock 2 l ++ kindBlock 1 j)
  else (if β then kindBlock 1 j ++ kindBlock 2 l ++ kindBlock 0 i
    else kindBlock 2 l ++ kindBlock 1 j ++ kindBlock 0 i)

/-- The arrows of the list of a triangle are distinct. -/
private theorem triMono_nodup (α β : Bool) (i j l : ℕ) : (triMono α β i j l).Nodup := by
  have h : ∀ (κ : Fin 3) (n : ℕ), (kindBlock κ n).Nodup := fun κ n =>
    List.nodup_range.map fun r r' e => (Prod.mk.inj e).2
  have hd : ∀ (κ κ' : Fin 3) (n n' : ℕ), κ ≠ κ' →
      ∀ p ∈ kindBlock κ n, ∀ q ∈ kindBlock κ' n', p ≠ q := by
    intro κ κ' n n' hκ p hp q hq e
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨r', -, e'⟩ := List.mem_map.1 hq
    exact hκ (Prod.mk.inj (e.trans e'.symm)).1
  cases α <;> cases β <;>
    simp only [triMono, Bool.false_eq_true, if_false, if_true, List.nodup_append, List.mem_append]
  · exact ⟨⟨h _ _, h _ _, hd _ _ _ _ (by decide)⟩, h _ _, fun p hp q hq => hp.elim
      (fun hp => hd _ _ _ _ (by decide) p hp q hq) fun hp => hd _ _ _ _ (by decide) p hp q hq⟩
  · exact ⟨⟨h _ _, h _ _, hd _ _ _ _ (by decide)⟩, h _ _, fun p hp q hq => hp.elim
      (fun hp => hd _ _ _ _ (by decide) p hp q hq) fun hp => hd _ _ _ _ (by decide) p hp q hq⟩
  · exact ⟨⟨h _ _, h _ _, hd _ _ _ _ (by decide)⟩, h _ _, fun p hp q hq => hp.elim
      (fun hp => hd _ _ _ _ (by decide) p hp q hq) fun hp => hd _ _ _ _ (by decide) p hp q hq⟩
  · exact ⟨⟨h _ _, h _ _, hd _ _ _ _ (by decide)⟩, h _ _, fun p hp q hq => hp.elim
      (fun hp => hd _ _ _ _ (by decide) p hp q hq) fun hp => hd _ _ _ _ (by decide) p hp q hq⟩

/-- What fills the second site for the list of a triangle. -/
private theorem siteFill_triMono_one (κ : Type*) (α β : Bool) (i j l : ℕ) :
    siteFill κ 1 (triMono α β i j l) =
      if α then headBlock κ 0 i ++ tailBlock κ 2 l else tailBlock κ 2 l ++ headBlock κ 0 i := by
  obtain ⟨⟨-, e0, -⟩, ⟨-, e1, -⟩, -, e2, -⟩ :=
    And.intro (siteFill_kindBlock κ i).1 (And.intro (siteFill_kindBlock κ j).2.1
      (siteFill_kindBlock κ l).2.2)
  cases α <;> cases β <;> simp [triMono, siteFill_append, e0, e1, e2]

/-- What fills the third site for the list of a triangle. -/
private theorem siteFill_triMono_two (κ : Type*) (α β : Bool) (i j l : ℕ) :
    siteFill κ 2 (triMono α β i j l) =
      if β then headBlock κ 1 j ++ headBlock κ 2 l else headBlock κ 2 l ++ headBlock κ 1 j := by
  obtain ⟨⟨-, -, e0⟩, ⟨-, -, e1⟩, -, -, e2⟩ :=
    And.intro (siteFill_kindBlock κ i).1 (And.intro (siteFill_kindBlock κ j).2.1
      (siteFill_kindBlock κ l).2.2)
  cases α <;> cases β <;> simp [triMono, siteFill_append, e0, e1, e2]

/-- What fills the first site for the list of a triangle is a block of tails, a rearrangement
of the tails of the kinds `0` and `1`. -/
private theorem siteFill_triMono_zero (κ : Type*) (α β : Bool) (i j l : ℕ) :
    ∃ s₀ : List (κ ⊕ (Fin 3 × ℕ)), siteFill κ 0 (triMono α β i j l) = s₀.map Sum.inl ∧
      ((kindBlock 0 i).map Sum.inr ++ (kindBlock 1 j).map Sum.inr).Perm s₀ := by
  obtain ⟨⟨e0, -, -⟩, ⟨e1, -, -⟩, e2, -, -⟩ :=
    And.intro (siteFill_kindBlock κ i).1 (And.intro (siteFill_kindBlock κ j).2.1
      (siteFill_kindBlock κ l).2.2)
  cases α
  · refine ⟨(kindBlock 1 j).map Sum.inr ++ (kindBlock 0 i).map Sum.inr, ?_,
      List.perm_append_comm⟩
    cases β <;> simp [triMono, siteFill_append, e0, e1, e2, tailBlock]
  · refine ⟨(kindBlock 0 i).map Sum.inr ++ (kindBlock 1 j).map Sum.inr, ?_, List.Perm.refl _⟩
    cases β <;> simp [triMono, siteFill_append, e0, e1, e2, tailBlock]

/-- The element of the free algebra of a block of arrows of one kind. -/
private theorem of_kindBlock (κ : Fin 3) (n : ℕ) :
    MonoidAlgebra.of ℚ (FreeMonoid (Fin 3)) (FreeMonoid.ofList ((kindBlock κ n).map Prod.fst)) =
      triGen κ ^ n := by
  have e : FreeMonoid.ofList ((kindBlock κ n).map Prod.fst) = FreeMonoid.of κ ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [kindBlock, List.range_succ, List.map_append, List.map_append, FreeMonoid.ofList_append,
        ← kindBlock, ih, pow_succ]
      rfl
  rw [e, map_pow]
  rfl

/-- The element of the free algebra of the list of a triangle. -/
private theorem of_triMono (α β : Bool) (i j l : ℕ) :
    MonoidAlgebra.of ℚ (FreeMonoid (Fin 3))
        (FreeMonoid.ofList ((triMono α β i j l).map Prod.fst)) =
      if α then (if β then triGen 0 ^ i * triGen 1 ^ j * triGen 2 ^ l
        else triGen 0 ^ i * triGen 2 ^ l * triGen 1 ^ j)
      else (if β then triGen 1 ^ j * triGen 2 ^ l * triGen 0 ^ i
        else triGen 2 ^ l * triGen 1 ^ j * triGen 0 ^ i) := by
  cases α <;> cases β <;>
    simp only [triMono, Bool.false_eq_true, if_false, if_true, List.map_append,
      FreeMonoid.ofList_append, map_mul, of_kindBlock]

/-! ### The two sides of the move as filled frames -/

section Sides

variable {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {x : List (ι ⊕ ι)} (hv : Valid x)
  (h1 : Adjacent x (Sum.inl a) (Sum.inl b)) (h2 : Adjacent x (Sum.inr a) (Sum.inl c))
  (h3 : Adjacent x (Sum.inr b) (Sum.inr c)) {k K : ι → ℕ}
  (hK : ∀ y, y ≠ a → y ≠ b → y ≠ c → K y = k y) {α β : Bool}
  (hα : (if α then [Sum.inr a, Sum.inl c] else [Sum.inl c, Sum.inr a]) <:+: x)
  (hβ : (if β then [Sum.inr b, Sum.inr c] else [Sum.inr c, Sum.inr b]) <:+: x)

include hab hac hbc hv h1 h2 h3 hK hα hβ in
/-- The cabled word before the move has the class of the frame filled with the list of the
position of the triangle. -/
private theorem ofWord_cable_eq_triWord :
    ArrowSpace.ofWord (x.flatMap (cableBlock K)) =
      ArrowSpace.ofWord (triWord (triFrame a b c k x) (triMono α β (K a) (K b) (K c))) := by
  have hx := hv.nodup
  have hinj : Function.Injective (triName a b c) := triName_injective
  have e : (x.flatMap (cableBlock K)).map (Sum.map (triName a b c) (triName a b c)) =
      x.flatMap (sixSub a b c (cableBase k) (tailBlock (ι × ℕ) 0 (K a))
        (tailBlock (ι × ℕ) 1 (K b)) (headBlock (ι × ℕ) 0 (K a)) (tailBlock (ι × ℕ) 2 (K c))
        (headBlock (ι × ℕ) 1 (K b)) (headBlock (ι × ℕ) 2 (K c))) := by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun l _ => map_triName_cableBlock hab hac hbc hK l
  have hval := (valid_flatMap_cableBlock hv K).map_injOn (f := triName a b c) hinj.injOn
  rw [← ArrowSpace.ofWord_map (triName a b c) _ hinj.injOn, e]
  rw [e] at hval
  obtain ⟨s₀, hs₀, hperm⟩ := siteFill_triMono_zero (ι × ℕ) α β (K a) (K b) (K c)
  refine ofWord_sixSub_eq_triWord hab hac hbc hx h1 h2 h3 k _ hval rfl rfl hs₀ hperm ?_ ?_ ?_ ?_
  · intro h
    rw [siteFill_triMono_one]
    cases α
    · exact absurd h (not_pair_infix_symm hx hα)
    · rfl
  · intro h
    rw [siteFill_triMono_one]
    cases α
    · rfl
    · exact absurd hα (not_pair_infix_symm hx h)
  · intro h
    rw [siteFill_triMono_two]
    cases β
    · exact absurd h (not_pair_infix_symm hx hβ)
    · rfl
  · intro h
    rw [siteFill_triMono_two]
    cases β
    · rfl
    · exact absurd hβ (not_pair_infix_symm hx h)

include hab hac hbc hv h1 h2 h3 hK hα hβ in
/-- The cabled word after the move has the class of the frame filled with the list of the
opposite position of the triangle. -/
private theorem ofWord_cable_triangleSwap_eq_triWord :
    ArrowSpace.ofWord ((triangleSwap a b c x).flatMap (cableBlock K)) =
      ArrowSpace.ofWord (triWord (triFrame a b c k x) (triMono (!α) (!β) (K a) (K b) (K c))) := by
  have hx := hv.nodup
  have ha : a ∈ tails x := mem_tails.2 (h1.elim (fun h => h.subset (by simp))
    fun h => h.subset (by simp))
  have hb : b ∈ tails x := mem_tails.2 (h1.elim (fun h => h.subset (by simp))
    fun h => h.subset (by simp))
  have hc : c ∈ tails x := mem_tails.2 (h2.elim (fun h => h.subset (by simp))
    fun h => h.subset (by simp))
  have hinj : Function.Injective (triName a b c) := triName_injective
  have e : ((triangleSwap a b c x).flatMap (cableBlock K)).map
        (Sum.map (triName a b c) (triName a b c)) =
      x.flatMap (sixSub a b c (cableBase k) (tailBlock (ι × ℕ) 1 (K b))
        (tailBlock (ι × ℕ) 0 (K a)) (tailBlock (ι × ℕ) 2 (K c)) (headBlock (ι × ℕ) 0 (K a))
        (headBlock (ι × ℕ) 2 (K c)) (headBlock (ι × ℕ) 1 (K b))) := by
    rw [triangleSwap_eq_map, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun l _ => ?_
    rw [map_triName_cableBlock hab hac hbc hK, sixSub_triPerm hab hac hbc]
  have hval := (valid_flatMap_cableBlock (hv.triangleSwap ha hb hc) K).map_injOn
    (f := triName a b c) hinj.injOn
  rw [← ArrowSpace.ofWord_map (triName a b c) _ hinj.injOn, e]
  rw [e] at hval
  obtain ⟨s₀, hs₀, hperm⟩ := siteFill_triMono_zero (ι × ℕ) (!α) (!β) (K a) (K b) (K c)
  refine ofWord_sixSub_eq_triWord hab hac hbc hx h1 h2 h3 k _ hval rfl rfl hs₀
    (List.perm_append_comm.trans hperm) ?_ ?_ ?_ ?_
  · intro h
    rw [siteFill_triMono_one]
    cases α
    · exact absurd h (not_pair_infix_symm hx hα)
    · rfl
  · intro h
    rw [siteFill_triMono_one]
    cases α
    · rfl
    · exact absurd hα (not_pair_infix_symm hx h)
  · intro h
    rw [siteFill_triMono_two]
    cases β
    · exact absurd h (not_pair_infix_symm hx hβ)
    · rfl
  · intro h
    rw [siteFill_triMono_two]
    cases β
    · rfl
    · exact absurd hβ (not_pair_infix_symm hx h)

end Sides

/-! ### The third Reidemeister move -/

omit [DecidableEq ι] in
/-- Two signed arrows whose signs have the product `1` have the same sign. -/
private theorem sgn_eq_of_mul_eq_one {a b : ι × ℤˣ} (h : a.2 * b.2 = 1) : sgn b = sgn a := by
  unfold sgn
  rcases Int.units_eq_one_or a.2 with ha | ha <;> rcases Int.units_eq_one_or b.2 with hb | hb <;>
    rw [ha, hb] at h ⊢ <;> first | rfl | exact absurd h (by decide)

omit [DecidableEq ι] in
/-- Two signed arrows whose signs have the product `-1` have opposite signs. -/
private theorem sgn_eq_neg_of_mul_eq_neg_one {a b : ι × ℤˣ} (h : a.2 * b.2 = -1) :
    sgn b = -sgn a := by
  unfold sgn
  rcases Int.units_eq_one_or a.2 with ha | ha <;> rcases Int.units_eq_one_or b.2 with hb | hb <;>
    rw [ha, hb] at h ⊢ <;> first | (exact absurd h (by decide)) | norm_num

/-- The third Reidemeister move, locally: for every choice `k` of the numbers of copies of
the other arrows and every degree `d`, the sums over the numbers of copies of the three
arrows `a`, `b`, `c` of the move, weighted by `sign ^ j / j!`, of the classes of the cabled
words agree before and after the move. -/
theorem expSum_cable_triangleSwap {x : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} (hv : Valid x)
    {a b c : ι × ℤˣ} (hac : a ≠ c) (h1 : Adjacent x (Sum.inl a) (Sum.inl b))
    (h2 : Adjacent x (Sum.inr a) (Sum.inl c)) (h3 : Adjacent x (Sum.inr b) (Sum.inr c))
    (s1 : a.2 * b.2 =
      orderSign x (Sum.inr a) (Sum.inl c) * orderSign x (Sum.inr b) (Sum.inr c))
    (k : ι × ℤˣ → ℕ) (d : ℕ) :
    expSum sgn {a, b, c} d (fun j => ArrowSpace.ofWord (x.flatMap
        (cableBlock fun y => if y ∈ ({a, b, c} : Finset (ι × ℤˣ)) then j y else k y))) =
      expSum sgn {a, b, c} d (fun j => ArrowSpace.ofWord ((triangleSwap a b c x).flatMap
        (cableBlock fun y => if y ∈ ({a, b, c} : Finset (ι × ℤˣ)) then j y else k y))) := by
  have hx := hv.nodup
  have hab : a ≠ b := by
    intro e
    rcases h1 with h | h <;> obtain ⟨u, w, rfl⟩ := pair_infix_iff.1 h <;>
      exact (nodup_pair hx).2.2.2.2 (by rw [e])
  have hbc : b ≠ c := by
    intro e
    rcases h3 with h | h <;> obtain ⟨u, w, rfl⟩ := pair_infix_iff.1 h <;>
      exact (nodup_pair hx).2.2.2.2 (by rw [e])
  have m1 : Sum.inl a ∈ x := h1.elim (fun h => h.subset (by simp)) fun h => h.subset (by simp)
  have m2 : Sum.inr a ∈ x := h2.elim (fun h => h.subset (by simp)) fun h => h.subset (by simp)
  have m3 : Sum.inr b ∈ x := h3.elim (fun h => h.subset (by simp)) fun h => h.subset (by simp)
  obtain ⟨Ψ, hΨ, hAB, hC⟩ := exists_triangleMap (triFrame a b c k x) (valid_triFrame k hv)
    (perm_triFrame k hab hac hbc hx m1 m2 m3)
  obtain ⟨α, hα⟩ : ∃ α : Bool,
      (if α then [Sum.inr a, Sum.inl c] else [Sum.inl c, Sum.inr a]) <:+: x :=
    h2.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  obtain ⟨β, hβ⟩ : ∃ β : Bool,
      (if β then [Sum.inr b, Sum.inr c] else [Sum.inr c, Sum.inr b]) <:+: x :=
    h3.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  have key : ∀ p q : ℕ × ℕ,
      ArrowSpace.ofWord (x.flatMap (cableBlock fun y =>
        if y ∈ ({a, b, c} : Finset (ι × ℤˣ)) then
          (if y = a then p.1 else if y = b then q.1 else if y = c then q.2 else 0) else k y)) =
        Ψ (MonoidAlgebra.of ℚ (FreeMonoid (Fin 3))
          (FreeMonoid.ofList ((triMono α β p.1 q.1 q.2).map Prod.fst))) ∧
      ArrowSpace.ofWord ((triangleSwap a b c x).flatMap (cableBlock fun y =>
        if y ∈ ({a, b, c} : Finset (ι × ℤˣ)) then
          (if y = a then p.1 else if y = b then q.1 else if y = c then q.2 else 0) else k y)) =
        Ψ (MonoidAlgebra.of ℚ (FreeMonoid (Fin 3))
          (FreeMonoid.ofList ((triMono (!α) (!β) p.1 q.1 q.2).map Prod.fst))) := by
    intro p q
    set K : ι × ℤˣ → ℕ := fun y => if y ∈ ({a, b, c} : Finset (ι × ℤˣ)) then
      (if y = a then p.1 else if y = b then q.1 else if y = c then q.2 else 0) else k y with hKdef
    have Ka : K a = p.1 := by simp [hKdef]
    have Kb : K b = q.1 := by simp [hKdef, hab.symm]
    have Kc : K c = q.2 := by simp [hKdef, hac.symm, hbc.symm]
    have hK : ∀ y, y ≠ a → y ≠ b → y ≠ c → K y = k y := fun y n1 n2 n3 => by
      simp [hKdef, n1, n2, n3]
    have L := ofWord_cable_eq_triWord hab hac hbc hv h1 h2 h3 hK hα hβ
    have R := ofWord_cable_triangleSwap_eq_triWord hab hac hbc hv h1 h2 h3 hK hα hβ
    rw [Ka, Kb, Kc] at L R
    rw [hΨ _ (triMono_nodup _ _ _ _ _), hΨ _ (triMono_nodup _ _ _ _ _)]
    exact ⟨L, R⟩
  have o2 : orderSign x (Sum.inr a) (Sum.inl c) = if α then 1 else -1 := by
    unfold orderSign
    cases α
    · exact if_neg (not_pair_infix_symm hx hα)
    · exact if_pos hα
  have o3 : orderSign x (Sum.inr b) (Sum.inr c) = if β then 1 else -1 := by
    unfold orderSign
    cases β
    · exact if_neg (not_pair_infix_symm hx hβ)
    · exact if_pos hβ
  rw [o2, o3] at s1
  have eL := fun p q : ℕ × ℕ => (key p q).1
  have eR := fun p q : ℕ × ℕ => (key p q).2
  rw [expSum_triple hab hac hbc, expSum_triple hab hac hbc]
  simp only [eL, eR, of_triMono]
  cases α <;> cases β <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false] at s1 ⊢
  · rw [sgn_eq_of_mul_eq_one (a := a) (b := b) (by simpa using s1)]
    exact (exp_triple_comm Ψ (triGen 0) (triGen 1) (triGen 2) hAB hC (sgn a) (sgn c) d).symm
  · rw [sgn_eq_neg_of_mul_eq_neg_one (a := a) (b := b) (by simpa using s1)]
    exact (exp_triple_comm_neg Ψ (triGen 0) (triGen 1) (triGen 2) hAB hC (sgn a) (sgn c) d).symm
  · rw [sgn_eq_neg_of_mul_eq_neg_one (a := a) (b := b) (by simpa using s1)]
    exact exp_triple_comm_neg Ψ (triGen 0) (triGen 1) (triGen 2) hAB hC (sgn a) (sgn c) d
  · rw [sgn_eq_of_mul_eq_one (a := a) (b := b) (by simpa using s1)]
    exact exp_triple_comm Ψ (triGen 0) (triGen 1) (triGen 2) hAB hC (sgn a) (sgn c) d
end WKnot


end
