import Canon.Lemmas.WFoam.Diagram
import Mathlib.Tactic.FinCases

/-!
# The wen parity of the edges of a foam diagram

The relations of w-tangled foams keep, for every edge of a diagram that does not end at a cap,
the parity of the number of its wens, corrected at the ends that are legs of a vertex of type
`false` (the twisted vertex relation removes three wens around a vertex and changes its type).
This is the invariant `WFoamB.Diagram.edgeParities`; it is used in the tests of
`Canon/WFoam/Foam.lean` to show that the wen is not removed by the relations.
-/

namespace WFoamB

open Diagram

/-- Whether an end is a cap. -/
def End.isCap : End → Bool
  | End.cap _ => true
  | _ => false

/-- Whether an end is a leg of a vertex of type `false`, the types of the vertices being
`vs`. -/
def End.twist (vs : List Bool) : End → Bool
  | End.leg v _ => !vs.getD v true
  | _ => false

/-- The reduced wen parity of an edge with `n` wens from the end `a` to the end `b`, where
`tw` says which ends are twisted: `false` for an edge that starts or stops at a cap, and
otherwise the parity of `n`, changed once for each of the two ends that is twisted. -/
def edgeParity (tw : End → Bool) (a : End) (n : ℕ) (b : End) : Bool :=
  !(a.isCap || b.isCap) && (decide (n % 2 = 1) != (tw a != tw b))

/-- The edges in the list `l` with their reduced wen parities: for each edge the end where it
starts, its reduced wen parity and the end where it stops. -/
def edgeParitiesOf (tw : End → Bool) (l : List Strand) : List (End × Bool × End) :=
  l.map fun s => (s.1, edgeParity tw s.1 (wenCount s.2.1) s.2.2, s.2.2)

/-- The edges of a diagram with their reduced wen parities, the twisted ends being the legs
of the vertices of type `false`. -/
def Diagram.edgeParities {σ : Type} (d : Diagram σ) : List (End × Bool × End) :=
  edgeParitiesOf (End.twist d.vertices) d.strands

/-- An edge with its number of wens modulo two. -/
def wenKey (s : Strand) : End × ℕ × End :=
  (s.1, wenCount s.2.1 % 2, s.2.2)

/-- The reduced wen parity of an edge depends on its number of wens only modulo two. -/
theorem edgeParity_mod (tw : End → Bool) (a : End) (n : ℕ) (b : End) :
    edgeParity tw a (n % 2) b = edgeParity tw a n b := by
  simp [edgeParity]

/-- Two lists of edges with the same ends and the same numbers of wens modulo two, in the same
order, have the same reduced wen parities. -/
theorem edgeParitiesOf_eq_of_wenKey (tw : End → Bool) {l l' : List Strand}
    (h : l'.map wenKey = l.map wenKey) : edgeParitiesOf tw l' = edgeParitiesOf tw l := by
  have key : ∀ l : List Strand, edgeParitiesOf tw l =
      (l.map wenKey).map fun k => (k.1, edgeParity tw k.1 k.2.1 k.2.2, k.2.2) := by
    intro l
    unfold edgeParitiesOf
    rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp [wenKey, edgeParity_mod]
  rw [key, key, h]

/-- Changing the word of every edge by a map that keeps the number of wens modulo two. -/
theorem map_wenKey_of_map (l : List Strand) (Φ : Strand → List Mark)
    (hΦ : ∀ s ∈ l, wenCount (Φ s) % 2 = wenCount s.2.1 % 2) :
    (l.map fun s => (s.1, Φ s, s.2.2)).map wenKey = l.map wenKey := by
  rw [List.map_map]
  refine List.map_congr_left fun s hs => ?_
  simp [wenKey, hΦ s hs]

/-- The diagram `d'` has the types of vertices of `d` and the edges of `d`, in the same
order, with the same numbers of wens modulo two. -/
def WenSame {σ τ : Type} (d : Diagram σ) (d' : Diagram τ) : Prop :=
  d'.vertices = d.vertices ∧ d'.strands.map wenKey = d.strands.map wenKey

/-- Two diagrams related by `WenSame` have the same reduced wen parities of their edges. -/
theorem WenSame.edgeParities_eq {σ τ : Type} {d : Diagram σ} {d' : Diagram τ}
    (h : WenSame d d') : d'.edgeParities = d.edgeParities := by
  unfold Diagram.edgeParities
  rw [h.1]
  exact edgeParitiesOf_eq_of_wenKey _ h.2

/-- The relation `WenSame` is transitive. -/
theorem WenSame.trans {σ τ υ : Type} {d : Diagram σ} {d' : Diagram τ} {d'' : Diagram υ}
    (h : WenSame d d') (h' : WenSame d' d'') : WenSame d d'' :=
  ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- Applying to every letter of a word a function that sends wens, and only wens, to wens keeps the
number of wens. -/
theorem wenCount_map (f : Mark → Mark) (hf : ∀ z, f z = Mark.wen ↔ z = Mark.wen)
    (w : List Mark) : wenCount (w.map f) = wenCount w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [wenCount, List.map_cons, List.count_cons] at ih ⊢
    rw [ih]
    congr 1
    by_cases h : a = Mark.wen
    · subst h
      simp [(hf Mark.wen).2 rfl]
    · have h' : f a ≠ Mark.wen := fun h2 => h ((hf a).1 h2)
      simp [h, h']

/-- Replacing every letter of a word by a word that has one wen when the letter is a wen and no wen
otherwise keeps the number of wens. -/
theorem wenCount_flatMap (f : Mark → List Mark)
    (hf : ∀ z, wenCount (f z) = if z = Mark.wen then 1 else 0) (w : List Mark) :
    wenCount (w.flatMap f) = wenCount w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [wenCount, List.flatMap_cons, List.count_append, List.count_cons] at ih hf ⊢
    rw [ih, hf a]
    by_cases h : a = Mark.wen
    · simp [h]
      omega
    · simp [h]

/-- Removing the letters of a word that fail a test which the wen passes keeps the number of its
wens. -/
theorem wenCount_filter (p : Mark → Bool) (hp : p Mark.wen = true) (w : List Mark) :
    wenCount (w.filter p) = wenCount w :=
  List.count_filter hp

/-- A diagram `d'` with the types of vertices of `d`, whose edges are those of `d` with new words
that have the old numbers of wens modulo two, satisfies `WenSame d d'`. -/
theorem wenSame_of_map {σ τ : Type} {d : Diagram σ} {d' : Diagram τ} (Φ : Strand → List Mark)
    (hv : d'.vertices = d.vertices)
    (hs : d'.strands = d.strands.map fun s => (s.1, Φ s, s.2.2))
    (hΦ : ∀ s ∈ d.strands, wenCount (Φ s) % 2 = wenCount s.2.1 % 2) : WenSame d d' :=
  ⟨hv, by rw [hs]; exact map_wenKey_of_map _ Φ hΦ⟩

/-- Applying to every mark of a diagram `d` a function that sends wens, and only wens, to wens gives
a diagram related to `d` by `WenSame`. -/
theorem wenSame_mapMarks {σ : Type} (d : Diagram σ) (f : Mark → Mark)
    (hf : ∀ z, f z = Mark.wen ↔ z = Mark.wen) : WenSame d (d.mapMarks f) :=
  wenSame_of_map (fun s => s.2.1.map f) rfl rfl fun s _ => by rw [wenCount_map f hf]

/-- Replacing every mark of a diagram `d` by a word that has one wen when the mark is a wen and no
wen otherwise gives a diagram related to `d` by `WenSame`. -/
theorem wenSame_bindMarks {σ : Type} (d : Diagram σ) (f : Mark → List Mark)
    (hf : ∀ z, wenCount (f z) = if z = Mark.wen then 1 else 0) : WenSame d (d.bindMarks f) :=
  wenSame_of_map (fun s => s.2.1.flatMap f) rfl rfl fun s _ => by rw [wenCount_flatMap f hf]

/-- Applying to every word of a diagram `d` a function that keeps the number of wens modulo two
gives a diagram related to `d` by `WenSame`. -/
theorem wenSame_mapWords {σ : Type} (d : Diagram σ) (g : List Mark → List Mark)
    (hg : ∀ w, wenCount (g w) % 2 = wenCount w % 2) : WenSame d (d.mapWords g) :=
  wenSame_of_map (fun s => g s.2.1) rfl rfl fun _ _ => hg _

/-- Replacing the attributes of the chords of a diagram `d` gives a diagram related to `d` by
`WenSame`. -/
theorem wenSame_setChords {σ τ : Type} (d : Diagram σ) (cs : List τ) :
    WenSame d (d.setChords cs) :=
  ⟨rfl, rfl⟩

/-- Renaming the chords of a mark gives a wen exactly when the mark is a wen. -/
theorem mark_map_eq_wen (f : ℕ → ℕ) (z : Mark) :
    Mark.map f z = Mark.wen ↔ z = Mark.wen := by
  rcases z with (c | c) | u
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Putting a mark that is not a wen on an edge of a diagram `d`, nearest to one of its ends, gives
a diagram related to `d` by `WenSame`. -/
theorem wenSame_insertAt {σ : Type} (d : Diagram σ) (ε : End) (x : Mark) (hx : x ≠ Mark.wen) :
    WenSame d (insertAt ε x d) := by
  refine wenSame_of_map (fun s => if s.1 = ε then x :: s.2.1 else
    if s.2.2 = ε then s.2.1 ++ [x] else s.2.1) rfl ?_ fun s _ => ?_
  · change d.strands.map _ = _
    refine List.map_congr_left fun s _ => ?_
    by_cases h1 : s.1 = ε
    · simp [h1]
    · by_cases h2 : s.2.2 = ε <;> simp [h1, h2]
  · have hx' : Mark.wen ≠ x := fun h => hx h.symm
    by_cases h1 : s.1 = ε
    · simp [h1, wenCount, hx]
    · by_cases h2 : s.2.2 = ε <;> simp [h1, h2, wenCount, List.count_append, hx]

/-- The diagram `compact d`, in which the chords without marks are forgotten and the others
renumbered, is related to `d` by `WenSame`. -/
theorem wenSame_compact {σ : Type} (d : Diagram σ) : WenSame d (compact d) :=
  (wenSame_mapMarks d _ (mark_map_eq_wen _)).trans (wenSame_setChords _ _)

/-- Removing chords of a diagram `d`, together with their marks, gives a diagram related to `d` by
`WenSame`. -/
theorem wenSame_removeChords {σ : Type} (cs : List ℕ) (d : Diagram σ) :
    WenSame d (removeChords cs d) := by
  refine WenSame.trans ?_ (wenSame_compact _)
  exact wenSame_of_map (fun s => s.2.1.filter fun x => decide (∀ c ∈ cs, x.chord ≠ some c))
    rfl rfl fun s _ => by rw [wenCount_filter _ (by simp [Mark.chord])]

/-- Exchanging two marks of a diagram `d` that are not wens gives a diagram related to `d` by
`WenSame`. -/
theorem wenSame_swapMarks {σ : Type} (d : Diagram σ) (x y : Mark) (hx : x ≠ Mark.wen)
    (hy : y ≠ Mark.wen) : WenSame d (d.swapMarks x y) := by
  refine wenSame_mapMarks d _ fun z => ?_
  by_cases hz : z = Mark.wen
  · subst hz
    simp [Ne.symm hx, Ne.symm hy]
  · simp only [hz, iff_false]
    split_ifs <;> assumption

/-- Exchanging the numbers of two chords of a diagram `d` gives a diagram related to `d` by
`WenSame`. -/
theorem wenSame_swapChords {σ : Type} (d : Diagram σ) (a b : ℕ) :
    WenSame d (d.swapChords a b) :=
  (wenSame_mapMarks d _ (mark_map_eq_wen _)).trans (wenSame_setChords _ _)

/-- The skeleton of a diagram `d` is related to `d` by `WenSame`. -/
theorem wenSame_skeleton {σ τ : Type} (d : Diagram σ) :
    WenSame d (d.skeleton : Diagram τ) :=
  wenSame_of_map (fun s => s.2.1.filter fun x => decide (x = Mark.wen)) rfl rfl
    fun s _ => by rw [wenCount_filter _ (by simp)]

/-- The word `swapAdj x y w` is a permutation of the word `w`. -/
theorem swapAdj_perm (x y : Mark) : ∀ w : List Mark, (swapAdj x y w).Perm w
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | a :: b :: t => by
    unfold swapAdj
    split_ifs
    · exact List.Perm.swap a b t
    · exact (swapAdj_perm x y (b :: t)).cons a

/-- The word `swapAdj x y w` has as many wens as the word `w`. -/
theorem wenCount_swapAdj (x y : Mark) (w : List Mark) :
    wenCount (swapAdj x y w) = wenCount w :=
  (swapAdj_perm x y w).count_eq _

/-- Removing two consecutive wens from a word keeps the number of wens modulo two. -/
theorem wenCount_dropWens : ∀ w : List Mark, wenCount (dropWens w) % 2 = wenCount w % 2
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    unfold dropWens
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      simp only [wenCount, List.count_cons_self]
      omega
    · have ih := wenCount_dropWens (b :: t)
      simp only [wenCount, List.count_cons] at ih ⊢
      omega

/-- The tail of a chord is not a wen. -/
theorem over_ne_wen (c : ℕ) : Mark.over c ≠ Mark.wen :=
  Sum.inl_ne_inr

/-- The head of a chord is not a wen. -/
theorem under_ne_wen (c : ℕ) : Mark.under c ≠ Mark.wen :=
  Sum.inl_ne_inr

/-- The fourth Reidemeister move `moveR4 up v c` gives a diagram related to the given one by
`WenSame`. -/
theorem wenSame_moveR4 (up : Bool) (v c : ℕ) (d : Diagram Bool) :
    WenSame d (moveR4 up v c d) := by
  unfold moveR4
  refine ((wenSame_bindMarks d _ fun z => ?_).trans ((wenSame_insertAt _ _ _ ?_).trans
    (wenSame_insertAt _ _ _ ?_))).trans (wenSame_setChords _ _)
  · by_cases hz : z = Mark.wen
    · subst hz
      cases up <;> rfl
    · simp only [hz, if_false]
      split_ifs <;> cases up <;>
        first | rfl | exact List.count_eq_zero.mpr (by simpa using Ne.symm hz)
  · cases up <;> exact Sum.inl_ne_inr
  · cases up <;> exact Sum.inl_ne_inr

/-! ### The wen relations at a cap and at a vertex -/

/-- Removing the mark nearest to a cap does not change the reduced wen parities. -/
theorem edgeParities_dropAt_cap {σ : Type} (k : ℕ) (d : Diagram σ) :
    (dropAt (End.cap k) d).edgeParities = d.edgeParities := by
  change List.map _ (List.map _ d.strands) = List.map _ d.strands
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  by_cases h1 : s.1 = End.cap k
  · simp [h1, edgeParity, End.isCap]
  · by_cases h2 : s.2.2 = End.cap k
    · simp [h1, h2, edgeParity, End.isCap]
    · simp only [Function.comp_apply, h1, h2, if_false]
      rfl

/-- The twist function `tw` changed at the end `ε`. -/
def flipAt (tw : End → Bool) (ε : End) : End → Bool :=
  fun x => if x = ε then !tw x else tw x

/-- In a list of edges whose ends are pairwise different, every edge starts and stops at different
ends. -/
theorem ends_ne_of_nodup {l : List Strand} (hl : (l.flatMap fun s => [s.1, s.2.2]).Nodup)
    {s : Strand} (hs : s ∈ l) : s.1 ≠ s.2.2 := by
  have h := (List.nodup_flatMap.1 hl).1 s hs
  intro h'
  rw [h'] at h
  simp at h

/-- In a list of edges whose ends are pairwise different, two edges that start or stop at the same
end are equal. -/
theorem eq_of_common_end {l : List Strand} (hl : (l.flatMap fun s => [s.1, s.2.2]).Nodup)
    {s s' : Strand} (hs : s ∈ l) (hs' : s' ∈ l) {ε : End} (h : s.1 = ε ∨ s.2.2 = ε)
    (h' : s'.1 = ε ∨ s'.2.2 = ε) : s = s' := by
  by_contra hne
  have hp := (List.nodup_flatMap.1 hl).2
  have : Std.Symm (Function.onFun List.Disjoint fun s : Strand => [s.1, s.2.2]) :=
    ⟨fun _ _ hab => List.Disjoint.symm hab⟩
  have hd := hp.forall hs hs' hne
  have h1 : ε ∈ [s.1, s.2.2] := by
    rcases h with h | h <;> simp [h]
  have h2 : ε ∈ [s'.1, s'.2.2] := by
    rcases h' with h | h <;> simp [h]
  exact hd h1 h2

/-- Removing a wen that is the mark nearest to the end `ε` has the effect, on the reduced wen
parities, of changing the twist at `ε`. -/
theorem edgeParitiesOf_dropAt {σ : Type} (tw : End → Bool) (ε : End) (d : Diagram σ)
    (hd : d.strandEnds.Nodup) (h : NextTo Mark.wen ε d) :
    edgeParitiesOf tw (dropAt ε d).strands = edgeParitiesOf (flipAt tw ε) d.strands := by
  change List.map _ (List.map _ d.strands) = List.map _ d.strands
  rw [List.map_map]
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨s', hs', h'⟩ := h
  have hne := ends_ne_of_nodup hd hs
  by_cases h1 : s.1 = ε
  · have hss : s = s' := eq_of_common_end hd hs hs' (Or.inl h1) (h'.imp And.left And.left)
    subst hss
    have h2 : s.2.2 ≠ ε := fun h2 => hne (h1.trans h2.symm)
    have hw : s.2.1.head? = some Mark.wen := by
      rcases h' with h' | h'
      · exact h'.2
      · exact absurd h'.1 h2
    obtain ⟨a, w, b⟩ := s
    cases w with
    | nil => simp at hw
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at hw
      subst hw
      simp only at h1 h2
      subst h1
      have h3 : ¬ b = a := h2
      simp [edgeParity, flipAt, wenCount, h3]
      cases a.isCap <;> cases b.isCap <;> cases tw a <;> cases tw b <;>
        rcases Nat.mod_two_eq_zero_or_one (List.count Mark.wen t) with h | h <;>
        simp [h, Nat.add_mod]
  · by_cases h2 : s.2.2 = ε
    · have hss : s = s' := eq_of_common_end hd hs hs' (Or.inr h2) (h'.imp And.left And.left)
      subst hss
      have hw : s.2.1.getLast? = some Mark.wen := by
        rcases h' with h' | h'
        · exact absurd h'.1 h1
        · exact h'.2
      obtain ⟨a, w, b⟩ := s
      simp only at h1 h2 hw
      subst h2
      obtain ⟨t, rfl⟩ : ∃ t, w = t ++ [Mark.wen] := by
        rcases List.eq_nil_or_concat w with rfl | ⟨t, x, rfl⟩
        · simp at hw
        · rw [List.concat_eq_append, List.getLast?_append] at hw
          simp at hw
          exact ⟨t, by rw [List.concat_eq_append, hw]⟩
      have h3 : ¬ a = b := h1
      simp [edgeParity, flipAt, wenCount, h3, List.count_append]
      cases a.isCap <;> cases b.isCap <;> cases tw a <;> cases tw b <;>
        rcases Nat.mod_two_eq_zero_or_one (List.count Mark.wen t) with h | h <;>
        simp [h, Nat.add_mod]
    · simp [h1, h2, flipAt, edgeParity]

/-- Removing the mark nearest to an end of an edge does not change the ends of the edges of a
diagram. -/
theorem strandEnds_dropAt {σ : Type} (ε : End) (d : Diagram σ) :
    (dropAt ε d).strandEnds = d.strandEnds := by
  change List.flatMap _ (List.map _ d.strands) = List.flatMap _ d.strands
  rw [List.flatMap_map]
  refine List.flatMap_congr fun s _ => ?_
  by_cases h1 : s.1 = ε
  · simp [h1]
  · by_cases h2 : s.2.2 = ε <;> simp [h1, h2]

/-- The twisted vertex relation does not change the reduced wen parities: each of the three
edges at the vertex loses a wen, and the type of the vertex changes. -/
theorem edgeParities_moveTV {d d' : Diagram Bool} (hd : d.Valid) (h : MoveTV d d') :
    d'.edgeParities = d.edgeParities := by
  obtain ⟨v, hv, h0, h1, h2, rfl⟩ := h
  have hn : d.strandEnds.Nodup := (List.Perm.nodup_iff hd.1).2 d.nodup_skeletonEnds
  have hn1 : (dropAt (End.leg v 0) d).strandEnds.Nodup := by rwa [strandEnds_dropAt]
  have hn2 : (dropAt (End.leg v 1) (dropAt (End.leg v 0) d)).strandEnds.Nodup := by
    rwa [strandEnds_dropAt]
  change edgeParitiesOf (End.twist (d.vertices.modify v not))
    (dropAt (End.leg v 2) (dropAt (End.leg v 1) (dropAt (End.leg v 0) d))).strands = _
  rw [edgeParitiesOf_dropAt _ _ _ hn2 h2, edgeParitiesOf_dropAt _ _ _ hn1 h1,
    edgeParitiesOf_dropAt _ _ _ hn h0]
  unfold Diagram.edgeParities
  congr 1
  funext x
  have hv' : v < d.vertices.length := List.mem_range.1 hv
  have hleg : ∀ {v v' : ℕ} {l l' : Leg}, End.leg v l = End.leg v' l' → v = v' ∧ l = l' :=
    fun h => Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
  rcases x with i | ⟨v', l⟩ | c
  · rfl
  · change flipAt (flipAt (flipAt _ _) _) _ (End.leg v' l) = End.twist _ (End.leg v' l)
    by_cases hvv : v' = v
    · subst hvv
      have hget : (Option.map not d.vertices[v']?).getD true = !d.vertices[v']?.getD true := by
        rw [List.getElem?_eq_getElem hv']
        rfl
      have e01 : (End.leg v' 0 : End) ≠ End.leg v' 1 := fun h => absurd (hleg h).2 (by decide)
      have e02 : (End.leg v' 0 : End) ≠ End.leg v' 2 := fun h => absurd (hleg h).2 (by decide)
      have e12 : (End.leg v' 1 : End) ≠ End.leg v' 2 := fun h => absurd (hleg h).2 (by decide)
      fin_cases l
      · simp [flipAt, End.twist, hget, e01, e02]
      · simp [flipAt, End.twist, hget, e01.symm, e12]
      · simp [flipAt, End.twist, hget, e02.symm, e12.symm]
    · have hne : ∀ l', (End.leg v' l : End) ≠ End.leg v l' := fun l' h => hvv (hleg h).1
      have hget : (d.vertices.modify v not)[v']?.getD true = d.vertices[v']?.getD true := by
        rw [List.getElem?_modify]
        simp [Ne.symm hvv]
      simp [flipAt, End.twist, hget, hne]
  · rfl

/-! ### Invariance -/

/-- The relations of w-tangled foams keep the reduced wen parities of the edges, up to the
order of the edges. -/
theorem WRel.edgeParities_perm {d d' : Diagram Bool} (h : WRel d d') :
    d'.edgeParities.Perm d.edgeParities := by
  have key : ∀ {e : Diagram Bool}, WenSame d e → e.edgeParities.Perm d.edgeParities :=
    fun h => List.Perm.of_eq h.edgeParities_eq
  rcases h with ⟨hd, -, h | h | h | h | h | h | h | h⟩ | ⟨hd, -, h | h | h | h⟩
  · obtain ⟨-, hv, -, -, hs, -⟩ := h
    unfold Diagram.edgeParities
    rw [hv]
    exact hs.map _
  · obtain ⟨a, -, b, -, rfl⟩ := h
    exact key (wenSame_swapChords d a b)
  · obtain ⟨c, -, -, rfl⟩ := h
    exact key (wenSame_swapMarks d _ _ (over_ne_wen c) (under_ne_wen c))
  · obtain ⟨a, -, b, -, -, -, -, rfl⟩ := h
    exact key (wenSame_removeChords _ d)
  · obtain ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ := h
    exact key (((wenSame_swapMarks d _ _ (over_ne_wen a) (over_ne_wen b)).trans
      (wenSame_swapMarks _ _ _ (under_ne_wen a) (over_ne_wen c))).trans
      (wenSame_swapMarks _ _ _ (under_ne_wen b) (under_ne_wen c)))
  · obtain ⟨up, v, -, c, -, -, rfl⟩ := h
    exact key (wenSame_moveR4 up v c d)
  · obtain ⟨a, -, b, -, -, rfl⟩ := h
    exact key (wenSame_swapMarks d _ _ (over_ne_wen a) (over_ne_wen b))
  · obtain ⟨c, -, k, -, -, rfl⟩ := h
    exact key (wenSame_removeChords _ d)
  · obtain ⟨c, -, rfl | ⟨-, rfl⟩⟩ := h
    · exact key (wenSame_mapWords d _ fun w => by rw [wenCount_swapAdj])
    · exact key ((wenSame_mapWords d _ fun w => by rw [wenCount_swapAdj]).trans
        (wenSame_setChords _ _))
  · rw [show d' = d.mapWords dropWens from h]
    exact key (wenSame_mapWords d _ wenCount_dropWens)
  · obtain ⟨k, -, -, rfl⟩ := h
    exact List.Perm.of_eq (edgeParities_dropAt_cap k d)
  · exact List.Perm.of_eq (edgeParities_moveTV hd h)

/-- Forgetting the crossings keeps the reduced wen parities of the edges. -/
theorem Forget.edgeParities_eq {d d' : Diagram Bool} (h : Forget d d') :
    d'.edgeParities = d.edgeParities := by
  obtain ⟨-, rfl⟩ := h
  exact (wenSame_skeleton d).edgeParities_eq

/-- Diagrams joined by a chain of relations of w-tangled foams and of forgetting crossings,
in either direction, have the same reduced wen parities of their edges, up to the order of
the edges. -/
theorem edgeParities_perm_of_eqvGen {d d' : Diagram Bool}
    (h : Relation.EqvGen (fun d d' => WRel d d' ∨ Forget d d') d d') :
    d'.edgeParities.Perm d.edgeParities := by
  induction h with
  | rel a b h =>
    rcases h with h | h
    · exact h.edgeParities_perm
    · exact List.Perm.of_eq h.edgeParities_eq
  | refl a => exact List.Perm.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih2.trans ih1

end WFoamB
