import Canon.Lemmas.WFoam.ArrowWenFree
import Canon.Lemmas.WFoam.RelSpan.Fuse
import Canon.Lemmas.WFoam.GroupLikeOps

/-!
# The diagram of some of the chords

For a diagram `d` and a set `S` of numbers, `WFoamB.Diagram.kept d S` is the diagram with the
chords in `S` only, numbered in the order of their old numbers: the number `c` becomes the
number `WFoamB.rank S c` of the members of `S` below `c`. Since the new numbers depend on `S`
only, two diagrams that differ by a local change of their words keep differing by it. Keeping
some chords twice is keeping them once (`WFoamB.Diagram.kept_kept`), and it commutes with the
disjoint union (`WFoamB.Diagram.kept_juxt`) and with the action of wiring diagrams
(`WFoamB.Diagram.kept_rewire`); for a valid diagram it is `WFoamB.Diagram.removeChords` of the
other chords (`WFoamB.Diagram.removeChords_eq_kept`).
-/

namespace WFoamB

/-- The number of members of `S` below `c`. -/
def rank (S : Finset ℕ) (c : ℕ) : ℕ :=
  ((List.range c).filter fun k => decide (k ∈ S)).length

/-- No number is below `0`. -/
@[simp] theorem rank_zero (S : Finset ℕ) : rank S 0 = 0 := rfl

/-- The members below `c + 1` are those below `c`, and `c` if it is a member. -/
theorem rank_succ (S : Finset ℕ) (c : ℕ) : rank S (c + 1) = rank S c + if c ∈ S then 1 else 0 := by
  unfold rank
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : c ∈ S <;> simp [h]

/-- The rank grows with the number. -/
theorem rank_mono (S : Finset ℕ) : Monotone (rank S) :=
  monotone_nat_of_le_succ fun c => by rw [rank_succ]; exact Nat.le_add_right _ _

/-- A member has a smaller rank than every larger number. -/
theorem rank_lt_rank {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (h : a < b) : rank S a < rank S b := by
  refine lt_of_lt_of_le ?_ (rank_mono S h)
  rw [rank_succ, if_pos ha]
  exact Nat.lt_succ_self _

/-- Different members have different ranks. -/
theorem rank_injOn (S : Finset ℕ) : Set.InjOn (rank S) ↑S := by
  intro a ha b hb h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (rank_lt_rank ha hab).ne
  · exact hab
  · exact absurd h.symm (rank_lt_rank hb hab).ne

/-- The rank of a number in a set that contains all smaller numbers is the number. -/
theorem rank_eq_self {S : Finset ℕ} {c : ℕ} (h : ∀ k < c, k ∈ S) : rank S c = c := by
  unfold rank
  rw [List.filter_eq_self.2 fun k hk => decide_eq_true (h k (List.mem_range.1 hk)),
    List.length_range]

/-- The rank in a set without smaller numbers is `0`. -/
theorem rank_eq_zero {S : Finset ℕ} {c : ℕ} (h : ∀ k < c, k ∉ S) : rank S c = 0 := by
  unfold rank
  rw [List.filter_eq_nil_iff.2 fun k hk => by simpa using h k (List.mem_range.1 hk)]
  rfl

/-- Two sets with the same members below `c` give `c` the same rank. -/
theorem rank_congr {S T : Finset ℕ} {c : ℕ} (h : ∀ k < c, k ∈ S ↔ k ∈ T) :
    rank S c = rank T c := by
  unfold rank
  rw [List.filter_congr fun k hk => decide_eq_decide.2 (h k (List.mem_range.1 hk))]

/-- The rank of `c` in a set within the numbers below `c` is the number of its members. -/
theorem rank_eq_card {S : Finset ℕ} {c : ℕ} (h : ∀ k ∈ S, k < c) : rank S c = S.card := by
  unfold rank
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine congrArg Finset.card (Finset.ext fun k => ?_)
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun hk => hk.2, fun hk => ⟨h k hk, hk⟩⟩

/-- The members of `S` whose rank lies in `T`. -/
def keptOf (S T : Finset ℕ) : Finset ℕ :=
  S.filter fun c => rank S c ∈ T

/-- The rank in `T` of the rank in `S` is the rank in the members of `S` with rank in `T`. -/
theorem rank_rank (S T : Finset ℕ) (c : ℕ) : rank T (rank S c) = rank (keptOf S T) c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [rank_succ S, rank_succ (keptOf S T)]
    by_cases hc : c ∈ S
    · rw [if_pos hc, rank_succ T, ih]
      simp [keptOf, hc]
    · rw [if_neg hc, if_neg (show c ∉ keptOf S T by simp [keptOf, hc]), Nat.add_zero, Nat.add_zero,
        ih]

/-- The members of `U` whose rank is that of a member of a subset `S` of `U` are those of
`S`. -/
theorem keptOf_image_rank {S U : Finset ℕ} (h : S ⊆ U) : keptOf U (S.image (rank U)) = S := by
  ext c
  simp only [keptOf, Finset.mem_filter, Finset.mem_image]
  exact ⟨fun ⟨hc, x, hx, hxc⟩ => rank_injOn U (h hx) hc hxc ▸ hx,
    fun hc => ⟨h hc, c, hc, rfl⟩⟩

/-- The ranks of the members of a set are the numbers below its number of members. -/
theorem image_rank_eq_range (U : Finset ℕ) : U.image (rank U) = Finset.range U.card := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_range.2 ?_
    rw [← rank_eq_card (S := U) (c := U.sup id + 1) fun k hk =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)]
    exact rank_lt_rank hc (Nat.lt_succ_of_le (Finset.le_sup (f := id) hc))
  · rw [Finset.card_range, Finset.card_image_of_injOn (rank_injOn U)]

/-- The numbers `k` such that `n + k` is a member of `S`. -/
def shiftedSet (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (S.filter fun k => n ≤ k).image fun k => k - n

/-- Membership in the shifted set. -/
theorem mem_shiftedSet {S : Finset ℕ} {n k : ℕ} : k ∈ shiftedSet S n ↔ n + k ∈ S := by
  simp only [shiftedSet, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨j, ⟨hj, hn⟩, rfl⟩
    rwa [Nat.add_sub_cancel' hn]
  · exact fun h => ⟨n + k, ⟨h, Nat.le_add_right n k⟩, Nat.add_sub_cancel_left n k⟩

/-- The rank of a shifted number. -/
theorem rank_add (S : Finset ℕ) (n c : ℕ) :
    rank S (n + c) = rank S n + rank (shiftedSet S n) c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [← Nat.add_assoc, rank_succ, ih, rank_succ]
    simp only [mem_shiftedSet]
    omega

namespace Mark

/-- Whether a mark is a wen or a passage of a chord in `S`. -/
def within (S : Finset ℕ) (x : Mark) : Bool :=
  x.chord.all fun c => decide (c ∈ S)

/-- A wen is within every set. -/
@[simp] theorem within_wen (S : Finset ℕ) : within S Mark.wen = true := rfl

/-- The tail of a chord is within `S` exactly when the chord is. -/
@[simp] theorem within_over (S : Finset ℕ) (c : ℕ) :
    within S (Mark.over c) = decide (c ∈ S) := rfl

/-- The head of a chord is within `S` exactly when the chord is. -/
@[simp] theorem within_under (S : Finset ℕ) (c : ℕ) :
    within S (Mark.under c) = decide (c ∈ S) := rfl

/-- The word left when only the passages of the chords in `S` are kept, renumbered. -/
def keep (S : Finset ℕ) (w : List Mark) : List Mark :=
  (w.filter (within S)).map (Mark.map (rank S))

/-- Keeping chords leaves the empty word empty. -/
@[simp] theorem keep_nil (S : Finset ℕ) : keep S [] = [] := rfl

/-- Keeping chords respects concatenation. -/
theorem keep_append (S : Finset ℕ) (u v : List Mark) :
    keep S (u ++ v) = keep S u ++ keep S v := by
  unfold keep
  rw [List.filter_append, List.map_append]

/-- Keeping chords respects reversal. -/
theorem keep_reverse (S : Finset ℕ) (u : List Mark) :
    keep S u.reverse = (keep S u).reverse := by
  unfold keep
  rw [List.filter_reverse, List.map_reverse]

/-- The word of one kept mark. -/
theorem keep_singleton {S : Finset ℕ} {x : Mark} (h : within S x = true) :
    keep S [x] = [Mark.map (rank S) x] := by
  unfold keep
  rw [List.filter_cons_of_pos h]
  rfl

/-- A kept mark at the head of a word stays at its head. -/
theorem keep_cons_of_within {S : Finset ℕ} {x : Mark} (h : within S x = true) (w : List Mark) :
    keep S (x :: w) = Mark.map (rank S) x :: keep S w := by
  unfold keep
  rw [List.filter_cons_of_pos h, List.map_cons]

/-- A mark that is not kept disappears. -/
theorem keep_cons_of_not_within {S : Finset ℕ} {x : Mark} (h : within S x = false)
    (w : List Mark) : keep S (x :: w) = keep S w := by
  unfold keep
  rw [List.filter_cons_of_neg (by simp [h])]

/-- Keeping chords keeps the wens of a word. -/
theorem wenCount_keep (S : Finset ℕ) (w : List Mark) :
    Diagram.wenCount (keep S w) = Diagram.wenCount w := by
  unfold keep
  rw [ArrowFlow.wenCount_map, wenCount_filter _ (within_wen S)]

/-- Renaming twice is renaming by the composite. -/
theorem map_map_eq (f g : ℕ → ℕ) (x : Mark) : Mark.map g (Mark.map f x) = Mark.map (g ∘ f) x := by
  rcases x with (c | c) | u <;> rfl

/-- Keeping chords twice is keeping them once. -/
theorem keep_keep (S T : Finset ℕ) (w : List Mark) :
    keep T (keep S w) = keep (keptOf S T) w := by
  unfold keep
  rw [List.filter_map, List.map_map, List.filter_filter]
  have h1 : (w.filter fun x => (within T ∘ Mark.map (rank S)) x && within S x) =
      w.filter (within (keptOf S T)) := by
    refine List.filter_congr fun x _ => ?_
    rcases x with (c | c) | u
    · change (decide (rank S c ∈ T) && decide (c ∈ S)) = decide (c ∈ keptOf S T)
      rw [← Bool.decide_and]
      exact decide_eq_decide.2 (by simp [keptOf, and_comm])
    · change (decide (rank S c ∈ T) && decide (c ∈ S)) = decide (c ∈ keptOf S T)
      rw [← Bool.decide_and]
      exact decide_eq_decide.2 (by simp [keptOf, and_comm])
    · rfl
  rw [h1]
  refine List.map_congr_left fun x _ => ?_
  change Mark.map (rank T) (Mark.map (rank S) x) = _
  rw [map_map_eq]
  exact congrArg (fun f => Mark.map f x) (funext (rank_rank S T))

end Mark

/-- The attributes of the chords in `S`, in the order of their numbers. -/
def keptAttrs {σ : Type} (S : Finset ℕ) (l : List σ) : List σ :=
  (l.zipIdx.filter fun a => decide (a.2 ∈ S)).map Prod.fst

section Attrs

variable {σ : Type}

/-- No chord, no attribute. -/
@[simp] theorem keptAttrs_nil (S : Finset ℕ) : keptAttrs S ([] : List σ) = [] := rfl

/-- The attribute of a new last chord is kept when its number is in `S`. -/
theorem keptAttrs_concat (S : Finset ℕ) (l : List σ) (a : σ) :
    keptAttrs S (l ++ [a]) = keptAttrs S l ++ if l.length ∈ S then [a] else [] := by
  unfold keptAttrs
  rw [List.zipIdx_append, List.filter_append, List.map_append]
  congr 1
  by_cases h : l.length ∈ S <;> simp [h]

/-- There are as many kept attributes as members of `S` below the number of chords. -/
theorem length_keptAttrs (S : Finset ℕ) (l : List σ) :
    (keptAttrs S l).length = rank S l.length := by
  unfold keptAttrs
  rw [List.length_map, Diagram.length_filter_zipIdx l fun k => decide (k ∈ S)]
  rfl

/-- Keeping attributes twice is keeping them once. -/
theorem keptAttrs_keptAttrs (S T : Finset ℕ) (l : List σ) :
    keptAttrs T (keptAttrs S l) = keptAttrs (keptOf S T) l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [keptAttrs_concat, keptAttrs_concat]
    by_cases h : l.length ∈ S
    · rw [if_pos h, keptAttrs_concat, ih, length_keptAttrs]
      simp [keptOf, h]
    · rw [if_neg h, List.append_nil, ih, if_neg (show l.length ∉ keptOf S T by simp [keptOf, h]),
        List.append_nil]

/-- All attributes are kept when all numbers of chords are in `S`. -/
theorem keptAttrs_eq_self {S : Finset ℕ} {l : List σ} (h : ∀ k < l.length, k ∈ S) :
    keptAttrs S l = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton] at h
    rw [keptAttrs_concat, if_pos (h _ (Nat.lt_succ_self _)), ih fun k hk => h k (by omega)]

/-- No attribute is kept when no number of a chord is in `S`. -/
theorem keptAttrs_eq_nil {S : Finset ℕ} {l : List σ} (h : ∀ k < l.length, k ∉ S) :
    keptAttrs S l = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_keptAttrs, rank_eq_zero h])

/-- The attributes depend on the members of `S` below the number of chords only. -/
theorem keptAttrs_congr {S T : Finset ℕ} {l : List σ} (h : ∀ k < l.length, k ∈ S ↔ k ∈ T) :
    keptAttrs S l = keptAttrs T l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton] at h
    rw [keptAttrs_concat, keptAttrs_concat, ih fun k hk => h k (by omega),
      if_congr (h _ (Nat.lt_succ_self _)) rfl rfl]

/-- The attributes kept from two lists one after the other. -/
theorem keptAttrs_append (S : Finset ℕ) (l l' : List σ) :
    keptAttrs S (l ++ l') = keptAttrs S l ++ keptAttrs (shiftedSet S l.length) l' := by
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton m a ih =>
    rw [← List.append_assoc, keptAttrs_concat, ih, keptAttrs_concat, List.append_assoc,
      List.length_append]
    simp only [mem_shiftedSet]

/-- Changing the attributes commutes with keeping some of them. -/
theorem keptAttrs_map {τ : Type} (f : σ → τ) (S : Finset ℕ) (l : List σ) :
    keptAttrs S (l.map f) = (keptAttrs S l).map f := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.map_append, List.map_singleton, keptAttrs_concat, keptAttrs_concat, ih,
      List.map_append, List.length_map]
    by_cases h : l.length ∈ S <;> simp [h]

/-- The attribute of a kept chord is its attribute. -/
theorem getElem?_keptAttrs {S : Finset ℕ} {l : List σ} {c : ℕ} (hc : c ∈ S)
    (h : c < l.length) : (keptAttrs S l)[rank S c]? = l[c]? := by
  induction l using List.reverseRecOn with
  | nil => exact absurd h (Nat.not_lt_zero c)
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton] at h
    rw [keptAttrs_concat]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · rw [List.getElem?_append_left (by rw [length_keptAttrs]; exact rank_lt_rank hc h'),
        List.getElem?_append_left h', ih h']
    · rw [if_pos hc, List.getElem?_append_right (by rw [length_keptAttrs]),
        List.getElem?_append_right le_rfl, length_keptAttrs, Nat.sub_self, Nat.sub_self]

end Attrs

namespace Diagram

variable {σ : Type}

/-- The diagram with only the chords in `S`, numbered in the order of their old numbers. -/
def kept (d : Diagram σ) (S : Finset ℕ) : Diagram σ :=
  d.reword (Mark.keep S) (keptAttrs S d.chords)

/-- Keeping chords keeps the number of tangle ends. -/
@[simp] theorem ends_kept (d : Diagram σ) (S : Finset ℕ) : (d.kept S).ends = d.ends := rfl

/-- Keeping chords keeps the vertices. -/
@[simp] theorem vertices_kept (d : Diagram σ) (S : Finset ℕ) :
    (d.kept S).vertices = d.vertices := rfl

/-- Keeping chords keeps the caps. -/
@[simp] theorem caps_kept (d : Diagram σ) (S : Finset ℕ) : (d.kept S).caps = d.caps := rfl

/-- The edges of the diagram of some chords. -/
theorem strands_kept (d : Diagram σ) (S : Finset ℕ) :
    (d.kept S).strands = d.strands.map fun s => (s.1, Mark.keep S s.2.1, s.2.2) := rfl

/-- The closed components of the diagram of some chords. -/
theorem loops_kept (d : Diagram σ) (S : Finset ℕ) :
    (d.kept S).loops = d.loops.map (Mark.keep S) := rfl

/-- The attributes of the diagram of some chords. -/
theorem chords_kept (d : Diagram σ) (S : Finset ℕ) :
    (d.kept S).chords = keptAttrs S d.chords := rfl

/-- The marks of the diagram of some chords. -/
theorem marks_kept (d : Diagram σ) (S : Finset ℕ) :
    (d.kept S).marks = (d.marks.filter (Mark.within S)).map (Mark.map (rank S)) := by
  unfold marks words
  rw [strands_kept, loops_kept, List.map_map, List.filter_flatten, List.map_flatten,
    List.map_append, List.map_map, List.map_append, List.map_map, List.map_map]
  rfl

/-- Keeping some chords of a valid diagram gives a valid diagram. -/
theorem Valid.kept {d : Diagram σ} (h : d.Valid) (S : Finset ℕ) : (d.kept S).Valid := by
  refine ⟨?_, ?_⟩
  · have he : (d.kept S).strandEnds = d.strandEnds := by
      unfold strandEnds
      rw [strands_kept, List.flatMap_map]
    rw [he]
    exact h.1
  · have h1 := h.2.filter (Mark.within S)
    have h2 : ((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]).filter
        (Mark.within S) = ((List.range d.chords.length).filter fun c => decide (c ∈ S)).flatMap
          fun c => [Mark.over c, Mark.under c] := by
      generalize List.range d.chords.length = L
      induction L with
      | nil => rfl
      | cons a L ih =>
        rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
        by_cases ha : a ∈ S <;> simp [ha]
    rw [h2, List.filter_filter] at h1
    rw [marks_kept, filter_ne_wen_map, chords_kept, length_keptAttrs, List.filter_filter]
    unfold rank
    rw [← map_rank_filter]
    refine List.Perm.trans ?_ ((h1.map (Mark.map (WFoamB.rank S))).trans (List.Perm.of_eq ?_))
    · refine List.Perm.of_eq (congrArg _ (List.filter_congr fun x _ => ?_))
      exact Bool.and_comm _ _
    · rw [List.map_flatMap, List.flatMap_map]
      rfl

/-- Keeping some chords creates no wens. -/
theorem WenFree.kept {d : Diagram σ} (h : d.WenFree) (S : Finset ℕ) : (d.kept S).WenFree := by
  intro hmem
  rw [marks_kept] at hmem
  obtain ⟨x, hx, hxw⟩ := List.mem_map.1 hmem
  rw [(Mark.map_eq_wen _ x).1 hxw] at hx
  exact h (List.mem_filter.1 hx).1

/-- Keeping chords twice is keeping them once. -/
theorem kept_kept (d : Diagram σ) (S T : Finset ℕ) :
    (d.kept S).kept T = d.kept (keptOf S T) := by
  unfold kept reword
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_map,
    keptAttrs_keptAttrs]
  congr 1
  · exact List.map_congr_left fun s _ => by simp [Mark.keep_keep]
  · exact List.map_congr_left fun w _ => Mark.keep_keep S T w

/-- The diagram of some chords depends only on which chords of the diagram are in `S`. -/
theorem kept_congr {d : Diagram σ} (hd : d.Valid) {S T : Finset ℕ}
    (h : ∀ k < d.chords.length, k ∈ S ↔ k ∈ T) : d.kept S = d.kept T := by
  have key : ∀ w : List Mark, (∀ x ∈ w, x ∈ d.marks) → Mark.keep S w = Mark.keep T w := by
    intro w hw
    have h1 : w.filter (Mark.within S) = w.filter (Mark.within T) := by
      refine List.filter_congr fun x hx => ?_
      rcases hd.mark_lt (hw x hx) with rfl | ⟨c, hc, rfl | rfl⟩
      · rfl
      · exact decide_eq_decide.2 (h c hc)
      · exact decide_eq_decide.2 (h c hc)
    unfold Mark.keep
    rw [h1]
    refine List.map_congr_left fun x hx => ?_
    rcases hd.mark_lt (hw x (List.mem_filter.1 hx).1) with rfl | ⟨c, hc, rfl | rfl⟩
    · rfl
    · exact congrArg Mark.over (rank_congr fun k hk => h k (by omega))
    · exact congrArg Mark.under (rank_congr fun k hk => h k (by omega))
  unfold kept reword
  rw [keptAttrs_congr h]
  congr 1
  · refine List.map_congr_left fun s hs => ?_
    rw [key s.2.1 fun x hx => mem_marks.2 (Or.inl ⟨s, hs, hx⟩)]
  · exact List.map_congr_left fun w hw => key w fun x hx => mem_marks.2 (Or.inr ⟨w, hw, hx⟩)

/-- A valid diagram with all its chords kept is itself. -/
theorem kept_eq_self {d : Diagram σ} (hd : d.Valid) {S : Finset ℕ}
    (h : ∀ k < d.chords.length, k ∈ S) : d.kept S = d := by
  have key : ∀ w : List Mark, (∀ x ∈ w, x ∈ d.marks) → Mark.keep S w = w := by
    intro w hw
    have h1 : w.filter (Mark.within S) = w := by
      refine List.filter_eq_self.2 fun x hx => ?_
      rcases hd.mark_lt (hw x hx) with rfl | ⟨c, hc, rfl | rfl⟩
      · rfl
      · exact decide_eq_true (h c hc)
      · exact decide_eq_true (h c hc)
    unfold Mark.keep
    rw [h1]
    conv_rhs => rw [← List.map_id w]
    refine List.map_congr_left fun x hx => ?_
    rcases hd.mark_lt (hw x hx) with rfl | ⟨c, hc, rfl | rfl⟩
    · rfl
    · exact congrArg Mark.over (rank_eq_self fun k hk => h k (by omega))
    · exact congrArg Mark.under (rank_eq_self fun k hk => h k (by omega))
  obtain ⟨n, V, K, S', Lp, C⟩ := d
  unfold kept reword
  rw [keptAttrs_eq_self h]
  change Diagram.mk n V K (S'.map fun s => (s.1, Mark.keep S s.2.1, s.2.2))
    (Lp.map (Mark.keep S)) C = Diagram.mk n V K S' Lp C
  congr 1
  · conv_rhs => rw [← List.map_id S']
    refine List.map_congr_left fun s hs => ?_
    rw [key s.2.1 fun x hx => mem_marks.2 (Or.inl ⟨s, hs, hx⟩)]
    rfl
  · conv_rhs => rw [← List.map_id Lp]
    exact List.map_congr_left fun w hw => key w fun x hx => mem_marks.2 (Or.inr ⟨w, hw, hx⟩)

/-- The diagram without chords is the skeleton. -/
theorem kept_empty (d : Diagram σ) : d.kept ∅ = d.skeleton := by
  have key : ∀ w : List Mark, Mark.keep ∅ w = w.filter fun x => decide (x = Mark.wen) := by
    intro w
    induction w with
    | nil => rfl
    | cons x w ih =>
      by_cases hx : x = Mark.wen
      · subst hx
        rw [Mark.keep_cons_of_within (Mark.within_wen ∅), ih,
          List.filter_cons_of_pos (p := fun x => decide (x = Mark.wen)) (decide_eq_true rfl)]
        rfl
      · have h : Mark.within ∅ x = false := by
          rcases x with (c | c) | u
          · exact decide_eq_false (Finset.notMem_empty c)
          · exact decide_eq_false (Finset.notMem_empty c)
          · exact absurd rfl hx
        rw [Mark.keep_cons_of_not_within h, ih, List.filter_cons_of_neg (by simpa using hx)]
  unfold kept reword skeleton
  rw [keptAttrs_eq_nil fun k _ => Finset.notMem_empty k]
  simp only [key]
  congr 1
  exact List.map_congr_left fun w _ => key w

/-- The skeleton does not depend on the chords that are kept. -/
theorem skeleton_kept {τ : Type} (d : Diagram σ) (S : Finset ℕ) :
    ((d.kept S).skeleton : Diagram τ) = d.skeleton := by
  have key : ∀ w : List Mark, (Mark.keep S w).filter (fun x => decide (x = Mark.wen)) =
      w.filter fun x => decide (x = Mark.wen) := by
    intro w
    induction w with
    | nil => rfl
    | cons x w ih =>
      by_cases h : Mark.within S x = true
      · rw [Mark.keep_cons_of_within h, List.filter_cons, List.filter_cons, ih]
        by_cases hx : x = Mark.wen
        · subst hx
          rfl
        · rw [if_neg (by simpa [Mark.map_eq_wen] using hx), if_neg (by simpa using hx)]
      · rw [Mark.keep_cons_of_not_within (Bool.eq_false_iff.2 h), ih, List.filter_cons,
          if_neg (by
            intro hx
            rw [of_decide_eq_true hx] at h
            exact h rfl)]
  unfold kept skeleton reword
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, List.map_map]
  congr 1
  · exact List.map_congr_left fun s _ => by simp [key]
  · exact List.map_congr_left fun w _ => key w

/-- Renaming the ends commutes with keeping chords. -/
theorem kept_mapEnds (f : End → End) (d : Diagram σ) (S : Finset ℕ) :
    (d.mapEnds f).kept S = (d.kept S).mapEnds f :=
  (mapEnds_reword (Mark.keep S) (keptAttrs S d.chords) f d).symm

/-- Changing the attributes commutes with keeping chords. -/
theorem kept_mapChords {τ : Type} (f : σ → τ) (d : Diagram σ) (S : Finset ℕ) :
    (d.mapChords f).kept S = (d.kept S).mapChords f := by
  unfold kept mapChords
  rw [show (d.setChords (d.chords.map f)).chords = d.chords.map f from rfl, keptAttrs_map]
  rfl

/-- Keeping chords preserves equality of diagrams on a skeleton. -/
theorem Same.kept {d d' : Diagram σ} (h : Same d d') (S : Finset ℕ) :
    Same (d.kept S) (d'.kept S) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, congrArg (keptAttrs S) h4, h5.map _, ?_⟩
  have hc : ∀ L : List (List Mark),
      ((L.map (Mark.keep S)).map fun w : List Mark => (w : Cycle Mark)) =
        L.map fun w : List Mark => ((Mark.keep S w : List Mark) : Cycle Mark) :=
    fun L => List.map_map
  rw [loops_kept, loops_kept]
  have hq : ∀ u v : List Mark, (u : Cycle Mark) = (v : Cycle Mark) →
      ((Mark.keep S u : List Mark) : Cycle Mark) = ((Mark.keep S v : List Mark) : Cycle Mark) := by
    intro u v e
    obtain ⟨k, rfl⟩ := (Cycle.coe_eq_coe.1 e)
    refine Cycle.coe_eq_coe.2 ?_
    rw [List.rotate_eq_drop_append_take_mod, Mark.keep_append]
    conv_lhs => rw [← List.take_append_drop (k % u.length) u, Mark.keep_append]
    exact List.isRotated_append
  obtain ⟨F, hF⟩ : ∃ F : Cycle Mark → Cycle Mark,
      ∀ w : List Mark, F (w : Cycle Mark) = ((Mark.keep S w : List Mark) : Cycle Mark) :=
    ⟨Quotient.map' (Mark.keep S) fun u v e => Cycle.coe_eq_coe.1 (hq u v (Cycle.coe_eq_coe.2 e)),
      fun w => rfl⟩
  have := h6.map F
  simp only [List.map_map, List.bind_eq_flatMap, List.pure_def, Function.comp_def, hF,
    ← List.map_eq_flatMap] at this ⊢
  exact this

/-- Keeping chords commutes with disjoint union. -/
theorem kept_juxt (a b : Diagram σ) (S : Finset ℕ) :
    (juxt a b).kept S = juxt (a.kept S) (b.kept (shiftedSet S a.chords.length)) := by
  have hb : ∀ w : List Mark, Mark.keep S (w.map (Mark.map (· + a.chords.length))) =
      (Mark.keep (shiftedSet S a.chords.length) w).map
        (Mark.map (· + (a.kept S).chords.length)) := by
    intro w
    rw [chords_kept, length_keptAttrs]
    induction w with
    | nil => rfl
    | cons x w ih =>
      have hx : Mark.within S (Mark.map (· + a.chords.length) x) =
          Mark.within (shiftedSet S a.chords.length) x := by
        rcases x with (c | c) | u
        · exact decide_eq_decide.2 (by rw [mem_shiftedSet, Nat.add_comm])
        · exact decide_eq_decide.2 (by rw [mem_shiftedSet, Nat.add_comm])
        · rfl
      rw [List.map_cons]
      by_cases h : Mark.within (shiftedSet S a.chords.length) x = true
      · rw [Mark.keep_cons_of_within (hx.trans h), Mark.keep_cons_of_within h, List.map_cons, ih,
          Mark.map_map_eq, Mark.map_map_eq]
        congr 1
        refine congrArg (fun f => Mark.map f x) (funext fun c => ?_)
        change rank S (c + a.chords.length) =
          rank (shiftedSet S a.chords.length) c + rank S a.chords.length
        rw [Nat.add_comm c, rank_add, Nat.add_comm]
      · rw [Mark.keep_cons_of_not_within (hx.trans (Bool.eq_false_iff.2 h)),
          Mark.keep_cons_of_not_within (Bool.eq_false_iff.2 h), ih]
  unfold juxt kept reword
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_append,
    List.map_map, keptAttrs_append]
  congr 1
  · exact congrArg (_ ++ ·) (List.map_congr_left fun s _ => by simpa [chords_kept] using hb s.2.1)
  · exact congrArg (_ ++ ·) (List.map_congr_left fun w _ => by simpa [chords_kept] using hb w)

/-- Keeping chords commutes with the action of a wiring diagram. -/
theorem kept_rewire {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    (d : Diagram σ) (S : Finset ℕ) : (rewire D d).kept S = rewire D (d.kept S) := by
  unfold kept
  rw [chords_rewire, rewire_reword (Mark.keep S) (keptAttrs S d.chords) rfl (Mark.keep_append S)]

/-- The chords of a diagram that have a mark. -/
def usedChords (d : Diagram σ) : Finset ℕ :=
  (Finset.range d.chords.length).filter fun c => Mark.over c ∈ d.marks ∨ Mark.under c ∈ d.marks

/-- Membership in the chords that have a mark. -/
theorem mem_usedChords {d : Diagram σ} {c : ℕ} : c ∈ d.usedChords ↔
    c < d.chords.length ∧ (Mark.over c ∈ d.marks ∨ Mark.under c ∈ d.marks) := by
  simp [usedChords]

/-- Forgetting the chords without marks is keeping the chords with marks. -/
theorem compact_eq_kept {d : Diagram σ}
    (hd : ∀ x ∈ d.marks, ∀ c, x.chord = some c → c < d.chords.length) :
    d.compact = d.kept d.usedChords := by
  obtain ⟨S, hS⟩ : ∃ S, S = d.usedChords := ⟨_, rfl⟩
  rw [← hS]
  have hun : ((List.range d.chords.length).filter fun c =>
      decide (Mark.over c ∉ d.marks ∧ Mark.under c ∉ d.marks)) =
      (List.range d.chords.length).filter fun c => !decide (c ∈ S) := by
    refine List.filter_congr fun c hc => ?_
    rw [← decide_not]
    refine decide_eq_decide.2 ?_
    simp [hS, mem_usedChords, List.mem_range.1 hc]
  have key : ∀ w : List Mark, (∀ x ∈ w, x ∈ d.marks) →
      w.map (Mark.map (shiftDown ((List.range d.chords.length).filter
        fun c => !decide (c ∈ S)))) = Mark.keep S w := by
    intro w hw
    unfold Mark.keep
    have hwS : ∀ x ∈ w, Mark.within S x = true := by
      intro x hx
      rcases x with (c | c) | u
      · exact decide_eq_true (hS ▸ mem_usedChords.2 ⟨hd _ (hw _ hx) c rfl, Or.inl (hw _ hx)⟩)
      · exact decide_eq_true (hS ▸ mem_usedChords.2 ⟨hd _ (hw _ hx) c rfl, Or.inr (hw _ hx)⟩)
      · rfl
    rw [List.filter_eq_self.2 hwS]
    refine List.map_congr_left fun x hx => ?_
    rcases x with (c | c) | u
    · exact congrArg Mark.over
        (shiftDown_filter_not (fun k => decide (k ∈ S)) (hd _ (hw _ hx) c rfl).le)
    · exact congrArg Mark.under
        (shiftDown_filter_not (fun k => decide (k ∈ S)) (hd _ (hw _ hx) c rfl).le)
    · rfl
  have hc : ((d.chords.zipIdx.filter fun a => decide (a.2 ∉
      (List.range d.chords.length).filter fun c => !decide (c ∈ S))).map Prod.fst) =
      keptAttrs S d.chords := by
    unfold keptAttrs
    refine congrArg _ (List.filter_congr fun a ha => ?_)
    have := List.snd_lt_of_mem_zipIdx ha
    refine decide_eq_decide.2 ⟨fun h => ?_, fun h h' => ?_⟩
    · by_contra h'
      exact h (List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simpa using h'⟩)
    · simpa [h] using (List.mem_filter.1 h').2
  unfold compact
  simp only [hun]
  rw [hc]
  unfold kept reword mapMarks setChords setStrands setLoops
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk]
  congr 1
  · refine List.map_congr_left fun s hs => ?_
    exact congrArg (fun w => (s.1, w, s.2.2)) (key _ fun x hx => mem_marks.2 (Or.inl ⟨s, hs, hx⟩))
  · exact List.map_congr_left fun w hw => key w fun x hx => mem_marks.2 (Or.inr ⟨w, hw, hx⟩)

/-- Removing chords is keeping the chords that keep a mark and are not removed. -/
theorem removeChords_eq_kept_used {d : Diagram σ}
    (hd : ∀ x ∈ d.marks, ∀ c, x.chord = some c → c < d.chords.length) (cs : List ℕ) :
    d.removeChords cs = d.kept (d.usedChords.filter fun c => c ∉ cs) := by
  obtain ⟨q, hq⟩ : ∃ q : Mark → Bool,
      q = fun x => decide (∀ c ∈ cs, x.chord ≠ some c) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Diagram σ, X = (d.setStrands
      (d.strands.map fun s => (s.1, s.2.1.filter q, s.2.2))).setLoops
      (d.loops.map fun w => w.filter q) := ⟨_, rfl⟩
  have hm : X.marks = d.marks.filter q := by rw [hX]; exact marks_filterWords q d
  have hn : X.chords = d.chords := by rw [hX]; rfl
  have hu : X.usedChords = d.usedChords.filter fun c => c ∉ cs := by
    ext c
    have hqo : q (Mark.over c) = decide (c ∉ cs) := by
      rw [hq]
      exact decide_eq_decide.2 ⟨fun h h' => h c h' rfl, fun h k hk e => by cases e; exact h hk⟩
    have hqu : q (Mark.under c) = decide (c ∉ cs) := by
      rw [hq]
      exact decide_eq_decide.2 ⟨fun h h' => h c h' rfl, fun h k hk e => by cases e; exact h hk⟩
    simp only [mem_usedChords, Finset.mem_filter, hm, hn, List.mem_filter, hqo, hqu,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact ⟨⟨h1, Or.inl h2.1⟩, h2.2⟩
      · exact ⟨⟨h1, Or.inr h2.1⟩, h2.2⟩
    · rintro ⟨⟨h1, h2 | h2⟩, h3⟩
      · exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
      · exact ⟨h1, Or.inr ⟨h2, h3⟩⟩
  have key : ∀ w : List Mark, Mark.keep X.usedChords (w.filter q) = Mark.keep X.usedChords w := by
    intro w
    unfold Mark.keep
    rw [List.filter_filter]
    refine congrArg _ (List.filter_congr fun x _ => ?_)
    rcases x with (c | c) | u
    · change (decide (c ∈ X.usedChords) && q (Mark.over c)) = decide (c ∈ X.usedChords)
      by_cases h : c ∈ X.usedChords
      · rw [hu] at h
        simp [hq, hu, h, Mark.chord]
        exact fun k hk e => (Finset.mem_filter.1 h).2 (e ▸ hk)
      · simp [h]
    · change (decide (c ∈ X.usedChords) && q (Mark.under c)) = decide (c ∈ X.usedChords)
      by_cases h : c ∈ X.usedChords
      · rw [hu] at h
        simp [hq, hu, h, Mark.chord]
        exact fun k hk e => (Finset.mem_filter.1 h).2 (e ▸ hk)
      · simp [h]
    · simp [hq, Mark.within, Mark.chord]
  rw [← hu]
  have h1 : d.removeChords cs = X.compact := by
    rw [hX, hq]
    rfl
  rw [h1, compact_eq_kept fun x hx c hc => ?_]
  · generalize X.usedChords = U at key ⊢
    rw [hX]
    unfold kept reword setStrands setLoops
    simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, List.map_map]
    congr 1
    · exact List.map_congr_left fun s _ => congrArg (fun w => (s.1, w, s.2.2)) (key s.2.1)
    · exact List.map_congr_left fun w _ => key w
  · rw [hm] at hx
    rw [hn]
    exact hd x (List.mem_filter.1 hx).1 c hc

/-- Removing chords from a valid diagram is keeping the others. -/
theorem removeChords_eq_kept {d : Diagram σ} (hd : d.Valid) (cs : List ℕ) :
    d.removeChords cs = d.kept ((Finset.range d.chords.length).filter fun c => c ∉ cs) := by
  have hu : d.usedChords = Finset.range d.chords.length :=
    Finset.filter_true_of_mem fun c hc => Or.inl (hd.mem_marks (Finset.mem_range.1 hc)).1
  rw [removeChords_eq_kept_used (fun x hx c hc => hd.chord_lt hx hc), hu]

end Diagram

end WFoamB
