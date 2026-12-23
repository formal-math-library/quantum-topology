import Canon.Lemmas.WFoam.Symbol.KeptCopies
import Canon.Lemmas.WFoam.CongParity

/-!
# The operations on foam diagrams and keeping some crossings

An operation commutes with keeping crossings of a diagram (`WFoamB.Diagram.CommutesKept`) when
every crossing gives a block of crossings of the image, different crossings giving disjoint
blocks, so that the image of the diagram with the crossings in `S` is the image with the blocks
of the members of `S`. The orientation switch, the deletion of a long strand, the unzips and
wenjugation all do (`WFoamB.commutesKept_foamAux`, `WFoamB.commutesKept_ofoamAux`): for the
deletion a crossing on the strand gives an empty block, for an unzip a crossing gives its
copies.
-/

namespace WFoamB

namespace Diagram

variable {σ : Type}

/-- The operation `f` commutes with keeping chords of `d`: every chord gives a block of chords
of `f d`, the blocks being disjoint, and the image of `d` with the chords in `S` is `f d` with
the blocks of the members of `S`. -/
def CommutesKept (f : Diagram σ → Diagram σ) (d : Diagram σ) : Prop :=
  ∃ B : ℕ → Finset ℕ, (↑(Finset.range d.chords.length) : Set ℕ).PairwiseDisjoint B ∧
    (∀ c < d.chords.length, B c ⊆ Finset.range (f d).chords.length) ∧
    ∀ S ⊆ Finset.range d.chords.length, f (d.kept S) = (f d).kept (S.biUnion B)

/-- An operation that leaves the diagram and its subdiagrams as they are commutes with keeping
chords. -/
theorem CommutesKept.of_eq_self {f : Diagram σ → Diagram σ} {d : Diagram σ} (h : f d = d)
    (hS : ∀ S ⊆ Finset.range d.chords.length, f (d.kept S) = d.kept S) : CommutesKept f d := by
  refine ⟨fun c => {c}, fun a _ b _ hab => Finset.disjoint_singleton.2 hab, fun c hc => ?_,
    fun S hS' => ?_⟩
  · rw [h]
    exact Finset.singleton_subset_iff.2 (Finset.mem_range.2 hc)
  · rw [hS S hS', h, Finset.biUnion_singleton_eq_self]

/-- Commuting with keeping chords passes to an operation with the same values on the diagram
and its subdiagrams. -/
theorem CommutesKept.congr {f g : Diagram σ → Diagram σ} {d : Diagram σ} (h : CommutesKept g d)
    (h0 : f d = g d) (hS : ∀ S ⊆ Finset.range d.chords.length, f (d.kept S) = g (d.kept S)) :
    CommutesKept f d := by
  obtain ⟨B, h1, h2, h3⟩ := h
  exact ⟨B, h1, fun c hc => h0.symm ▸ h2 c hc, fun S hS' => by rw [hS S hS', h3 S hS', h0]⟩

/-- Commuting with keeping chords passes to composites. -/
theorem CommutesKept.comp {f g : Diagram σ → Diagram σ} {d : Diagram σ} (hf : CommutesKept f d)
    (hg : CommutesKept g (f d)) : CommutesKept (g ∘ f) d := by
  obtain ⟨B, b1, b2, b3⟩ := hf
  obtain ⟨C, c1, c2, c3⟩ := hg
  refine ⟨fun c => (B c).biUnion C, fun a ha b hb hab => ?_, fun c hc => ?_, fun S hS => ?_⟩
  · refine (Finset.disjoint_biUnion_left _ _ _).2 fun x hx =>
      (Finset.disjoint_biUnion_right _ _ _).2 fun y hy => ?_
    exact c1 (b2 a (Finset.mem_range.1 ha) hx) (b2 b (Finset.mem_range.1 hb) hy) fun e =>
      Finset.disjoint_left.1 (b1 ha hb hab) hx (e ▸ hy)
  · exact Finset.biUnion_subset.2 fun x hx => c2 x (Finset.mem_range.1 (b2 c hc hx))
  · have hsub : S.biUnion B ⊆ Finset.range (f d).chords.length :=
      Finset.biUnion_subset.2 fun c hc => b2 c (Finset.mem_range.1 (hS hc))
    rw [Function.comp_apply, b3 S hS, c3 _ hsub, Finset.biUnion_biUnion]
    rfl

/-- An operation that commutes with keeping chords gives the same vertices whatever chords
are kept. -/
theorem CommutesKept.vertices_eq {f : Diagram σ → Diagram σ} {d : Diagram σ}
    (h : CommutesKept f d) {S : Finset ℕ} (hS : S ⊆ Finset.range d.chords.length) :
    (f (d.kept S)).vertices = (f d).vertices := by
  obtain ⟨B, -, -, h3⟩ := h
  rw [h3 S hS, vertices_kept]

/-- The block of a chord when only the chords in `U` survive and are renumbered. -/
def rankBlock (U : Finset ℕ) (c : ℕ) : Finset ℕ :=
  if c ∈ U then {rank U c} else ∅

/-- The blocks of survivors are disjoint. -/
theorem pairwiseDisjoint_rankBlock (U : Finset ℕ) (A : Set ℕ) :
    A.PairwiseDisjoint (rankBlock U) := by
  intro a _ b _ hab
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [Function.onFun, rankBlock, ha, hb]
  exact fun h => hab (rank_injOn U ha hb h)

/-- The union of the blocks of survivors. -/
theorem biUnion_rankBlock (U S : Finset ℕ) :
    S.biUnion (rankBlock U) = (S ∩ U).image (rank U) := by
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨c, hc, hk⟩
    by_cases hU : c ∈ U
    · rw [rankBlock, if_pos hU, Finset.mem_singleton] at hk
      exact ⟨c, ⟨hc, hU⟩, hk.symm⟩
    · rw [rankBlock, if_neg hU] at hk
      exact absurd hk (Finset.notMem_empty k)
  · rintro ⟨c, ⟨hc, hU⟩, rfl⟩
    exact ⟨c, hc, by rw [rankBlock, if_pos hU]; exact Finset.mem_singleton_self _⟩

/-- A block of a survivor is below the number of survivors. -/
theorem rankBlock_subset {U : Finset ℕ} {n : ℕ} (hU : U ⊆ Finset.range n) (c : ℕ) :
    rankBlock U c ⊆ Finset.range (rank U n) := by
  by_cases h : c ∈ U
  · rw [rankBlock, if_pos h, Finset.singleton_subset_iff, Finset.mem_range]
    exact rank_lt_rank h (Finset.mem_range.1 (hU h))
  · rw [rankBlock, if_neg h]
    exact Finset.empty_subset _

/-- The marks of a diagram with some chords kept lie below the number of its chords. -/
theorem chord_lt_kept {X : Diagram σ}
    (hX : ∀ x ∈ X.marks, ∀ c, x.chord = some c → c < X.chords.length) (S : Finset ℕ) :
    ∀ x ∈ (X.kept S).marks, ∀ c, x.chord = some c → c < (X.kept S).chords.length := by
  intro x hx c hc
  rw [marks_kept] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hyX, hyS⟩ := List.mem_filter.1 hy
  rw [chords_kept, length_keptAttrs]
  rcases y with (a | a) | u
  · cases hc
    exact rank_lt_rank (of_decide_eq_true hyS) (hX _ hyX a rfl)
  · cases hc
    exact rank_lt_rank (of_decide_eq_true hyS) (hX _ hyX a rfl)
  · cases hc

/-- Removing chords after keeping some is keeping some after removing chords. -/
theorem removeChords_kept {X : Diagram σ}
    (hX : ∀ x ∈ X.marks, ∀ c, x.chord = some c → c < X.chords.length) {S : Finset ℕ}
    (hS : S ⊆ Finset.range X.chords.length) (cs cs' : List ℕ)
    (h : ∀ c ∈ S, rank S c ∈ cs' ↔ c ∈ cs) :
    (X.kept S).removeChords cs' = (X.removeChords cs).kept
      (S.biUnion (rankBlock (X.usedChords.filter fun c => c ∉ cs))) := by
  rw [removeChords_eq_kept_used (chord_lt_kept hX S), removeChords_eq_kept_used hX, kept_kept,
    kept_kept, biUnion_rankBlock, keptOf_image_rank Finset.inter_subset_right]
  refine congrArg _ (Finset.ext fun c => ?_)
  simp only [keptOf, Finset.mem_filter, Finset.mem_inter, mem_usedChords]
  refine and_congr_right fun hc => ?_
  have hcn := Finset.mem_range.1 (hS hc)
  have h1 : rank S c < (X.kept S).chords.length := by
    rw [chords_kept, length_keptAttrs]
    exact rank_lt_rank hc hcn
  have hm : ∀ m : Mark, Mark.within S m = true →
      (Mark.map (rank S) m ∈ (X.kept S).marks ↔ m ∈ X.marks) := fun m hm => by
    rw [marks_kept]
    exact Mark.map_rank_mem_keep hm X.marks
  have ho : Mark.over (rank S c) ∈ (X.kept S).marks ↔ Mark.over c ∈ X.marks :=
    hm (Mark.over c) (decide_eq_true hc)
  have hu : Mark.under (rank S c) ∈ (X.kept S).marks ↔ Mark.under c ∈ X.marks :=
    hm (Mark.under c) (decide_eq_true hc)
  rw [ho, hu, h c hc]
  simp [h1, hcn]

/-- Forgetting the chords without marks is removing no chord. -/
theorem compact_eq_removeChords_nil {X : Diagram σ}
    (hX : ∀ x ∈ X.marks, ∀ c, x.chord = some c → c < X.chords.length) :
    X.compact = X.removeChords [] := by
  rw [compact_eq_kept hX, removeChords_eq_kept_used hX,
    Finset.filter_true_of_mem fun c _ => List.not_mem_nil]

/-- Forgetting the chords without marks commutes with keeping chords. -/
theorem commutesKept_compact {X : Diagram σ}
    (hX : ∀ x ∈ X.marks, ∀ c, x.chord = some c → c < X.chords.length) :
    CommutesKept compact X := by
  refine ⟨rankBlock X.usedChords, pairwiseDisjoint_rankBlock _ _, fun c _ => ?_, fun S hS => ?_⟩
  · rw [compact_eq_kept hX, chords_kept, length_keptAttrs]
    exact rankBlock_subset (fun k hk => Finset.mem_range.2 (mem_usedChords.1 hk).1) c
  · rw [compact_eq_removeChords_nil hX, compact_eq_removeChords_nil (chord_lt_kept hX S),
      removeChords_kept hX hS [] [] (by simp),
      Finset.filter_true_of_mem fun c _ => List.not_mem_nil]

/-- Changing the attributes of the kept chords by rules that agree is keeping the changed
attributes. -/
theorem keptAttrs_mapIdx {α : Type} {S : Finset ℕ} {g g' : ℕ → α → α} {l : List α}
    (h : ∀ c ∈ S, c < l.length → g c = g' (rank S c)) :
    keptAttrs S (l.zipIdx.map fun a => g a.2 a.1) =
      (keptAttrs S l).zipIdx.map fun a => g' a.2 a.1 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.zipIdx_append, List.map_append, Nat.zero_add, List.zipIdx_singleton,
      List.map_singleton, keptAttrs_concat, keptAttrs_concat, List.length_map,
      List.length_zipIdx, ih fun c hc hl => h c hc (by simp; omega), List.zipIdx_append,
      List.map_append]
    by_cases hl : l.length ∈ S
    · rw [if_pos hl, if_pos hl, Nat.zero_add, length_keptAttrs, List.zipIdx_singleton,
        List.map_singleton, h _ hl (by simp)]
    · rw [if_neg hl, if_neg hl]
      rfl

/-- The orientation switch commutes with keeping chords. -/
theorem switch_kept {d : Diagram σ} (hd : d.Valid) (flip : σ → σ) (ε : End) (S : Finset ℕ) :
    (d.kept S).switch flip ε = (d.switch flip ε).kept S := by
  have hat : (d.kept S).strandAt ε =
      (d.strandAt ε).map fun s => (s.1, Mark.keep S s.2.1, s.2.2) := strandAt_reword _ _ d ε
  unfold switch
  rw [hat]
  cases hs : d.strandAt ε with
  | none => rfl
  | some s =>
    have hsm : s ∈ d.strands := List.mem_of_find?_eq_some hs
    simp only [Option.map_some]
    unfold kept reword setStrands setChords
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
    congr 1
    · refine List.map_congr_left fun t ht => ?_
      simp only [Function.comp_apply]
      by_cases hts : t = s
      · subst hts
        rw [if_pos rfl, if_pos rfl, Mark.keep_reverse]
      · have hne : ((t.1, Mark.keep S t.2.1, t.2.2) : Strand) ≠
            (s.1, Mark.keep S s.2.1, s.2.2) :=
          fun e => hts (HasSkeleton.eq_of_start hd.1 ht hsm (Prod.mk.inj e).1)
        rw [if_neg hne, if_neg hts]
    · refine ((keptAttrs_mapIdx
        (g := fun c x => if Mark.over c ∈ s.2.1 ↔ Mark.under c ∈ s.2.1 then x else flip x)
        (g' := fun c x => if Mark.over c ∈ Mark.keep S s.2.1 ↔ Mark.under c ∈ Mark.keep S s.2.1
          then x else flip x)) fun c hc _ => funext fun x => ?_).symm
      have ho : Mark.over (rank S c) ∈ Mark.keep S s.2.1 ↔ Mark.over c ∈ s.2.1 :=
        Mark.map_rank_mem_keep (m := Mark.over c) (decide_eq_true hc) _
      have hu : Mark.under (rank S c) ∈ Mark.keep S s.2.1 ↔ Mark.under c ∈ s.2.1 :=
        Mark.map_rank_mem_keep (m := Mark.under c) (decide_eq_true hc) _
      simp only [ho, hu]

/-- The orientation switch commutes with keeping chords, each chord giving itself. -/
theorem commutesKept_switch {d : Diagram σ} (hd : d.Valid) (flip : σ → σ) (ε : End) :
    CommutesKept (switch flip ε) d := by
  have hlen : (d.switch flip ε).chords.length = d.chords.length := by
    unfold switch
    split
    · rfl
    · simp [setChords]
  refine ⟨fun c => {c}, fun a _ b _ hab => Finset.disjoint_singleton.2 hab, fun c hc => ?_,
    fun S _ => ?_⟩
  · rw [hlen]
    exact Finset.singleton_subset_iff.2 (Finset.mem_range.2 hc)
  · rw [switch_kept hd, Finset.biUnion_singleton_eq_self]

/-- The deletion of a long strand commutes with keeping chords, a chord on the strand giving
no chord. -/
theorem commutesKept_delete {d : Diagram σ} (hd : d.Valid) (ε : End) :
    CommutesKept (delete ε) d := by
  have hat : ∀ S, (d.kept S).strandAt ε =
      (d.strandAt ε).map fun s => (s.1, Mark.keep S s.2.1, s.2.2) :=
    fun S => strandAt_reword _ _ d ε
  rcases hs : d.strandAt ε with _ | ⟨a, w, b⟩
  · refine CommutesKept.of_eq_self (by unfold delete; rw [hs]) fun S _ => ?_
    unfold delete
    rw [hat, hs]
    rfl
  rcases a with i | a
  swap
  · refine CommutesKept.of_eq_self (by unfold delete; rw [hs]) fun S _ => ?_
    unfold delete
    rw [hat, hs]
    rfl
  rcases b with j | b
  swap
  · refine CommutesKept.of_eq_self (by unfold delete; rw [hs]) fun S _ => ?_
    unfold delete
    rw [hat, hs]
    rfl
  by_cases hc : i < d.ends ∧ j < d.ends ∧ i ≠ j
  swap
  · refine CommutesKept.of_eq_self ?_ fun S _ => ?_
    · unfold delete
      rw [hs]
      exact if_neg hc
    · unfold delete
      rw [hat, hs]
      exact if_neg hc
  obtain ⟨X, hX⟩ : ∃ X : Diagram σ,
      X = d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Diagram σ → Diagram σ, F = fun Y =>
      (Y.mapEnds (End.map (shiftDown [i, j]) id id)).setEnds (d.ends - 2) := ⟨_, rfl⟩
  have hXb : ∀ x ∈ X.marks, ∀ c, x.chord = some c → c < X.chords.length := by
    intro x hx c hxc
    rw [hX] at hx ⊢
    refine hd.chord_lt ?_ hxc
    rcases mem_marks.1 hx with ⟨s, hs', hxs⟩ | h
    · exact mem_marks.2 (Or.inl ⟨s, List.mem_of_mem_erase hs', hxs⟩)
    · exact mem_marks.2 (Or.inr h)
  have hd1 : delete ε d = F (X.removeChords (w.filterMap Mark.chord)) := by
    unfold delete
    rw [hs, hF, hX]
    exact if_pos hc
  refine ⟨rankBlock (X.usedChords.filter fun c => c ∉ w.filterMap Mark.chord),
    pairwiseDisjoint_rankBlock _ _, fun c _ => ?_, fun S hS => ?_⟩
  · have hch : ∀ (Y : Diagram σ) (g : End → End) (e : ℕ),
        ((Y.mapEnds g).setEnds e).chords = Y.chords :=
      fun _ _ _ => rfl
    rewrite [hd1, hF]
    beta_reduce
    rw [hch, removeChords_eq_kept_used hXb, chords_kept, length_keptAttrs]
    exact rankBlock_subset
      (fun k hk => Finset.mem_range.2 (mem_usedChords.1 (Finset.mem_filter.1 hk).1).1) c
  · have hXk : (d.kept S).setStrands
        ((d.kept S).strands.erase (End.tangle i, Mark.keep S w, End.tangle j)) = X.kept S := by
      rw [hX]
      exact (erase_strandAt_reword (Mark.keep S) (keptAttrs S d.chords) hs).symm
    have hcs : ∀ c ∈ S, rank S c ∈ (Mark.keep S w).filterMap Mark.chord ↔
        c ∈ w.filterMap Mark.chord := by
      intro c hc
      have h1 : ∀ (u : List Mark) (k : ℕ), k ∈ u.filterMap Mark.chord ↔
          Mark.over k ∈ u ∨ Mark.under k ∈ u := by
        intro u k
        rw [List.mem_filterMap]
        constructor
        · rintro ⟨(x | x) | x, hx, hxk⟩ <;> cases hxk
          · exact Or.inl hx
          · exact Or.inr hx
        · rintro (h | h) <;> exact ⟨_, h, rfl⟩
      rw [h1, h1]
      exact or_congr (Mark.map_rank_mem_keep (m := Mark.over c) (decide_eq_true hc) _)
        (Mark.map_rank_mem_keep (m := Mark.under c) (decide_eq_true hc) _)
    have hl : S ⊆ Finset.range X.chords.length := by rw [hX]; exact hS
    have hd2 : delete ε (d.kept S) = F ((X.kept S).removeChords
        ((Mark.keep S w).filterMap Mark.chord)) := by
      unfold delete
      rw [hat, hs, hF, ← hXk]
      exact if_pos hc
    have he : ∀ (Y : Diagram σ) (e : ℕ) (T : Finset ℕ),
        (Y.kept T).setEnds e = (Y.setEnds e).kept T :=
      fun _ _ _ => rfl
    rewrite [hd2, hd1, removeChords_kept hXb hl _ _ hcs, hF]
    beta_reduce
    rewrite [← kept_mapEnds, he]
    exact rfl

end Diagram

open Diagram

/-- The marks of the copies of a mark lie below four times the number of signs. -/
theorem chord_lt_unzipMark {signs : List Bool} (t : Bool) (w : List Mark) (o : Bool) {x y : Mark}
    (hx : ∀ c, x.chord = some c → c < signs.length) (hy : y ∈ unzipMark signs t w o x) {c : ℕ}
    (hc : y.chord = some c) : c < 4 * signs.length := by
  rcases x with (a | a) | u
  · have ha := hx a rfl
    change y ∈ unzipMark signs t w o (Mark.over a) at hy
    unfold unzipMark at hy
    cases o <;> dsimp only at hy <;> split_ifs at hy <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    all_goals (rcases hy with rfl | rfl <;> cases hc <;> omega)
  · have ha := hx a rfl
    change y ∈ unzipMark signs t w o (Mark.under a) at hy
    unfold unzipMark at hy
    cases o <;> dsimp only at hy <;> split_ifs at hy <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    all_goals (rcases hy with rfl | rfl <;> cases hc <;> omega)
  · change y ∈ [Mark.wen] at hy
    rw [List.mem_singleton.1 hy] at hc
    cases hc

/-- The copies of a passage contain no wen. -/
theorem wen_notMem_unzipMark {signs : List Bool} (t : Bool) (w : List Mark) (o : Bool) {x : Mark}
    (hx : x ≠ Mark.wen) : Mark.wen ∉ unzipMark signs t w o x := by
  have h : ∀ z ∈ unzipMark signs t w o x, z ≠ Mark.wen := by
    rcases x with (a | a) | u
    · intro z hz
      change z ∈ unzipMark signs t w o (Mark.over a) at hz
      unfold unzipMark at hz
      dsimp only at hz
      split_ifs at hz <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      all_goals (rcases hz with rfl | rfl <;> exact over_ne_wen _)
    · intro z hz
      change z ∈ unzipMark signs t w o (Mark.under a) at hz
      unfold unzipMark at hz
      dsimp only at hz
      split_ifs at hz <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      all_goals (rcases hz with rfl | rfl <;> exact under_ne_wen _)
    · exact absurd rfl hx
  exact fun h' => h _ h' rfl

/-- The marks of the two copies of an edge and of the doubled diagram are copies of marks. -/
theorem exists_of_mem_doubled {d : Diagram Bool} {v : ℕ} {w : List Mark}
    (hw : ∀ x ∈ w, x ∈ d.marks) {y : Mark}
    (hy : y ∈ (doubled v w d).2.1 ++ (doubled v w d).2.2 ++ (doubled v w d).1.marks) :
    ∃ o, ∃ x ∈ d.marks, y ∈ unzipMark d.chords (d.vertices.getD v true) w o x := by
  rcases List.mem_append.1 hy with hy | hy
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.1 hy
      exact ⟨false, x, hw x hx, hxy⟩
    · obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.1 hy
      exact ⟨true, x, hw x hx, hxy⟩
  · rw [show (doubled v w d).1.marks =
      d.marks.flatMap (unzipMark d.chords (d.vertices.getD v true) w false) from
      marks_bindMarks _ d] at hy
    obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.1 hy
    exact ⟨false, x, hx, hxy⟩

/-- Doubling an edge and joining the copies to the other edges, before the crossings are
renumbered, commutes with keeping crossings: a crossing gives its four copies. The function
`g` joins the copies. -/
theorem commutesKept_doubledWith {d : Diagram Bool} (hd : d.Valid) {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s)
    (g : List Mark → List Mark → Diagram Bool → Diagram Bool)
    (hg : ∀ (φ : List Mark → List Mark) (cs : List Bool) (wi wo : List Mark) (e : Diagram Bool),
      (∀ u u', φ (u ++ u') = φ u ++ φ u') →
        g (φ wi) (φ wo) (e.reword φ cs) = (g wi wo e).reword φ cs)
    (hgc : ∀ wi wo e, (g wi wo e).chords = e.chords) :
    CommutesKept (fun e => (e.strandFrom (End.leg v 0)).elim e fun s =>
      g (doubled v s.2.1 e).2.1 (doubled v s.2.1 e).2.2 (doubled v s.2.1 e).1) d := by
  have hlen : (g (doubled v s.2.1 d).2.1 (doubled v s.2.1 d).2.2
      (doubled v s.2.1 d).1).chords.length = 4 * d.chords.length := by
    rw [hgc]
    change (d.chords ++ d.chords ++ d.chords ++ d.chords).length = _
    simp only [List.length_append]
    omega
  refine ⟨fun c => (Finset.range 4).image fun i => c + i * d.chords.length,
    pairwiseDisjoint_copies 4 _, fun c hc => ?_, fun S hS => ?_⟩
  · simp only [hs, Option.elim_some, hlen]
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    have hi' := Finset.mem_range.1 hi
    have h2 := Nat.mul_le_mul_right d.chords.length (show i + 1 ≤ 4 by omega)
    rw [Nat.succ_mul] at h2
    exact Finset.mem_range.2 (by omega)
  · have hs' : (d.kept S).strandFrom (End.leg v 0) = some (s.1, Mark.keep S s.2.1, s.2.2) := by
      unfold Diagram.kept
      rw [strandFrom_reword, hs]
      rfl
    simp only [hs, hs', Option.elim_some, ← copiesSet_eq_biUnion hS]
    rw [doubled_kept hd
      (fun x hx => mem_marks_of_mem_strand (List.mem_of_find?_eq_some hs) hx) hS]
    unfold Diagram.kept
    rw [hg _ _ _ _ _ (Mark.keep_append _), hgc]

/-- An operation that doubles an edge, joins the copies and forgets the crossings without
marks commutes with keeping crossings. -/
theorem commutesKept_compact_doubledWith {d : Diagram Bool} (hd : d.Valid) {v : ℕ} {s : Strand}
    (hs : d.strandFrom (End.leg v 0) = some s)
    (g : List Mark → List Mark → Diagram Bool → Diagram Bool)
    (hg : ∀ (φ : List Mark → List Mark) (cs : List Bool) (wi wo : List Mark) (e : Diagram Bool),
      (∀ u u', φ (u ++ u') = φ u ++ φ u') →
        g (φ wi) (φ wo) (e.reword φ cs) = (g wi wo e).reword φ cs)
    (hgc : ∀ wi wo e, (g wi wo e).chords = e.chords)
    (hgm : ((g (doubled v s.2.1 d).2.1 (doubled v s.2.1 d).2.2 (doubled v s.2.1 d).1).marks ++
      (doubled v s.2.1 d).2.1).Perm ((doubled v s.2.1 d).2.1 ++ (doubled v s.2.1 d).2.2 ++
        (doubled v s.2.1 d).1.marks)) :
    CommutesKept (fun e => compact ((e.strandFrom (End.leg v 0)).elim e fun s =>
      g (doubled v s.2.1 e).2.1 (doubled v s.2.1 e).2.2 (doubled v s.2.1 e).1)) d := by
  have h1 := commutesKept_doubledWith hd hs g hg hgc
  have hsm := List.mem_of_find?_eq_some hs
  obtain ⟨f, hf⟩ : ∃ f : Diagram Bool → Diagram Bool,
      f = fun e => (e.strandFrom (End.leg v 0)).elim e fun s =>
        g (doubled v s.2.1 e).2.1 (doubled v s.2.1 e).2.2 (doubled v s.2.1 e).1 := ⟨_, rfl⟩
  rw [← hf] at h1
  have hfd : f d = g (doubled v s.2.1 d).2.1 (doubled v s.2.1 d).2.2 (doubled v s.2.1 d).1 := by
    rw [hf]
    simp only [hs, Option.elim_some]
  have hb : ∀ x ∈ (f d).marks, ∀ c, x.chord = some c → c < (f d).chords.length := by
    intro y hy c hc
    rw [hfd] at hy ⊢
    obtain ⟨o, x, hx, hxy⟩ := exists_of_mem_doubled
      (fun x hx => mem_marks_of_mem_strand hsm hx)
      (hgm.mem_iff.1 (List.mem_append_left _ hy))
    rw [hgc]
    change c < (d.chords ++ d.chords ++ d.chords ++ d.chords).length
    simp only [List.length_append]
    have := chord_lt_unzipMark _ _ o (fun k hk => hd.chord_lt hx hk) hxy hc
    omega
  have h2 := CommutesKept.comp h1 (commutesKept_compact hb)
  refine h2.congr ?_ fun S _ => ?_
  · rw [hf]
    rfl
  · rw [hf]
    rfl

/-- The unzip of an edge between two vertices commutes with keeping crossings. -/
theorem commutesKept_edgeUnzipFrom {d : Diagram Bool} (hd : d.Valid) (v : ℕ) :
    CommutesKept (edgeUnzipFrom v) d := by
  have hk : ∀ S v', EdgeUnzippable v v' (d.kept S) ↔ EdgeUnzippable v v' d := fun S v' =>
    edgeUnzippable_reword _ _ (Mark.wenCount_keep S) v v' d
  by_cases hu : ∃ v', EdgeUnzippable v v' d
  · obtain ⟨v', hu⟩ := hu
    obtain ⟨w, hs, hiff⟩ := hu.2.2.2.2.2
    have hs₁ : (doubled v w d).1.strandFrom (End.leg v 0) =
        some (End.leg v 0, (doubled v w d).2.1, End.leg v' 0) := by
      rw [strandFrom_doubled, hs]
      rfl
    refine CommutesKept.congr (commutesKept_compact_doubledWith hd hs (edgeUnzipWith v v')
      (fun φ cs wi wo e h => edgeUnzipWith_reword φ cs h v v' wi wo e)
      (fun wi wo e => chords_edgeUnzipWith v v' wi wo e)
      (marks_edgeUnzipWith_perm hs₁ v' _ _)) ?_ fun S _ => ?_
    · rw [edgeUnzipFrom_of hs hu, hs]
      rfl
    · have hs' : (d.kept S).strandFrom (End.leg v 0) =
          some (End.leg v 0, Mark.keep S w, End.leg v' 0) := by
        unfold Diagram.kept
        rw [strandFrom_reword, hs]
        rfl
      rw [edgeUnzipFrom_of hs' ((hk S v').2 hu), hs']
      rfl
  · refine CommutesKept.of_eq_self (edgeUnzipFrom_of_not fun v' h => hu ⟨v', h⟩) fun S _ => ?_
    exact edgeUnzipFrom_of_not fun v' h => hu ⟨v', (hk S v').1 h⟩

/-- The unzip of a capped edge commutes with keeping crossings. -/
theorem commutesKept_discUnzipFrom {d : Diagram Bool} (hd : d.Valid) (v : ℕ) :
    CommutesKept (discUnzipFrom v) d := by
  have hk : ∀ S c, DiscUnzippable v c (d.kept S) ↔ DiscUnzippable v c d := fun S c =>
    discUnzippable_reword _ _ v c d
  by_cases hu : ∃ c, DiscUnzippable v c d
  · obtain ⟨c, hu⟩ := hu
    obtain ⟨w, hs⟩ := hu.2.2
    have hs₁ : (doubled v w d).1.strandFrom (End.leg v 0) =
        some (End.leg v 0, (doubled v w d).2.1, End.cap c) := by
      rw [strandFrom_doubled, hs]
      rfl
    refine CommutesKept.congr (commutesKept_compact_doubledWith hd hs (discUnzipWith v c)
      (fun φ cs wi wo e h => discUnzipWith_reword φ cs h v c wi wo e)
      (fun wi wo e => chords_discUnzipWith v c wi wo e)
      (marks_discUnzipWith_perm hs₁ c _ _)) ?_ fun S _ => ?_
    · rw [discUnzipFrom_of hs hu, hs]
      rfl
    · have hs' : (d.kept S).strandFrom (End.leg v 0) =
          some (End.leg v 0, Mark.keep S w, End.cap c) := by
        unfold Diagram.kept
        rw [strandFrom_reword, hs]
        rfl
      rw [discUnzipFrom_of hs' ((hk S c).2 hu), hs']
      rfl
  · refine CommutesKept.of_eq_self (discUnzipFrom_of_not fun c h => hu ⟨c, h⟩) fun S _ => ?_
    exact discUnzipFrom_of_not fun c h => hu ⟨c, (hk S c).1 h⟩

/-- The unzip of an edge named by either of its stem ends commutes with keeping crossings. -/
theorem commutesKept_unzip {d : Diagram Bool} (hd : d.Valid) (ε : End) :
    CommutesKept (unzip ε) d := by
  by_cases hε : ∃ v, ε = End.leg v 0
  swap
  · exact CommutesKept.of_eq_self (unzip_of_ne (fun v hv => hε ⟨v, hv⟩) d)
      fun S _ => unzip_of_ne (fun v hv => hε ⟨v, hv⟩) _
  obtain ⟨v, rfl⟩ := hε
  have hF : ∀ S, (d.kept S).strandFrom (End.leg v 0) =
      (d.strandFrom (End.leg v 0)).map fun s => (s.1, Mark.keep S s.2.1, s.2.2) :=
    fun S => strandFrom_reword _ _ d _
  have hI : ∀ S, (d.kept S).strandInto (End.leg v 0) =
      (d.strandInto (End.leg v 0)).map fun s => (s.1, Mark.keep S s.2.1, s.2.2) :=
    fun S => strandInto_reword _ _ d _
  rcases hf : d.strandFrom (End.leg v 0) with _ | s
  swap
  · exact CommutesKept.congr (commutesKept_edgeUnzipFrom hd v) (unzip_of_from hf)
      fun S _ => unzip_of_from (by rw [hF, hf]; rfl)
  have hf' : ∀ S, (d.kept S).strandFrom (End.leg v 0) = none := fun S => by rw [hF, hf]; rfl
  rcases hi : d.strandInto (End.leg v 0) with _ | ⟨x, w, e⟩
  · refine CommutesKept.of_eq_self
      (unzip_of_into_not_leg hf fun t ht => by rw [hi] at ht; cases ht) fun S _ => ?_
    exact unzip_of_into_not_leg (hf' S) fun t ht => by rw [hI, hi] at ht; cases ht
  by_cases hx : ∃ v' l', x = End.leg v' l'
  swap
  · refine CommutesKept.of_eq_self (unzip_of_into_not_leg hf fun t ht v' l' h => hx ⟨v', l', by
      rw [hi] at ht; cases ht; exact h⟩) fun S _ => ?_
    exact unzip_of_into_not_leg (hf' S) fun t ht v' l' h => hx ⟨v', l', by
      rw [hI, hi] at ht; cases ht; exact h⟩
  obtain ⟨v', l', rfl⟩ := hx
  have hi' : ∀ S, (d.kept S).strandInto (End.leg v 0) =
      some (End.leg v' l', Mark.keep S w, e) := fun S => by rw [hI, hi]; rfl
  by_cases hl : l' = 0
  · refine CommutesKept.congr (commutesKept_edgeUnzipFrom hd v') ?_ fun S _ => ?_
    · rw [unzip_of_into_leg hf hi, if_pos hl]
    · rw [unzip_of_into_leg (hf' S) (hi' S), if_pos hl]
  · refine CommutesKept.of_eq_self ?_ fun S _ => ?_
    · rw [unzip_of_into_leg hf hi, if_neg hl]
    · rw [unzip_of_into_leg (hf' S) (hi' S), if_neg hl]

/-- The disc unzip commutes with keeping crossings. -/
theorem commutesKept_discUnzip {d : Diagram Bool} (hd : d.Valid) (ε : End) :
    CommutesKept (discUnzip ε) d := by
  by_cases hε : ∃ v, ε = End.leg v 0
  swap
  · exact CommutesKept.of_eq_self (discUnzip_of_ne (fun v hv => hε ⟨v, hv⟩) d)
      fun S _ => discUnzip_of_ne (fun v hv => hε ⟨v, hv⟩) _
  obtain ⟨v, rfl⟩ := hε
  have hF : ∀ S, (d.kept S).strandFrom (End.leg v 0) =
      (d.strandFrom (End.leg v 0)).map fun s => (s.1, Mark.keep S s.2.1, s.2.2) :=
    fun S => strandFrom_reword _ _ d _
  have hI : ∀ S, (d.kept S).strandInto (End.leg v 0) =
      (d.strandInto (End.leg v 0)).map fun s => (s.1, Mark.keep S s.2.1, s.2.2) :=
    fun S => strandInto_reword _ _ d _
  rcases hf : d.strandFrom (End.leg v 0) with _ | s
  swap
  · exact CommutesKept.congr (commutesKept_discUnzipFrom hd v) (discUnzip_of_from hf)
      fun S _ => discUnzip_of_from (by rw [hF, hf]; rfl)
  have hf' : ∀ S, (d.kept S).strandFrom (End.leg v 0) = none := fun S => by rw [hF, hf]; rfl
  rcases hi : d.strandInto (End.leg v 0) with _ | ⟨x, w, e⟩
  · refine CommutesKept.of_eq_self
      (discUnzip_of_into_not_cap hf fun t ht => by rw [hi] at ht; cases ht) fun S _ => ?_
    exact discUnzip_of_into_not_cap (hf' S) fun t ht => by rw [hI, hi] at ht; cases ht
  by_cases hx : ∃ c, x = End.cap c
  swap
  · refine CommutesKept.of_eq_self (discUnzip_of_into_not_cap hf fun t ht c h => hx ⟨c, by
      rw [hi] at ht; cases ht; exact h⟩) fun S _ => ?_
    exact discUnzip_of_into_not_cap (hf' S) fun t ht c h => hx ⟨c, by
      rw [hI, hi] at ht; cases ht; exact h⟩
  obtain ⟨c, rfl⟩ := hx
  have hi' : ∀ S, (d.kept S).strandInto (End.leg v 0) =
      some (End.cap c, Mark.keep S w, e) := fun S => by rw [hI, hi]; rfl
  obtain ⟨h, hh⟩ : ∃ h : Diagram Bool → Diagram Bool, h = fun e => switchEdge (End.leg v 2)
      (switchEdge (End.leg v 1) (switchEdge (End.leg v 0) e)) := ⟨_, rfl⟩
  have hv0 : (switch not (End.leg v 0) d).Valid := (valid_switchEdge (End.leg v 0) d).2 hd
  have hv1 : (switch not (End.leg v 1) (switch not (End.leg v 0) d)).Valid :=
    (valid_switchEdge (End.leg v 1) _).2 hv0
  have hv₁ : (h d).Valid := by rw [hh]; exact (valid_switchEdge _ _).2 hv1
  have hsw : CommutesKept h d := by
    rw [hh]
    exact ((commutesKept_switch hd not _).comp (commutesKept_switch hv0 not _)).comp
      (commutesKept_switch hv1 not _)
  have hk : ∀ S, h (d.kept S) = (h d).kept S := fun S => by
    rw [hh]
    change switch not (End.leg v 2) (switch not (End.leg v 1) (switch not (End.leg v 0)
      (d.kept S))) = _
    rw [switch_kept hd, switch_kept hv0, switch_kept hv1]
    rfl
  by_cases hu : DiscUnzippable v c (h d)
  · obtain ⟨g, hg⟩ : ∃ g : Diagram Bool → Diagram Bool, g = fun e =>
        switchEdge (End.cap d.caps) (switchEdge (End.cap c) (discUnzipFrom v e)) := ⟨_, rfl⟩
    have hcg : CommutesKept g (h d) := by
      rw [hg]
      have h2 := valid_discUnzipFrom hv₁ v
      exact ((commutesKept_discUnzipFrom hv₁ v).comp (commutesKept_switch h2 not _)).comp
        (commutesKept_switch ((valid_switchEdge (End.cap c) _).2 h2) not _)
    refine CommutesKept.congr (hsw.comp hcg) ?_ fun S _ => ?_
    · rw [discUnzip_of_into_cap hf hi]
      rw [hh] at hu ⊢
      rw [if_pos hu, hg]
      rfl
    · have hu' : DiscUnzippable v c (h (d.kept S)) := by
        rw [hk]
        exact (discUnzippable_reword _ _ v c _).2 hu
      rw [discUnzip_of_into_cap (hf' S) (hi' S)]
      rw [hh] at hu' ⊢
      rw [if_pos hu', hg]
      rfl
  · refine CommutesKept.of_eq_self ?_ fun S _ => ?_
    · rw [discUnzip_of_into_cap hf hi]
      rw [hh] at hu
      exact if_neg hu
    · have hu' : ¬DiscUnzippable v c (h (d.kept S)) := by
        rw [hk]
        exact fun h' => hu ((discUnzippable_reword _ _ v c _).1 h')
      rw [discUnzip_of_into_cap (hf' S) (hi' S)]
      rw [hh] at hu'
      exact if_neg hu'

/-- The unzip of either sort commutes with keeping crossings. -/
theorem commutesKept_unzipAt {d : Diagram Bool} (hd : d.Valid) (ε : End) :
    CommutesKept (unzipAt ε) d := by
  have hu := commutesKept_unzip hd ε
  by_cases e : unzip ε d = d
  · refine CommutesKept.congr (commutesKept_discUnzip hd ε) (if_pos e) fun S hS => if_pos ?_
    rcases unzip_eq_or_lt (hd.kept S).1 ε with h | h
    · exact h
    · rw [hu.vertices_eq hS, e, vertices_kept] at h
      exact absurd h (lt_irrefl _)
  · refine CommutesKept.congr hu (if_neg e) fun S hS => if_neg fun h => e ?_
    rcases unzip_eq_or_lt hd.1 ε with h' | h'
    · exact h'
    · rw [← hu.vertices_eq hS, h, vertices_kept] at h'
      exact absurd h' (lt_irrefl _)

/-- Wenjugation commutes with keeping crossings. -/
theorem commutesKept_wenjugate (d : Diagram Bool) : CommutesKept wenjugate d := by
  refine ⟨fun c => {c}, fun a _ b _ hab => Finset.disjoint_singleton.2 hab, fun c hc => ?_,
    fun S _ => ?_⟩
  · refine Finset.singleton_subset_iff.2 (Finset.mem_range.2 ?_)
    change c < (d.chords.map not).length
    rwa [List.length_map]
  · rw [Finset.biUnion_singleton_eq_self]
    unfold wenjugate Diagram.kept reword setChords setVertices
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, keptAttrs_map]

/-- The auxiliary operations of w-tangled foams commute with keeping crossings. -/
theorem commutesKept_foamAux {d : Diagram Bool} (hd : d.Valid) (i : End ⊕ End ⊕ End) :
    CommutesKept (foamAux i) d := by
  rcases i with ε | ε | ε
  · exact commutesKept_switch hd not ε
  · exact commutesKept_unzipAt hd ε
  · exact commutesKept_delete hd ε

/-- The auxiliary operations of orientable w-tangled foams commute with keeping crossings. -/
theorem commutesKept_ofoamAux {d : Diagram Bool} (hd : d.Valid)
    (i : (End ⊕ End ⊕ End) ⊕ Unit) : CommutesKept (ofoamAux i) d := by
  rcases i with i | u
  · exact commutesKept_foamAux hd i
  · exact commutesKept_wenjugate d

/-- The unzip of an edge between two vertices creates no wens. -/
theorem wenFree_edgeUnzipFrom {d : Diagram Bool} (hw : d.WenFree) (v : ℕ) :
    (edgeUnzipFrom v d).WenFree := by
  by_cases hu : ∃ v', EdgeUnzippable v v' d
  · obtain ⟨v', hu⟩ := hu
    obtain ⟨w, hs, -⟩ := hu.2.2.2.2.2
    have hs₁ : (doubled v w d).1.strandFrom (End.leg v 0) =
        some (End.leg v 0, (doubled v w d).2.1, End.leg v' 0) := by
      rw [strandFrom_doubled, hs]
      rfl
    rw [edgeUnzipFrom_of hs hu]
    intro h
    have h' : Mark.wen ∈ (edgeUnzipWith v v' (doubled v w d).2.1 (doubled v w d).2.2
        (doubled v w d).1).marks := by
      unfold compact at h
      rw [show ∀ (X : Diagram Bool) (f : Mark → Mark) (cs : List Bool),
        ((X.mapMarks f).setChords cs).marks = (X.mapMarks f).marks from fun _ _ _ => rfl,
        marks_mapMarks] at h
      obtain ⟨y, hy, hyw⟩ := List.mem_map.1 h
      rwa [(Diagram.Mark.map_eq_wen _ y).1 hyw] at hy
    obtain ⟨o, x, hx, hxy⟩ := exists_of_mem_doubled
      (fun x hx => mem_marks_of_mem_strand (List.mem_of_find?_eq_some hs) hx)
      ((marks_edgeUnzipWith_perm hs₁ v' _ _).mem_iff.1 (List.mem_append_left _ h'))
    exact wen_notMem_unzipMark _ _ o (fun (e : x = Mark.wen) => hw (e ▸ hx)) hxy
  · rw [edgeUnzipFrom_of_not fun v' h => hu ⟨v', h⟩]
    exact hw

/-- The unzip of a capped edge creates no wens. -/
theorem wenFree_discUnzipFrom {d : Diagram Bool} (hw : d.WenFree) (v : ℕ) :
    (discUnzipFrom v d).WenFree := by
  by_cases hu : ∃ c, DiscUnzippable v c d
  · obtain ⟨c, hu⟩ := hu
    obtain ⟨w, hs⟩ := hu.2.2
    have hs₁ : (doubled v w d).1.strandFrom (End.leg v 0) =
        some (End.leg v 0, (doubled v w d).2.1, End.cap c) := by
      rw [strandFrom_doubled, hs]
      rfl
    rw [discUnzipFrom_of hs hu]
    intro h
    have h' : Mark.wen ∈ (discUnzipWith v c (doubled v w d).2.1 (doubled v w d).2.2
        (doubled v w d).1).marks := by
      unfold compact at h
      rw [show ∀ (X : Diagram Bool) (f : Mark → Mark) (cs : List Bool),
        ((X.mapMarks f).setChords cs).marks = (X.mapMarks f).marks from fun _ _ _ => rfl,
        marks_mapMarks] at h
      obtain ⟨y, hy, hyw⟩ := List.mem_map.1 h
      rwa [(Diagram.Mark.map_eq_wen _ y).1 hyw] at hy
    obtain ⟨o, x, hx, hxy⟩ := exists_of_mem_doubled
      (fun x hx => mem_marks_of_mem_strand (List.mem_of_find?_eq_some hs) hx)
      ((marks_discUnzipWith_perm hs₁ c _ _).mem_iff.1 (List.mem_append_left _ h'))
    exact wen_notMem_unzipMark _ _ o (fun (e : x = Mark.wen) => hw (e ▸ hx)) hxy
  · rw [discUnzipFrom_of_not fun c h => hu ⟨c, h⟩]
    exact hw

/-- The auxiliary operations of orientable w-tangled foams create no wens. -/
theorem wenFree_ofoamAux {d : Diagram Bool} (hw : d.WenFree)
    (i : (End ⊕ End ⊕ End) ⊕ Unit) : (ofoamAux i d).WenFree := by
  have hs : ∀ (ε : End) (e : Diagram Bool), e.WenFree → (switchEdge ε e).WenFree :=
    fun ε e he => (wenFree_switch not ε e).2 he
  rcases i with (ε | ε | ε) | u
  · exact hs ε d hw
  · change (unzipAt ε d).WenFree
    unfold unzipAt
    split_ifs
    · unfold discUnzip
      split
      · split_ifs
        · split
          · exact wenFree_discUnzipFrom hw _
          · simp only
            split_ifs
            · exact hs _ _ (hs _ _ (wenFree_discUnzipFrom (hs _ _ (hs _ _ (hs _ _ hw))) _))
            · exact hw
          · exact hw
        · exact hw
      · exact hw
    · unfold unzip
      split
      · split_ifs
        · split
          · exact wenFree_edgeUnzipFrom hw _
          · split_ifs
            · exact wenFree_edgeUnzipFrom hw _
            · exact hw
          · exact hw
        · exact hw
      · exact hw
  · exact hw.delete ε
  · exact hw

end WFoamB
