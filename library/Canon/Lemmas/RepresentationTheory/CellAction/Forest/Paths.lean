import Canon.Lemmas.RepresentationTheory.CellAction.Forest.Links
import Canon.Lemmas.RepresentationTheory.CellAction.Peel

/-!
# Paths through the vertices of a forest

Every letter is that of a vertex. For every vertex and every other letter there is a path through
the vertex over the two letters: the vertex alone, the vertex and its neighbour along a simple
edge, or the levels of a multiple edge.

* `CellAction.Vertex.exists_letter_eq`: the letters of vertices exhaust the letters.
* `CellAction.Vertex.exists_path_of_orth`, `CellAction.Vertex.exists_path_of_simple`,
  `CellAction.Vertex.exists_path_of_multiple`: the paths.
-/

open MvPolynomial

namespace CellAction

variable {k S : Type} [Field k] {Ω : Weights k S} {len : S → S → ℕ}

namespace Weights

theorem isPathFrom_iff {β : Base S} (hβ : β.letters.Nodup) : ∀ {l : List S},
    Ω.IsPathFrom β l ↔
      (l ++ [β.top]).IsChain Ω.IsSimple ∧ (l ++ β.letters).Nodup
  | [] => by simp [IsPathFrom, hβ]
  | c :: l => by
    rw [IsPathFrom, isPathFrom_iff hβ, List.cons_append, List.cons_append, List.nodup_cons,
      List.isChain_cons]
    have hh : (l ++ [β.top]).head? = some (β.last l) := by cases l <;> simp [Base.last]
    simp only [hh, Option.mem_def, Option.some.injEq, forall_eq']
    tauto

end Weights

namespace Vertex

/-- Every letter is the letter of a vertex. -/
theorem exists_letter_eq (hfor : Ω.IsForest len) (r : S) : ∃ v : Vertex Ω len, v.letter = r := by
  classical
  by_cases hr : Ω.IsBase len (.root r)
  · exact ⟨⟨.root r, [], hr, trivial⟩, rfl⟩
  simp only [Weights.IsBase, not_forall, not_not] at hr
  obtain ⟨l, hl, t, hm⟩ := hr
  obtain ⟨hch, hnd⟩ := (Weights.isPathFrom_iff (by simp [Base.letters])).1 hl
  simp only [Base.letters, Base.top] at hch hnd
  obtain ⟨s, L, hL⟩ : ∃ s L, l ++ [r] = s :: L := by
    cases l <;> exact ⟨_, _, rfl⟩
  have hs : (Base.root r).last l = s := by
    have := congrArg List.head? hL
    cases l <;> simpa [Base.last, Base.top] using this
  rw [hs] at hm
  rw [hL] at hch hnd
  have hn : 1 < len s t := by have := hfor.three_le hm; omega
  have ht : t ∉ s :: L := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact hm.1.ne h.symm
    obtain ⟨A, B, rfl⟩ := List.append_of_mem h
    cases A with
    | nil => exact hm.2 (List.isChain_cons_cons.1 hch).1
    | cons a A =>
      refine hm.1.entry_ne (hfor.noCycle (a := s) (b := t) (l := a :: A) ?_ (by simp) ?_)
      · refine List.Nodup.of_append_left (l₂ := B) ?_
        simpa using hnd
      · refine List.IsChain.left_of_append (l₂ := B) ?_
        simpa using hch.imp fun _ _ h => h.entry_ne
  have hpath : Ω.IsPathFrom (.level s t 1) L.reverse := by
    refine (Weights.isPathFrom_iff (by simp [Base.letters, hm.1.ne])).2 ⟨?_, ?_⟩
    · rw [show L.reverse ++ [(Base.level s t 1).top] = (s :: L).reverse by
        simp [Base.top], List.isChain_reverse]
      exact hch.imp fun _ _ h => h.symm
    · have hp : (L.reverse ++ [s, t]).Perm (t :: s :: L) :=
        (List.perm_append_comm).trans ((List.Perm.swap t s _).trans
          (((List.reverse_perm L).cons _).cons _))
      exact hp.nodup_iff.2 (List.nodup_cons.2 ⟨ht, hnd⟩)
  refine ⟨⟨.level s t 1, L.reverse, ⟨hm, le_rfl, hn⟩, hpath⟩, ?_⟩
  rcases List.eq_nil_or_concat L with rfl | ⟨A, a, rfl⟩
  · cases l with
    | nil => simp at hL; simp [letter, Base.last, Base.top, hL]
    | cons c l => simp at hL
  · have : r = a := by
      have := congrArg List.getLast? hL
      simpa [List.getLast?_cons, List.getLast?_append] using this
    simp [letter, Base.last, this]

variable [NeZero (2 : k)] [Fintype S] [DecidableEq S] {v w w' : Vertex Ω len} {t : S}

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem IsLevelStep.isMultiple (h : IsLevelStep v w) : Ω.IsMultiple v.letter w.letter := by
  obtain ⟨s, o, n, h1, h2, h3, h4⟩ := h
  have hβ : Ω.IsBase len (.level s o n) := h1 ▸ v.isBase
  simpa [letter, h1, h2, h3, h4, Base.last, Base.top] using hβ.1

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem IsStep.isEdge (h : IsStep v w) : Ω.IsEdge v.letter w.letter := by
  rcases h with h | h
  · exact ⟨h.not_mem.2.1.symm, h.not_mem.2.symm.entry_ne, h.not_mem.2.entry_ne⟩
  · exact h.isMultiple.1

omit [NeZero (2 : k)] [Fintype S] [DecidableEq S] in
theorem isEdge_of_mem_targets (h : w ∈ targets v t) : Ω.IsEdge v.letter t := by
  obtain ⟨rfl, hs | hs⟩ := mem_targets.1 h
  exacts [hs.isEdge, hs.isEdge.symm]

theorem eq_of_isSimple (hs : Ω.IsSimple v.letter t) (h : w ∈ targets v t)
    (h' : w' ∈ targets v t) : w = w' := by
  rcases eq_or_levels h h' with e | ⟨hl, -⟩ | ⟨hl, -⟩
  · exact e
  all_goals
    have hm := hl.isMultiple
  exacts [absurd hs (by rw [(mem_targets.1 h).1] at hm; exact hm.2),
    absurd hs (by rw [(mem_targets.1 h').1] at hm; exact hm.2)]

variable (hfor : Ω.IsForest len)

include hfor in
omit [NeZero (2 : k)] [Fintype S] in
theorem exists_mem_targets_of_isSimple (hs : Ω.IsSimple v.letter t) : ∃ w, w ∈ targets v t := by
  by_cases ht : t ∈ v.supp
  swap
  · exact ⟨v.extend t hs.symm ht, mem_targets.2 ⟨rfl, Or.inl (Or.inl ⟨rfl, t, rfl⟩)⟩⟩
  cases hp : v.path with
  | cons c l =>
    have hc : v.letter = c := by simp [letter, hp, Base.last]
    have htp : t = v.base.last l := by
      by_contra h
      exact hs.entry_ne (hc ▸ entry_eq_zero_of_mem hfor hp ht (fun e => hs.1 (hc.trans e.symm)) h)
    have hpath : Ω.IsPathFrom v.base (c :: l) := hp ▸ v.isPath
    exact ⟨⟨v.base, l, v.isBase, hpath.2.2⟩,
      mem_targets.2 ⟨htp.symm, Or.inr (Or.inl ⟨rfl, c, hp⟩)⟩⟩
  | nil =>
    have hl : v.letter = v.base.top := by simp [letter, hp, Base.last]
    rw [supp, hp, List.nil_append] at ht
    cases hb : v.base with
    | root r =>
      rw [hb] at ht hl
      exact absurd (hl.trans (List.mem_singleton.1 ht).symm) hs.1
    | level s o n =>
      rw [hb] at ht hl
      rcases List.mem_cons.1 ht with rfl | ht
      · exact absurd hl hs.1
      have hβ : Ω.IsBase len (.level s o n) := hb ▸ v.isBase
      rw [hl, List.mem_singleton.1 ht] at hs
      exact absurd hs hβ.1.2

include hfor in
omit [NeZero (2 : k)] [Fintype S] in
/-- A vertex at a multiple edge is a level of it. -/
theorem eq_level_of_isMultiple (hm : Ω.IsMultiple v.letter t) :
    ∃ n, v.base = .level v.letter t n ∧ v.path = [] := by
  have ht : t ∈ v.supp := by
    by_contra ht
    exact hm.2 (isSimple_of_not_mem hfor ht hm.1.entry_ne).symm
  cases hp : v.path with
  | cons c l =>
    have hc : v.letter = c := by simp [letter, hp, Base.last]
    have hpath : Ω.IsPathFrom v.base (c :: l) := hp ▸ v.isPath
    by_cases htp : t = v.base.last l
    · rw [hc, htp] at hm; exact absurd hpath.1 hm.2
    · exact absurd (hc ▸ entry_eq_zero_of_mem hfor hp ht (fun e => hm.1.ne (hc.trans e.symm)) htp)
        hm.1.entry_ne
  | nil =>
    have hl : v.letter = v.base.top := by simp [letter, hp, Base.last]
    rw [supp, hp, List.nil_append] at ht
    cases hb : v.base with
    | root r =>
      rw [hb] at ht hl
      exact absurd (hl.trans (List.mem_singleton.1 ht).symm) hm.1.ne
    | level s o n =>
      rw [hb] at ht hl
      refine ⟨n, ?_, rfl⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact absurd hl hm.1.ne
      · rw [hl, List.mem_singleton.1 ht]; rfl

include hfor in
/-- The path of one vertex over orthogonal letters. -/
theorem exists_path_of_orth (v : Vertex Ω len) {i : S} (h : ¬Ω.IsEdge v.letter i) :
    ∃ P : Path (links hfor) v.letter i 2, P.place 1 = v := by
  refine ⟨⟨fun _ => v, fun _ _ _ _ _ => by omega, fun _ _ => Or.inl rfl, ?_⟩, rfl⟩
  intro j t w h1 h2 ht hne
  refine ⟨fun hw => absurd (isEdge_of_mem_targets hw) ?_, fun ⟨j', _, _, _, _⟩ => by omega⟩
  rcases ht with rfl | rfl
  exacts [absurd rfl hne, h]

include hfor in
/-- The path of the two vertices over a simple edge. -/
theorem exists_path_of_simple (v : Vertex Ω len) {i : S} (h : Ω.IsSimple v.letter i) :
    ∃ P : Path (links hfor) v.letter i 3, P.place 1 = v := by
  obtain ⟨w, hw⟩ := exists_mem_targets_of_isSimple hfor h
  have hwl : w.letter = i := (mem_targets.1 hw).1
  have hvw : v ≠ w := fun e => h.1 (e ▸ hwl)
  refine ⟨⟨fun j => if j = 1 then v else w, ?_, ?_, ?_⟩, by simp⟩
  · intro i' j' _ _ _ _ he
    by_cases h1 : i' = 1 <;> by_cases h2 : j' = 1 <;> simp [h1, h2, hvw, hvw.symm] at he <;> omega
  · intro j _ _
    by_cases h1 : j = 1
    · exact Or.inl (by simp [h1, cells])
    · exact Or.inr (by simpa [h1, cells] using hwl)
  · intro j t w' h1 h2 ht hne
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · obtain rfl : t = i := ht.resolve_left (by simpa [cells] using hne)
      refine ⟨fun hw' => ⟨2, by norm_num, by norm_num, Or.inr rfl, eq_of_isSimple h hw' hw⟩, ?_⟩
      rintro ⟨j', h1', h2', hj, rfl⟩
      obtain rfl : j' = 2 := by omega
      exact hw
    · obtain rfl : t = v.letter := ht.resolve_right (by simpa [cells, hwl] using hne)
      refine ⟨fun hw' => ⟨1, by norm_num, by norm_num, Or.inl rfl, ?_⟩, ?_⟩
      · exact eq_of_isSimple (hwl.symm ▸ h.symm) hw' (mem_targets_comm hw)
      rintro ⟨j', h1', h2', hj, rfl⟩
      obtain rfl : j' = 1 := by omega
      exact mem_targets_comm hw

/-- The letter of the level `j` of an edge whose level `n` has the letter `s`. -/
def levelTop (s o : S) (n : ℕ) (j : ℤ) : S := if Even (j + n) then s else o

include hfor in
/-- The path of the levels of a multiple edge. -/
theorem exists_path_of_multiple (v : Vertex Ω len) {i : S} (h : Ω.IsMultiple v.letter i) :
    ∃ (P : Path (links hfor) v.letter i (len v.letter i)) (p : ℤ),
      1 ≤ p ∧ p < len v.letter i ∧ P.place p = v := by
  obtain ⟨n, hb, hp⟩ := eq_level_of_isMultiple hfor h
  set s := v.letter
  have hn : Ω.IsBase len (.level s i n) := hb ▸ v.isBase
  have htop : ∀ j : ℕ, Even ((j : ℤ) + n) ∧ levelTop s i n j = s ∧ levelTop i s n j = i ∨
      ¬Even ((j : ℤ) + n) ∧ levelTop s i n j = i ∧ levelTop i s n j = s := fun j => by
    by_cases he : Even ((j : ℤ) + n) <;> simp [levelTop, he]
  have hbase : ∀ j : ℕ, 1 ≤ j → j < len s i →
      Ω.IsBase len (.level (levelTop s i n j) (levelTop i s n j) j) := fun j h1 h2 => by
    rcases htop j with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩ <;> rw [e1, e2]
    exacts [⟨h, h1, h2⟩, ⟨h.symm, h1, by rwa [hfor.len_comm h]⟩]
  let place : ℤ → Vertex Ω len := fun j =>
    if hj : 1 ≤ j.toNat ∧ j.toNat < len s i then
      ⟨.level (levelTop s i n j.toNat) (levelTop i s n j.toNat) j.toNat, [],
        hbase _ hj.1 hj.2, trivial⟩
    else v
  have hplace : ∀ j : ℤ, 1 ≤ j → j < len s i →
      (place j).base = .level (levelTop s i n j) (levelTop i s n j) j.toNat ∧
        (place j).path = [] := fun j h1 h2 => by
    have hj : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg (by omega)
    simp only [place, dif_pos (show 1 ≤ j.toNat ∧ j.toNat < len s i by omega), hj, and_self]
  have hlet : ∀ j : ℤ, 1 ≤ j → j < len s i → (place j).letter = levelTop s i n j :=
    fun j h1 h2 => by simp [letter, hplace j h1 h2, Base.last, Base.top]
  have hvp : place n = v := by
    obtain ⟨e1, e2⟩ := hplace n (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    refine Vertex.ext ?_ (e2.trans hp.symm)
    rw [e1, hb]; simp [levelTop]
  refine ⟨⟨place, ?_, ?_, ?_⟩, n, by exact_mod_cast hn.2.1, by exact_mod_cast hn.2.2, hvp⟩
  · intro a b ha ha' hb' hb'' he
    have := congrArg Vertex.base he
    rw [(hplace a ha ha').1, (hplace b hb' hb'').1] at this
    have := (Base.level.inj this).2.2
    omega
  · intro j h1 h2
    change (place j).letter = _ ∨ (place j).letter = _
    rw [hlet j h1 h2]
    by_cases he : Even (j + (n : ℤ)) <;> simp [levelTop, he]
  · intro j t w h1 h2 ht hne
    change t ≠ (place j).letter at hne
    rw [hlet j h1 h2] at hne
    obtain ⟨hpb, hpp⟩ := hplace j h1 h2
    have hsucc : ∀ j : ℤ, levelTop s i n (j + 1) = levelTop i s n j ∧
        levelTop i s n (j + 1) = levelTop s i n j := fun j => by
      by_cases he : Even (j + (n : ℤ)) <;>
        simp [levelTop, he, add_right_comm j 1 (n : ℤ)]
    have htj : t = levelTop i s n j := by
      by_cases he : Even (j + (n : ℤ)) <;> simp [levelTop, he] at hne ⊢
      exacts [ht.resolve_left hne, ht.resolve_right hne]
    have hsup : t ∈ (place j).supp := by simp [supp, hpb, hpp, Base.letters, htj]
    constructor
    · intro hw
      obtain ⟨hwl, (hw | hw) | (hw | hw)⟩ := mem_targets.1 hw
      · exact absurd hsup (hwl ▸ hw.not_mem.1)
      · obtain ⟨a, b, q, e1, e2, e3, e4⟩ := hw
        obtain ⟨rfl, rfl, rfl⟩ := Base.level.inj (e1.symm.trans hpb)
        have hq := w.isBase
        rw [e3] at hq
        have hlen : len (levelTop i s n j) (levelTop s i n j) = len s i := by
          by_cases he : Even (j + (n : ℤ)) <;> simp [levelTop, he, hfor.len_comm h]
        have hlt : j + 1 < len s i := by
          have := hq.2.2
          rw [hlen] at this
          omega
        obtain ⟨f1, f2⟩ := hplace (j + 1) (by omega) hlt
        refine ⟨j + 1, by omega, hlt, Or.inr rfl, Vertex.ext ?_ (e4.trans f2.symm)⟩
        rw [e3, f1, (hsucc j).1, (hsucc j).2, show (j + 1).toNat = j.toNat + 1 by omega]
      · obtain ⟨-, c, hc⟩ := hw
        simp [hpp] at hc
      · obtain ⟨a, b, q, e1, e2, e3, e4⟩ := hw
        obtain ⟨rfl, rfl, hq⟩ := Base.level.inj (e3.symm.trans hpb)
        have hq' := w.isBase
        rw [e1] at hq'
        have hq1 := hq'.2.1
        obtain ⟨f1, f2⟩ := hplace (j - 1) (by omega) (by omega)
        refine ⟨j - 1, by omega, by omega, Or.inl rfl, Vertex.ext ?_ (e2.trans f2.symm)⟩
        obtain ⟨g1, g2⟩ := hsucc (j - 1)
        rw [sub_add_cancel] at g1 g2
        rw [e1, f1, g1, g2, show q = (j - 1).toNat by omega]
    · rintro ⟨j', h1', h2', hj, rfl⟩
      obtain ⟨f1, f2⟩ := hplace j' h1' h2'
      rcases hj with rfl | rfl
      · obtain ⟨g1, g2⟩ := hsucc (j - 1)
        rw [sub_add_cancel] at g1 g2
        refine mem_targets.2 ⟨by rw [hlet _ h1' h2', htj, g2], Or.inr (Or.inr
          ⟨_, _, _, f1, f2, ?_, hpp⟩)⟩
        rw [hpb, g1, g2, show j.toNat = (j - 1).toNat + 1 by omega]
      · obtain ⟨g1, g2⟩ := hsucc j
        refine mem_targets.2 ⟨by rw [hlet _ h1' h2', htj, g1], Or.inl (Or.inr
          ⟨_, _, _, hpb, hpp, ?_, f2⟩)⟩
        rw [f1, g1, g2, show (j + 1).toNat = j.toNat + 1 by omega]

end Vertex

end CellAction
