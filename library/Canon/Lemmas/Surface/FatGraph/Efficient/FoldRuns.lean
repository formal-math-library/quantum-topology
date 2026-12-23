/-
Cancellation of the image of a boundary cycle by folding neighbouring strands.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Corners
import Canon.Lemmas.Surface.FatGraph.Efficient.ImageItems
import Mathlib.Data.List.Cycle

/-!
# Runs of folded strands

The strands along a boundary cycle are gathered into runs; a run keeps the dart of its first
strand and the winding which is left after its other strands have cancelled.  A backtrack between
runs only occurs after a fold, and merging removes it.

These are auxiliary definitions; none of them is a notion of a source.

* `Surface.FatGraph.FatMap.FoldRun`, `Surface.FatGraph.FatMap.IsRunList`: runs and their lists.
* `Surface.FatGraph.FatMap.IsRunList.exists_shorter`: a backtrack is cancelled.
* `Surface.FatGraph.FatMap.exists_runList_eq_boundary`: in the end the runs lie along a boundary
  cycle.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-! ### Chord ends with a given winding -/

theorem pow_inj_of_le_valence {a : G.Dart} {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hiN : i ≤ G.valence a) (hjN : j ≤ G.valence a) (h : (G.σ ^ i) a = (G.σ ^ j) a) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd h (pow_ne_pow hij (show j < i + G.valence a by omega))
  · exact hij
  · exact absurd h.symm (pow_ne_pow hij (show i < j + G.valence a by omega))

/-- At a marked vertex the other end of a chord is its winding away. -/
theorem zpow_keyOffset {e : G.Dart × ℕ} (hm : e.1 ∈ G.marked) :
    (G.σ ^ G.keyOffset e) e.1 = G.mateDart e := by
  rw [keyOffset, if_pos hm]
  by_cases h : e.2 ≤ G.valence e.1
  · rw [if_pos h, zpow_natCast]
    exact (mateDart_of_le h).symm
  · have hk := keyBound_of_mem hm
    have hfix : (G.σ ^ (2 * G.valence e.1)) e.1 = e.1 := by
      rw [two_mul, pow_add, Equiv.Perm.mul_apply, σ_pow_valence, σ_pow_valence]
    have h2 := not_le.1 h
    rw [if_neg h, mateDart, if_pos ⟨hm, h2⟩, ← zpow_natCast G.σ (e.2 - 1),
      show ((e.2 - 1 : ℕ) : ℤ) = ((e.2 : ℤ) - G.keyBound e.1) + ((2 * G.valence e.1 : ℕ) : ℤ) by
        omega, zpow_add, Equiv.Perm.mul_apply, zpow_natCast G.σ (2 * G.valence e.1), hfix]

/-- A chord end is given by its darts and its winding. -/
theorem eq_of_keyOffset_eq {e e' : G.Dart × ℕ} (he : G.IsChordEnd e) (he' : G.IsChordEnd e')
    (h₁ : e.1 = e'.1) (h₂ : G.mateDart e = G.mateDart e')
    (h₃ : G.keyOffset e = G.keyOffset e') : e = e' := by
  obtain ⟨a, r⟩ := e
  obtain ⟨b, s⟩ := e'
  obtain rfl : a = b := h₁
  refine Prod.ext rfl ?_
  have hr := he.1
  have hs := he'.1
  by_cases hm : a ∈ G.marked
  · have hk := keyBound_of_mem hm
    have := he.2
    have := he'.2
    simp only [keyOffset, if_pos hm] at h₃
    show r = s
    dsimp only at *
    split_ifs at h₃ <;> omega
  · have hrN := he.le_valence_of_notMem hm
    have hsN := he'.le_valence_of_notMem hm
    rw [mateDart_of_le hrN, mateDart_of_le hsN] at h₂
    exact pow_inj_of_le_valence hr hs hrN hsN h₂

namespace FatMap

section Strands

variable {g : FatMap G G}

theorem next_lastStrand (g : FatMap G H) (a : G.Dart) :
    g.subdivision.next (g.strandRev (g.first (G.τ a))) = g.first (G.next a) := by
  show g.subdivision.σ (g.subdivision.τ (g.subdivision.τ (g.first (G.τ a)))) = _
  rw [g.subdivision.τ_τ, g.σ_first]
  rfl

theorem cornerTurn_lastStrand (g : FatMap G H) (a : G.Dart) :
    g.cornerTurn (g.strandRev (g.first (G.τ a))) = g.endImage (G.τ a, 1) := by
  show g.unit.endImage (g.subdivision.τ (g.subdivision.τ (g.first (G.τ a))), 1) = _
  rw [g.subdivision.τ_τ, g.unit_endImage_first]

/-- Only the last strand of a dart is folded with the next one. -/
theorem IsLegal.eq_lastStrand (hg : g.IsLegal) {s : g.Strands} (h0 : (g.cornerTurn s).2 = 0) :
    s = g.strandRev (g.first (G.τ s.1)) := by
  have hrev : ((g.strandRev s).2 : ℕ) = 0 := by
    by_contra h
    rw [cornerTurn, g.unit_endImage_inner h] at h0
    exact hg _ h 0 h0
  show s = g.subdivision.τ (g.first (g.subdivision.τ s).1)
  rw [← g.eq_first hrev, g.subdivision.τ_τ]

theorem getElem_strandList (g : FatMap G H) (a : G.Dart) (i : ℕ) (h : i < (g.strandList a).length) :
    (g.strandList a)[i] = ⟨a, ⟨i, by simpa [strandList] using h⟩⟩ := by
  simp only [strandList, List.getElem_map, List.getElem_finRange]
  rfl

theorem isChain_strandList (g : FatMap G H) (a : G.Dart) :
    (g.strandList a ++ [g.first (G.next a)]).IsChain (fun s t => t = g.subdivision.next s) := by
  have hn : (g.strandList a).length = (g.word a).length := by simp [strandList]
  have hlen := g.length_word_reverse a
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [List.length_append, List.length_singleton, hn] at hi
  have e : (g.strandList a ++ [g.first (G.next a)])[i]'(by simp [hn]; omega) =
      ⟨a, ⟨i, by omega⟩⟩ := by
    rw [List.getElem_append_left (by omega), g.getElem_strandList]
  rw [e]
  by_cases hl : i + 1 < (g.word a).length
  · rw [List.getElem_append_left (by omega), g.getElem_strandList]
    have hne : ((g.strandRev ⟨a, ⟨i, by omega⟩⟩).2 : ℕ) ≠ 0 := by
      simp only [strandRev]
      omega
    refine strand_ext ?_ ?_
    · show _ = (g.strandStep G.σ (g.strandRev ⟨a, ⟨i, by omega⟩⟩)).1
      rw [strandStep, dif_neg hne]
      simp [strandCross, strandRev, G.τ_τ]
    · show _ = ((g.strandStep G.σ (g.strandRev ⟨a, ⟨i, by omega⟩⟩)).2 : ℕ)
      rw [strandStep, dif_neg hne]
      simp only [strandCross, strandRev]
      omega
  · rw [List.getElem_append_right (by omega)]
    have hs : (⟨a, ⟨i, by omega⟩⟩ : g.Strands) = g.strandRev (g.first (G.τ a)) :=
      strand_ext (G.τ_τ a).symm (by simp only [strandRev, first]; omega)
    simp [hs, next_lastStrand]

theorem strandList_eq_cons (g : FatMap G H) (a : G.Dart) :
    ∃ l, g.strandList a = g.first a :: l := by
  obtain ⟨n, hn⟩ : ∃ n, (g.word a).length = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_of_ne_nil (g.word_ne_nil a))).symm⟩
  have hl : g.strandList a ≠ [] := fun h => by
    have := congrArg List.length h
    simp [strandList, hn] at this
  obtain ⟨b, l, hb⟩ := List.exists_cons_of_ne_nil hl
  refine ⟨l, hb.trans ?_⟩
  have h0 : b = (g.strandList a)[0]'(List.length_pos_of_ne_nil hl) := by simp [hb]
  rw [show b = g.first a from h0.trans (g.getElem_strandList a 0 _)]

theorem isChain_flatMap_strandList (g : FatMap G H) : ∀ (m : List G.Dart) (a b : G.Dart),
    (a :: (m ++ [b])).IsChain (fun x y => y = G.next x) →
      ((a :: m).flatMap g.strandList ++ [g.first b]).IsChain
        (fun s t => t = g.subdivision.next s)
  | [], a, b, h => by
    obtain rfl : b = G.next a := (List.isChain_cons_cons.1 h).1
    simpa using g.isChain_strandList a
  | c :: m, a, b, h => by
    obtain ⟨hc, h⟩ := List.isChain_cons_cons.1 (show (a :: c :: (m ++ [b])).IsChain _ from h)
    subst hc
    have ih := isChain_flatMap_strandList g m _ b h
    obtain ⟨l, hl⟩ := g.strandList_eq_cons (G.next a)
    have e : (G.next a :: m).flatMap g.strandList ++ [g.first b] =
        [g.first (G.next a)] ++ (l ++ m.flatMap g.strandList ++ [g.first b]) := by
      simp [hl]
    rw [e] at ih
    have := (g.isChain_strandList a).append_overlap ih (List.cons_ne_nil _ _)
    simpa [hl] using this

theorem cycleStrands_eq_cons (g : FatMap G H) (d : G.Dart) :
    ∃ l, g.cycleStrands d = g.first d :: l := by
  obtain ⟨l, hl⟩ := g.strandList_eq_cons d
  obtain ⟨p, hp⟩ : ∃ p, G.cyclePeriod d = p + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (cyclePeriod_pos d)).symm⟩
  refine ⟨l ++ ((List.range p).map (G.next^[· + 1] d)).flatMap g.strandList, ?_⟩
  simp [cycleStrands, cycleWord, hp, List.range_succ_eq_map, hl, Function.comp_def]

theorem chain_cycleStrands (g : FatMap G H) (d : G.Dart) :
    Cycle.Chain (fun s t => t = g.subdivision.next s) (g.cycleStrands d : Cycle g.Strands) := by
  obtain ⟨l, hl⟩ := g.cycleStrands_eq_cons d
  obtain ⟨m, hm⟩ : ∃ m, G.cycleWord d = d :: m := by
    obtain ⟨p, hp⟩ : ∃ p, G.cyclePeriod d = p + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (cyclePeriod_pos d)).symm⟩
    exact ⟨(List.range p).map (G.next^[· + 1] d), by
      simp [cycleWord, hp, List.range_succ_eq_map, Function.comp_def]⟩
  have hc : (d :: (m ++ [d])).IsChain (fun x y => y = G.next x) := by
    have := isChain_cycleWord_append (H := G) d
    rw [hm] at this
    exact this.prefix ⟨m, by simp⟩
  have := g.isChain_flatMap_strandList m d d hc
  rw [← hm] at this
  change (g.cycleStrands d ++ [g.first d]).IsChain _ at this
  rw [hl] at this ⊢
  simpa using this

theorem mem_cycleStrands_iff (g : FatMap G H) {d : G.Dart} {s : g.Strands} :
    s ∈ g.cycleStrands d ↔ G.OnCycle d s.1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha, hs⟩ := List.mem_flatMap.1 h
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
    exact mem_cycleWord_iff.1 ha
  · exact List.mem_flatMap.2 ⟨s.1, mem_cycleWord_iff.2 h,
      List.mem_map.2 ⟨s.2, List.mem_finRange _, rfl⟩⟩

theorem nodup_cycleStrands (g : FatMap G H) (d : G.Dart) : (g.cycleStrands d).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a _ => (List.nodup_finRange _).map fun i j h =>
    Fin.ext (congrArg (fun s : g.Strands => (s.2 : ℕ)) h), (nodup_cycleWord d).imp ?_⟩
  intro a b hab s ha hb
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨j, -, h⟩ := List.mem_map.1 hb
  exact hab (congrArg Sigma.fst h).symm

end Strands

/-! ### Runs -/

/-- A piece of a boundary cycle of which only the dart under the first strand and a winding are
left. -/
structure FoldRun (g : FatMap G H) where
  /-- The strand which is left. -/
  head : g.Strands
  /-- The winding which is left after it. -/
  offset : ℤ
  /-- The strands which have cancelled. -/
  tail : List g.Strands

variable {g : FatMap G G}

/-- All strands of a run. -/
def FoldRun.strands (e : g.FoldRun) : List g.Strands :=
  e.head :: e.tail

/-- The last strand of a run. -/
def FoldRun.last (e : g.FoldRun) : g.Strands :=
  e.strands.getLast (List.cons_ne_nil _ _)

/-- The item of a run. -/
def FoldRun.item (e : g.FoldRun) : G.Dart × ℤ :=
  (e.head.over, e.offset)

/-- A run has one degenerate corner inside or at its end. -/
def FoldRun.HasOneFold (e : g.FoldRun) : Prop :=
  ∃! s, s ∈ e.strands ∧ (g.cornerTurn s).2 = 0

/-- The strands after the first one are folded from a degenerate corner outwards. -/
def FoldRun.IsBlock (e : g.FoldRun) : Prop :=
  ∃ bk fw : List g.Strands, e.tail = bk ++ fw ∧
    (g.cornerTurn ((e.head :: bk).getLast (List.cons_ne_nil _ _))).2 = 0 ∧
      List.Forall₂ (fun b f => g.IsLtSucc (g.strandRev b) f) bk.reverse fw

/-- One run follows another one. -/
def Follows (g : FatMap G G) (a b : g.FoldRun) : Prop :=
  G.IsItemPair a.item b.item ∧ b.head = g.subdivision.next a.last ∧
    (a.HasOneFold → G.IsBacktrack a.item b.item → g.IsLtSucc (g.strandRev a.head) b.head)

/-- A list of runs along the cycle of `d` whose items are conjugate to the cycle of `e`. -/
structure IsRunList (g : FatMap G G) (d e : G.Dart) (l : List g.FoldRun) : Prop where
  perm : (l.flatMap FoldRun.strands).Perm (g.cycleStrands d)
  follows : Cycle.Chain g.Follows (l : Cycle g.FoldRun)
  isChain : ∀ a ∈ l, a.strands.IsChain (fun s t => t = g.subdivision.next s)
  offset_eq : ∀ a ∈ l, a.tail = [] → a.offset = G.keyOffset (g.cornerTurn a.head)
  exists_fold : ∀ a ∈ l, a.tail ≠ [] → ∃ s ∈ a.strands, (g.cornerTurn s).2 = 0
  isBlock : ∀ a ∈ l, a.HasOneFold → a.IsBlock
  conj : ∃ c, G.blowUp.PathEquiv (G.itemsWord (l.map FoldRun.item))
    (c ++ G.itemsWord ((G.cycleWord e).map G.boundaryItem) ++ G.blowUp.revWalk c)

/-- Successive strands give an item pair. -/
theorem isItemPair_strandItem (ht : g.IsTight) (hg : g.IsLegal) (s : g.Strands) :
    G.IsItemPair (g.strandItem s) (g.strandItem (g.subdivision.next s)) := by
  have hτ : (g.strandRev s).over = G.τ s.over := g.over_strandRev s
  have hsv : G.SameVertex (G.τ s.over) (g.subdivision.next s).over :=
    hτ ▸ g.sameVertex_over_nextStrand (g.strandRev s)
  have h1 : (g.cornerTurn s).1 = G.τ s.over := (cornerTurn_fst s).trans hτ
  refine ⟨hsv, fun hm => ?_, fun hm => ?_⟩
  · show (g.subdivision.next s).over = (G.σ ^ G.keyOffset (g.cornerTurn s)) (G.τ s.over)
    by_cases h0 : (g.cornerTurn s).2 = 0
    · rw [keyOffset, if_pos (show (g.cornerTurn s).1 ∈ G.marked from h1.symm ▸ hm), h0,
        if_pos (Nat.zero_le _), Nat.cast_zero, zpow_zero, Equiv.Perm.one_apply, ← hτ]
      exact (g.lt_over _ _ (isLtSucc_of_cornerTurn ht hg h0).1).symm
    · rw [← h1, zpow_keyOffset (h1.symm ▸ hm)]
      exact (mate_cornerTurn ht h0).2.2.symm
  · exact if_neg (show (g.cornerTurn s).1 ∉ G.marked from h1.symm ▸ hm)

/-- A corner which does not degenerate is no backtrack. -/
theorem not_isBacktrack_strandItem (ht : g.IsTight) {s : g.Strands}
    (h0 : (g.cornerTurn s).2 ≠ 0) :
    ¬ G.IsBacktrack (g.strandItem s) (g.strandItem (g.subdivision.next s)) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨hc, -, hd⟩ := mate_cornerTurn ht h0
  have hd' : G.mateDart (g.cornerTurn s) = (g.cornerTurn s).1 := by
    rw [cornerTurn_fst, g.over_strandRev]
    exact hd.trans h₁
  change G.keyOffset (g.cornerTurn s) = 0 at h₂
  by_cases hm : (g.cornerTurn s).1 ∈ G.marked
  · rw [keyOffset, if_pos hm] at h₂
    have := hc.1
    have := hc.2
    have := keyBound_of_mem hm
    split_ifs at h₂ <;> omega
  · have hle := hc.le_valence_of_notMem hm
    have hlt := hc.2
    rw [keyBound_of_notMem hm] at hlt
    rw [show G.mateDart (g.cornerTurn s) = (G.σ ^ (g.cornerTurn s).2) (g.cornerTurn s).1 from
      mateDart_of_le hle] at hd'
    exact pow_ne_pow (a := (g.cornerTurn s).1) (i := 0) hc.1
      (by change _ < 0 + G.valence _; omega) (by simpa using hd'.symm)

/-- The strands themselves form a list of runs. -/
theorem isRunList_strands (ht : g.IsTight) (hg : g.IsLegal) {d e : G.Dart}
    (hconj : ∃ c, G.blowUp.PathEquiv (G.itemsWord ((g.cycleStrands d).map g.strandItem))
      (c ++ G.itemsWord ((G.cycleWord e).map G.boundaryItem) ++ G.blowUp.revWalk c)) :
    g.IsRunList d e ((g.cycleStrands d).map fun s =>
      ⟨s, G.keyOffset (g.cornerTurn s), []⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_map]
    simp [FoldRun.strands]
  · obtain ⟨l, hl⟩ := g.cycleStrands_eq_cons d
    have hc := g.chain_cycleStrands d
    rw [hl, Cycle.chain_coe_cons] at hc
    rw [hl, List.map_cons, Cycle.chain_coe_cons]
    have hm := List.isChain_map (R := g.Follows)
      (fun s : g.Strands => (⟨s, G.keyOffset (g.cornerTurn s), []⟩ : g.FoldRun))
      (l := g.first d :: (l ++ [g.first d]))
    rw [List.map_cons, List.map_append, List.map_singleton] at hm
    refine hm.2 (hc.imp fun s t hst => ?_)
    subst hst
    refine ⟨isItemPair_strandItem ht hg s, rfl, fun hf _ => ?_⟩
    obtain ⟨u, ⟨hu, hu0⟩, -⟩ := hf
    obtain rfl : u = s := List.mem_singleton.1 hu
    exact isLtSucc_of_cornerTurn ht hg hu0
  · intro a ha
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
    exact List.IsChain.singleton _
  · intro a ha _
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
    rfl
  · intro a ha h
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
    exact absurd rfl h
  · intro a ha hf
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨u, ⟨hu, hu0⟩, -⟩ := hf
    obtain rfl : u = s := List.mem_singleton.1 hu
    exact ⟨[], [], rfl, hu0, List.Forall₂.nil⟩
  · rw [List.map_map]
    exact hconj

variable {d e : G.Dart} {l : List g.FoldRun}

theorem IsRunList.ne_nil (h : g.IsRunList d e l) : l ≠ [] := by
  rintro rfl
  obtain ⟨m, hm⟩ := g.cycleStrands_eq_cons d
  have := h.perm.length_eq
  rw [hm] at this
  simp at this

theorem IsRunList.nodup (h : g.IsRunList d e l) : (l.flatMap FoldRun.strands).Nodup :=
  h.perm.nodup_iff.2 (g.nodup_cycleStrands d)

/-- Runs along a cycle may be read from any of them. -/
theorem IsRunList.of_isRotated (h : g.IsRunList d e l) {l' : List g.FoldRun} (hl : l ~r l') :
    g.IsRunList d e l' := by
  have hmem : ∀ a, a ∈ l' → a ∈ l := fun a ha => hl.perm.mem_iff.2 ha
  refine ⟨(hl.perm.symm.flatMap_right _).trans h.perm, ?_, fun a ha => h.isChain a (hmem a ha),
    fun a ha => h.offset_eq a (hmem a ha), fun a ha => h.exists_fold a (hmem a ha),
    fun a ha => h.isBlock a (hmem a ha), ?_⟩
  · rw [← Cycle.coe_eq_coe.2 hl]
    exact h.follows
  · obtain ⟨n, rfl⟩ := hl
    obtain ⟨c, hc⟩ := h.conj
    set A := G.itemsWord ((l.take (n % l.length)).map FoldRun.item)
    set B := G.itemsWord ((l.drop (n % l.length)).map FoldRun.item)
    refine ⟨G.blowUp.revWalk A ++ c, ?_⟩
    rw [List.rotate_eq_drop_append_take_mod, List.map_append, itemsWord_append]
    rw [← List.take_append_drop (n % l.length) l, List.map_append, itemsWord_append] at hc
    have h1 : G.blowUp.PathEquiv (B ++ A) (G.blowUp.revWalk A ++ (A ++ B) ++ A) := by
      have := (((pathEquiv_revWalk_self A).append (PathEquiv.refl (B ++ A))).symm)
      simpa [List.append_assoc] using this
    refine h1.trans ?_
    have := ((PathEquiv.refl (G.blowUp.revWalk A)).append hc).append (PathEquiv.refl A)
    simp only [revWalk_append, revWalk_revWalk, List.append_assoc] at this ⊢
    exact this

/-- If some successive elements of a cyclic list break a relation, the list can be turned so that
they come first. -/
theorem exists_isRotated_of_not_chain {α : Type*} {R : α → α → Prop} {l : List α}
    (h : ¬ Cycle.Chain R (l : Cycle α)) :
    (∃ x, l = [x] ∧ ¬ R x x) ∨ ∃ x y m, l ~r x :: y :: m ∧ ¬ R x y := by
  have key : ∀ L : List α, ¬ L.IsChain R →
      ∃ A x y B, L = A ++ x :: y :: B ∧ ¬ R x y := by
    intro L
    induction L with
    | nil => exact fun h => absurd List.IsChain.nil h
    | cons a L ih =>
      intro hL
      cases L with
      | nil => exact absurd (List.IsChain.singleton a) hL
      | cons b L =>
        by_cases hab : R a b
        · obtain ⟨A, x, y, B, he, hR⟩ := ih fun h' => hL (List.IsChain.cons_cons hab h')
          exact ⟨a :: A, x, y, B, by rw [he]; rfl, hR⟩
        · exact ⟨[], a, b, L, rfl, hab⟩
  cases l with
  | nil => exact absurd (Cycle.Chain.nil R) (by simp at h)
  | cons a t =>
    rw [Cycle.chain_coe_cons] at h
    obtain ⟨A, x, y, B, he, hR⟩ := key _ h
    rcases B.eq_nil_or_concat with rfl | ⟨B', b, rfl⟩
    · have he' : (a :: t) ++ [a] = (A ++ [x]) ++ [y] := by simpa using he
      obtain ⟨h1, h2⟩ := List.append_inj' he' rfl
      obtain rfl : a = y := List.singleton_injective h2
      cases A with
      | nil => exact Or.inl ⟨x, h1, by
          obtain ⟨rfl, -⟩ := List.cons.inj h1
          exact hR⟩
      | cons a' A =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj (show a :: t = a' :: (A ++ [x]) from h1)
        exact Or.inr ⟨x, a, A, List.isRotated_append (l := a :: A) (l' := [x]), hR⟩
    · have he' : (a :: t) ++ [a] = (A ++ x :: y :: B') ++ [b] := by simpa using he
      obtain ⟨h1, -⟩ := List.append_inj' he' rfl
      exact Or.inr ⟨x, y, B' ++ A, h1 ▸ List.isRotated_append (l := A) (l' := x :: y :: B'), hR⟩

/-- A backtrack leaves a run which has a degenerate corner. -/
theorem IsRunList.exists_fold_of_backtrack (ht : g.IsTight) (h : g.IsRunList d e l)
    {a b : g.FoldRun} (ha : a ∈ l) (hab : g.Follows a b) (hb : G.IsBacktrack a.item b.item) :
    ∃ s ∈ a.strands, (g.cornerTurn s).2 = 0 := by
  by_cases hat : a.tail = []
  · refine ⟨a.head, List.mem_cons_self, ?_⟩
    by_contra h0
    have hlast : a.last = a.head := by simp [FoldRun.last, FoldRun.strands, hat]
    refine not_isBacktrack_strandItem ht h0 ⟨?_, ?_⟩
    · show (g.subdivision.next a.head).over = G.τ a.head.over
      rw [← hlast, ← hab.2.1, hlast]
      exact hb.1
    · exact (h.offset_eq a ha hat).symm.trans hb.2
  · exact h.exists_fold a ha hat

/-- The items of a backtrack between two others cancel. -/
theorem pathEquiv_merge {p r s : g.FoldRun} (hpr : G.IsItemPair p.item r.item)
    (hrs : G.IsBacktrack r.item s.item) :
    G.blowUp.PathEquiv (G.itemsWord [p.item, r.item, s.item])
      (G.itemsWord [(p.head.over, p.offset + s.offset)]) := by
  obtain ⟨h₁, h₂⟩ := hrs
  change s.head.over = G.τ r.head.over at h₁
  change r.offset = 0 at h₂
  simp only [itemsWord_cons, itemsWord_nil, FoldRun.item, h₁, h₂, offsetArc_zero, G.τ_τ,
    List.append_nil, List.nil_append]
  refine PathEquiv.append (G := G.blowUp) (PathEquiv.refl [Sum.inl p.head.over]) ?_
  refine PathEquiv.trans ((PathEquiv.refl _).append ((pathEquiv_self_revWalk (G := G.blowUp)
    [Sum.inl r.head.over]).append
      (PathEquiv.refl (G.offsetArc r.head.over s.offset)))) ?_
  rw [List.nil_append]
  obtain ⟨hsv, hmk, hun⟩ := hpr
  change G.SameVertex (G.τ p.head.over) r.head.over at hsv
  by_cases hm : G.τ p.head.over ∈ G.marked
  · rw [show r.head.over = (G.σ ^ p.offset) (G.τ p.head.over) from hmk hm]
    exact offsetArc_add _ _ _
  · rw [offsetArc_of_notMem fun h' => hm (hsv.mem_marked.2 h'), List.append_nil]
    exact PathEquiv.of_eq ((offsetArc_of_notMem hm _).trans (offsetArc_of_notMem hm _).symm)

/-- **A backtrack is cancelled** by merging three runs. -/
theorem IsRunList.exists_shorter (ht : g.IsTight) (hg : g.IsLegal)
    (hall : ∀ a, ∃ r, (a, r) ∈ g.takenEnds) (hσ : ∀ a ∉ G.marked, G.σ a ≠ a)
    (h : g.IsRunList d e l)
    (hb : ¬ Cycle.Chain (fun a b => ¬ G.IsBacktrack a.item b.item) (l : Cycle g.FoldRun)) :
    ∃ l', g.IsRunList d e l' ∧ l'.length < l.length := by
  rcases exists_isRotated_of_not_chain hb with ⟨x, -, hx⟩ | ⟨r, s, m, hrot, hrs⟩
  · exact absurd (not_not.1 hx).1.symm (G.τ_ne x.head.over)
  rw [not_not] at hrs
  rcases m.eq_nil_or_concat with rfl | ⟨rest, p, rfl⟩
  · -- two items cannot cancel down to an arc
    obtain ⟨c, hc⟩ := (h.of_isRotated hrot).conj
    refine absurd ?_ (not_conj_offsetArc_boundary hσ e r.head.over s.offset c)
    refine PathEquiv.trans ?_ hc
    obtain ⟨h₁, h₂⟩ := hrs
    change s.head.over = G.τ r.head.over at h₁
    change r.offset = 0 at h₂
    simp only [List.map_cons, List.map_nil, itemsWord_cons, itemsWord_nil, FoldRun.item, h₁, h₂,
      offsetArc_zero, G.τ_τ, List.append_nil, List.nil_append]
    exact ((pathEquiv_self_revWalk (G := G.blowUp) [Sum.inl r.head.over]).append
      (PathEquiv.refl _)).symm
  have hrot' : l ~r p :: r :: s :: rest := by
    refine hrot.trans ?_
    rw [List.concat_eq_append]
    exact List.isRotated_append (l := r :: s :: rest) (l' := [p])
  have h' := h.of_isRotated hrot'
  have hc := h'.follows
  rw [Cycle.chain_coe_cons, List.cons_append, List.cons_append] at hc
  obtain ⟨hpr, hc⟩ := List.isChain_cons_cons.1 hc
  obtain ⟨hrs', hc⟩ := List.isChain_cons_cons.1 hc
  have hp : p ∈ p :: r :: s :: rest := List.mem_cons_self
  have hr : r ∈ p :: r :: s :: rest := by simp
  have hs : s ∈ p :: r :: s :: rest := by simp
  set p' : g.FoldRun := ⟨p.head, p.offset + s.offset, p.tail ++ r.strands ++ s.strands⟩ with hp'
  have hstr : p'.strands = p.strands ++ r.strands ++ s.strands := by simp [p', FoldRun.strands]
  have hlast : p'.last = s.last := by
    simp only [FoldRun.last, hstr]
    exact List.getLast_append_right _
  obtain ⟨u₀, hu₀, hu₀0⟩ := h'.exists_fold_of_backtrack ht hr hrs' hrs
  have hnd : (p.strands ++ r.strands ++ s.strands).Nodup := by
    have hn := h'.nodup
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, ← List.append_assoc,
      ← List.append_assoc] at hn
    exact hn.of_append_left
  -- one fold in the new run leaves the outer runs untouched
  have outer : p'.HasOneFold → ∀ q, q = p ∨ q = s →
      q.tail = [] ∧ (g.cornerTurn q.head).2 ≠ 0 := by
    intro hone q hq
    have hsub : ∀ u ∈ q.strands, (g.cornerTurn u).2 ≠ 0 := by
      intro u hu hu0
      have he : u = u₀ := hone.unique ⟨by rw [hstr]; rcases hq with rfl | rfl <;> simp [hu], hu0⟩
        ⟨by rw [hstr]; simp [hu₀], hu₀0⟩
      subst he
      have hd := List.nodup_append.1 hnd
      rcases hq with rfl | rfl
      · exact (List.nodup_append.1 hd.1).2.2 _ hu _ hu₀ rfl
      · exact hd.2.2 _ (List.mem_append_right _ hu₀) _ hu rfl
    refine ⟨by_contra fun hne => ?_, hsub _ List.mem_cons_self⟩
    obtain ⟨u, hu, hu0⟩ := h'.exists_fold q (by rcases hq with rfl | rfl <;> assumption) hne
    exact hsub u hu hu0
  have inner : p'.HasOneFold → r.HasOneFold := fun hone =>
    ⟨u₀, ⟨hu₀, hu₀0⟩, fun u hu => hone.unique ⟨by rw [hstr]; simp [hu.1], hu.2⟩
      ⟨by rw [hstr]; simp [hu₀], hu₀0⟩⟩
  -- the item after the merged run
  have follow : ∀ n, g.Follows s n → g.Follows p' n := by
    intro n hsn
    obtain ⟨hsv, hmk, hun⟩ := hpr.1
    obtain ⟨hsv', hmk', hun'⟩ := hsn.1
    change G.SameVertex (G.τ p.head.over) r.head.over at hsv
    have hτs : G.τ s.item.1 = r.head.over := by
      rw [show s.item.1 = G.τ r.head.over from hrs.1, G.τ_τ]
    rw [hτs] at hsv' hmk' hun'
    refine ⟨⟨hsv.trans hsv', fun hm => ?_, fun hm => ?_⟩, hlast ▸ hsn.2.1, fun hone hback => ?_⟩
    · show n.item.1 = (G.σ ^ (p.offset + s.offset)) (G.τ p.head.over)
      rw [hmk' (hsv.mem_marked.1 hm), add_comm, zpow_add, Equiv.Perm.mul_apply,
        show r.head.over = (G.σ ^ p.offset) (G.τ p.head.over) from hmk hm]
      rfl
    · show p.offset + s.offset = 0
      rw [show p.offset = 0 from hun hm,
        show s.offset = 0 from hun' fun h' => hm (hsv.mem_marked.2 h'), add_zero]
    obtain ⟨hpt, hp0⟩ := outer hone p (Or.inl rfl)
    obtain ⟨hst, hs0⟩ := outer hone s (Or.inr rfl)
    have hpl : p.last = p.head := by simp [FoldRun.last, FoldRun.strands, hpt]
    have hsl : s.last = s.head := by simp [FoldRun.last, FoldRun.strands, hst]
    obtain ⟨hb₁, hb₂⟩ := hback
    change n.head.over = G.τ p.head.over at hb₁
    change p.offset + s.offset = 0 at hb₂
    obtain ⟨hcp, -, hdp⟩ := mate_cornerTurn ht hp0
    obtain ⟨hcs, -, hds⟩ := mate_cornerTurn ht hs0
    have he : G.mate (g.cornerTurn p.head) = g.cornerTurn s.head := by
      refine eq_of_keyOffset_eq hcp.mate hcs ?_ ?_ ?_
      · rw [hdp, cornerTurn_fst, g.over_strandRev, ← hpl, ← hpr.2.1]
        show r.head.over = G.τ s.item.1
        exact hτs.symm
      · rw [show G.mateDart (G.mate (g.cornerTurn p.head)) = (g.cornerTurn p.head).1 from
          congrArg Prod.fst (mate_mate hcp), cornerTurn_fst, g.over_strandRev,
          show G.mateDart (g.cornerTurn s.head) = (g.subdivision.next s.head).over from hds,
          ← hsl, ← hsn.2.1]
        exact hb₁.symm
      · rw [keyOffset_mate hcp, ← h'.offset_eq p hp hpt, ← h'.offset_eq s hs hst]
        omega
    have := isLtSucc_step ht hg hall (hrs'.2.2 (inner hone) hrs)
      (r := p.head) (u := g.strandRev r.head) ?_ hs0 he hp0
    · rw [← hsl, ← hsn.2.1] at this
      exact this
    · show g.subdivision.next p.head = g.subdivision.τ (g.subdivision.τ r.head)
      rw [g.subdivision.τ_τ, ← hpl, ← hpr.2.1]
  refine ⟨p' :: rest, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine List.Perm.trans (List.Perm.of_eq ?_) h'.perm
    simp [hstr, List.append_assoc]
  · rw [Cycle.chain_coe_cons]
    obtain ⟨n, m', hn⟩ : ∃ n m', rest ++ [p] = n :: m' :=
      List.exists_cons_of_ne_nil (by simp)
    have hlastp : ∀ a, g.Follows a p → g.Follows a p' := fun a ha => ha
    rw [hn] at hc
    obtain ⟨hsn, hc'⟩ := List.isChain_cons_cons.1 hc
    cases rest with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj (show n :: m' = [p] from hn.symm)
      exact List.IsChain.cons_cons (hlastp _ (follow _ hsn)) (List.IsChain.singleton _)
    | cons c rest =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj (show c :: (rest ++ [p]) = n :: m' from hn)
      refine List.IsChain.cons_cons (follow _ hsn) ?_
      obtain ⟨h1, -, h3⟩ := List.isChain_append.1 (show ((c :: rest) ++ [p]).IsChain _ from hc')
      refine List.isChain_append.2 ⟨h1, List.IsChain.singleton _, fun a ha b hb' => ?_⟩
      obtain rfl : p' = b := by simpa using hb'
      exact hlastp a (h3 a ha p rfl)
  · intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [hstr]
      refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨h'.isChain p hp, h'.isChain r hr, ?_⟩,
        h'.isChain s hs, ?_⟩
      · intro x hx y hy
        rw [show y = r.head by simpa [FoldRun.strands] using hy.symm,
          show x = p.last from ?_]
        · exact hpr.2.1
        · rw [List.getLast?_eq_some_getLast (l := p.strands) (List.cons_ne_nil _ _)] at hx
          exact (Option.some.inj hx).symm
      · intro x hx y hy
        rw [show y = s.head by simpa [FoldRun.strands] using hy.symm,
          show x = r.last from ?_]
        · exact hrs'.2.1
        · rw [List.getLast?_append_of_ne_nil _ (show r.strands ≠ [] from List.cons_ne_nil _ _),
            List.getLast?_eq_some_getLast (l := r.strands) (List.cons_ne_nil _ _)] at hx
          exact (Option.some.inj hx).symm
    · exact h'.isChain a (by simp [ha])
  · intro a ha hat
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [p', FoldRun.strands] at hat
    · exact h'.offset_eq a (by simp [ha]) hat
  · intro a ha hat
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨u₀, by rw [hstr]; simp [hu₀], hu₀0⟩
    · exact h'.exists_fold a (by simp [ha]) hat
  · intro a ha hone
    rcases List.mem_cons.1 ha with rfl | ha
    · obtain ⟨hpt, -⟩ := outer hone p (Or.inl rfl)
      obtain ⟨hst, -⟩ := outer hone s (Or.inr rfl)
      obtain ⟨bk, fw, hrt, hk, hF⟩ := h'.isBlock r hr (inner hone)
      refine ⟨r.head :: bk, fw ++ [s.head], ?_, ?_, ?_⟩
      · simp [p', FoldRun.strands, hpt, hst, hrt]
      · rwa [List.getLast_cons (List.cons_ne_nil _ _)]
      · rw [List.reverse_cons]
        exact List.rel_append hF (List.Forall₂.cons (hrs'.2.2 (inner hone) hrs) List.Forall₂.nil)
    · exact h'.isBlock a (by simp [ha]) hone
  · obtain ⟨c, hc⟩ := h'.conj
    refine ⟨c, PathEquiv.trans ?_ hc⟩
    have e : (p :: r :: s :: rest).map FoldRun.item =
        [p.item, r.item, s.item] ++ rest.map FoldRun.item := rfl
    rw [e, itemsWord_append, List.map_cons,
      show p'.item :: rest.map FoldRun.item = [p'.item] ++ rest.map FoldRun.item from rfl,
      itemsWord_append]
    exact ((pathEquiv_merge hpr.1 hrs).symm).append (PathEquiv.refl _)
  · have := hrot'.perm.length_eq
    simp only [List.length_cons] at this ⊢
    omega

/-- **In the end the runs lie along a boundary cycle.** -/
theorem exists_runList_eq_boundary (ht : g.IsTight) (hg : g.IsLegal)
    (hall : ∀ a, ∃ r, (a, r) ∈ g.takenEnds) (hσ : ∀ a ∉ G.marked, G.σ a ≠ a)
    (hconj : ∃ c, G.blowUp.PathEquiv (G.itemsWord ((g.cycleStrands d).map g.strandItem))
      (c ++ G.itemsWord ((G.cycleWord e).map G.boundaryItem) ++ G.blowUp.revWalk c)) :
    ∃ l, g.IsRunList d e l ∧
      l.map FoldRun.item = (G.cycleWord e).map G.boundaryItem := by
  have hex : ∃ n l, g.IsRunList d e l ∧ l.length = n :=
    ⟨_, _, isRunList_strands ht hg hconj, rfl⟩
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec hex
  have hchain : Cycle.Chain (fun a b => ¬ G.IsBacktrack a.item b.item) (l : Cycle g.FoldRun) := by
    by_contra hb
    obtain ⟨l', hl', hlt⟩ := hl.exists_shorter ht hg hall hσ hb
    exact Nat.find_min hex (hlen ▸ hlt) ⟨l', hl', rfl⟩
  obtain ⟨c, hc⟩ := hl.conj
  have hci : (l.map FoldRun.item ++ (l.map FoldRun.item).take 1).IsChain
      (fun i j => G.IsItemPair i j ∧ ¬ G.IsBacktrack i j) := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl.ne_nil
    have h1 := hl.follows
    rw [Cycle.chain_coe_cons] at h1 hchain
    have h2 := (List.isChain_map FoldRun.item).2
      (h1.imp (S := fun a b : g.FoldRun => G.IsItemPair a.item b.item) fun _ _ h => h.1)
    have h3 := (List.isChain_map (R := fun i j => ¬ G.IsBacktrack i j) FoldRun.item).2 hchain
    rw [List.map_cons, List.map_append, List.map_singleton] at h2 h3
    simp only [List.map_cons, List.take_succ_cons, List.take_zero, List.cons_append]
    rw [List.isChain_iff_getElem] at h2 h3 ⊢
    exact fun i hi => ⟨h2 i hi, h3 i hi⟩
  obtain ⟨n, hn⟩ := exists_rotate_of_conj_boundary hσ (by simpa using hl.ne_nil) hci e hc
  have hrot : l.map FoldRun.item ~r (G.cycleWord e).map G.boundaryItem :=
    List.IsRotated.symm ⟨n, hn.symm⟩
  obtain ⟨k, hk⟩ := hrot
  exact ⟨l.rotate k, hl.of_isRotated ⟨k, rfl⟩, by rw [List.map_rotate, hk]⟩

end FatMap

end FatGraph

end Surface

end
