import Canon.WFoam.ChordSKTG
import Canon.Lemmas.WFoam.OrientRelation
import Canon.Lemmas.ChordDiagram.Functional

/-!
# Chord diagrams on a circle, cut open on the loop of a noose

A Gauss code on one circle gives the chord diagram on the noose that has its chords on the loop,
in the order of the word. The class of this diagram depends only on the chord diagram on the
circle: neither on the point at which the circle is cut nor on the names of the chords, and the
relations 4T of the circle go to relations of chord diagrams on the noose.

## Main results

* `WFoamB.LoopCode.exists_linearMap`: the linear map from the chord diagrams on a circle to the
  classes of chord diagrams on trivalent graphs that puts a code on the loop of the noose.
-/

namespace WFoamB.LoopCode

open Diagram SKTG ChordRel

/-! ### Words of marks on the loop -/

/-- The noose with the marks `ms` on its loop and `n` chords. -/
def loopDiag (ms : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 1 [false] 0 [(End.leg 0 0, [], End.tangle 0), (End.leg 0 1, ms, End.leg 0 2)] []
    (List.replicate n ())

/-- One strand with the marks `ms` and `n` chords. -/
def lineDiag (ms : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, ms, End.tangle 1)] [] (List.replicate n ())

/-- The carrier of a code: the loop of the noose when `b` holds, else a strand. -/
def carrier : Bool → List Mark → ℕ → Diagram Unit
  | true => loopDiag
  | false => lineDiag

/-- The marks of a word in which every letter occurs twice, its chords numbered by `ν`: the
first foot of a chord gets `Mark.over`, the second `Mark.under`. -/
def firstMarks (ν : ℕ → ℕ) (w : List ℕ) : List Mark :=
  w.zipIdx.map fun a => if w.idxOf a.1 = a.2 then Mark.over (ν a.1) else Mark.under (ν a.1)

/-- The chord of a mark, `0` for a wen. -/
def num (z : Mark) : ℕ := z.chord.getD 0

theorem num_over (k : ℕ) : num (Mark.over k) = k := rfl

theorem num_under (k : ℕ) : num (Mark.under k) = k := rfl

theorem num_flipMark (T : Finset ℕ) (z : Mark) : num (flipMark T z) = num z := by
  rcases z with (k | k) | _
  · change num (if k ∈ T then Mark.under k else Mark.over k) = k
    split_ifs <;> rfl
  · change num (if k ∈ T then Mark.over k else Mark.under k) = k
    split_ifs <;> rfl
  · rfl

theorem marks_carrier (β : Bool) (ms : List Mark) (n : ℕ) : (carrier β ms n).marks = ms := by
  cases β <;> simp [carrier, loopDiag, lineDiag, Diagram.marks, Diagram.words, Diagram.mk,
    Diagram.strands, Diagram.loops]

theorem mapMarks_carrier (β : Bool) (g : Mark → Mark) (ms : List Mark) (n : ℕ) :
    (carrier β ms n).mapMarks g = carrier β (ms.map g) n := by
  cases β <;> rfl

theorem bindMarks_carrier (β : Bool) (g : Mark → List Mark) (ms : List Mark) (n : ℕ) :
    (carrier β ms n).bindMarks g = carrier β (ms.flatMap g) n := by
  cases β <;> rfl

/-- A carrier whose marks are the passages of `n` chords, each once, gives a chord diagram. -/
theorem isChordDiagram_carrier (β : Bool) {ms : List Mark} {n : ℕ} (h : ms.Perm (allMarks n)) :
    IsChordDiagram (carrier β ms n) := by
  have hw : Mark.wen ∉ ms := fun hm => by
    obtain ⟨k, -, hk | hk⟩ := mem_allMarks (h.mem_iff.1 hm) <;> cases hk
  have he : (carrier β ms n).strandEnds.Perm (carrier β ms n).skeletonEnds ∧
      (carrier β ms n).caps = 0 ∧ ((carrier β ms n).ends = 1 ∨ (carrier β ms n).ends = 2) := by
    cases β
    · exact ⟨List.Perm.refl _, rfl, Or.inr rfl⟩
    · exact ⟨List.Perm.swap _ _ _, rfl, Or.inl rfl⟩
  refine ⟨⟨he.1, ?_⟩, he.2.1, ?_, he.2.2⟩
  · rw [marks_carrier, List.filter_eq_self.2 fun z hz => by
      simpa using fun e : z = Mark.wen => hw (e ▸ hz)]
    refine h.trans (List.Perm.of_eq ?_)
    rw [show (carrier β ms n).chords = List.replicate n () by cases β <;> rfl]
    rw [List.length_replicate]
    rfl
  · rw [marks_carrier]
    exact hw

/-- A word in which every letter occurs twice has twice as many letters as different ones. -/
theorem length_eq {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2) : w.length = 2 * w.dedup.length := by
  rw [← List.sum_map_count_dedup_eq_length w,
    List.map_congr_left (g := fun _ => 2) fun a ha => h a (List.mem_dedup.1 ha),
    List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]

/-- The marks of a code are the passages of its chords, each once. -/
theorem firstMarks_perm {w : List ℕ} (h : ∀ a ∈ w, w.count a = 2) :
    (firstMarks w.dedup.idxOf w).Perm (allMarks w.dedup.length) := by
  refine ((List.subperm_of_subset (nodup_allMarks _) ?_).perm_of_length_le ?_).symm
  · intro z hz
    obtain ⟨k, hk, hzk⟩ := mem_allMarks hz
    set a := w.dedup[k] with ha
    have hmem : a ∈ w := List.mem_dedup.1 (List.getElem_mem _)
    have hidx : w.dedup.idxOf a = k := (List.nodup_dedup w).idxOf_getElem k hk
    have hp : w.idxOf a < w.length := List.idxOf_lt_length_of_mem hmem
    rcases hzk with rfl | rfl
    · refine List.mem_map.2 ⟨(a, w.idxOf a), ?_, by rw [if_pos rfl]; exact congrArg Mark.over hidx⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hp]
    · have h2 : ∃ q, ∃ hq : q < w.length, q ≠ w.idxOf a ∧ w[q] = a := by
        by_contra hno
        push Not at hno
        have h1 : (w.eraseIdx (w.idxOf a)).count a = 0 := by
          rw [List.count_eq_zero]
          intro hm
          obtain ⟨q, hq, hne, e⟩ := List.mem_eraseIdx_iff_getElem.1 hm
          exact hno q hq hne e
        have := h a hmem
        rw [← List.erase_eq_eraseIdx_of_idxOf rfl, List.count_erase_self, this] at h1
        omega
      obtain ⟨q, hq, hne, e⟩ := h2
      refine List.mem_map.2 ⟨(a, q), ?_,
        by rw [if_neg (fun h => hne h.symm)]; exact congrArg Mark.under hidx⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem hq, e]
  · have e : (allMarks w.dedup.length).length = 2 * w.dedup.length := by
      induction w.dedup.length with
      | zero => rfl
      | succ m ih => rw [allMarks_succ, List.length_append, ih]; simp; omega
    rw [e, firstMarks, List.length_map, List.length_zipIdx, length_eq h]

/-- The first occurrence of an entry is not after it. -/
theorem idxOf_getElem_le {w : List ℕ} {p : ℕ} (hp : p < w.length) : w.idxOf w[p] ≤ p := by
  by_contra h
  exact absurd (List.not_of_lt_findIdx (not_le.1 h)) (by simp)

/-- Inserting at a place inside a list splits it there. -/
theorem insertIdx_eq {α : Type} (a : α) :
    ∀ (l : List α) (i : ℕ), i ≤ l.length → l.insertIdx i a = l.take i ++ a :: l.drop i
  | l, 0, _ => by simp
  | c :: l, i + 1, h => by
    rw [List.insertIdx_succ_cons, insertIdx_eq a l i (Nat.le_of_succ_le_succ h)]
    rfl

theorem num_firstMarks (ν : ℕ → ℕ) (w : List ℕ) : (firstMarks ν w).map num = w.map ν := by
  rw [firstMarks, List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 w, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

/-- A list of passages in which each chord goes over first is given by its chord numbers. -/
theorem eq_firstMarks {ms : List Mark} {n : ℕ} (h : ms.Perm (allMarks n))
    (hord : ∀ k < n, ms.idxOf (Mark.over k) < ms.idxOf (Mark.under k)) (w : List ℕ) (ν : ℕ → ℕ)
    (hν : Set.InjOn ν {a | a ∈ w}) (he : ms.map num = w.map ν) : ms = firstMarks ν w := by
  have hnd : ms.Nodup := h.nodup_iff.2 (nodup_allMarks n)
  have hlen : ms.length = w.length := by simpa using congrArg List.length he
  refine List.ext_getElem (by simp [firstMarks, hlen]) fun p hp hp' => ?_
  have hpw : p < w.length := hlen ▸ hp
  have hnum : ∀ q (hq : q < ms.length), num ms[q] = ν (w[q]'(hlen ▸ hq)) := fun q hq => by
    have := List.getElem_of_eq he (i := q) (by simpa using hq)
    simpa using this
  simp only [firstMarks, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  obtain ⟨k, hk, hz⟩ := mem_allMarks (h.mem_iff.1 (List.getElem_mem hp))
  have hkν : k = ν w[p] := by
    rw [← hnum p hp]
    rcases hz with hz | hz <;> rw [hz] <;> rfl
  have hwmem : w[p] ∈ w := List.getElem_mem hpw
  have hidx : w.idxOf w[p] ≤ p := idxOf_getElem_le hpw
  have hq : w.idxOf w[p] < ms.length := by omega
  have hqe : num ms[w.idxOf w[p]] = k := by
    rw [hnum _ hq, List.getElem_idxOf, hkν]
  rcases hz with hz | hz
  · rw [if_pos, ← hkν, hz]
    by_contra hne
    obtain ⟨k', hk', hz'⟩ := mem_allMarks (h.mem_iff.1 (List.getElem_mem hq))
    rcases hz' with hz' | hz' <;> rw [hz'] at hqe <;> change k' = k at hqe <;> subst hqe
    · exact hne ((hnd.getElem_inj_iff).1 (hz'.trans hz.symm))
    · have h1 := hord k' hk'
      rw [← hz', ← hz, hnd.idxOf_getElem, hnd.idxOf_getElem] at h1
      omega
  · have hne : w.idxOf w[p] ≠ p := by
      intro hpp
      have h1 := hord k hk
      rw [← hz, hnd.idxOf_getElem] at h1
      have hov : ms.idxOf (Mark.over k) < ms.length := by omega
      have e1 : ν (w[ms.idxOf (Mark.over k)]'(hlen ▸ hov)) = ν w[p] := by
        rw [← hnum _ hov, List.getElem_idxOf, ← hkν]
        rfl
      have e2 := hν (List.getElem_mem _) hwmem e1
      have h3 := idxOf_getElem_le (w := w) (hlen ▸ hov)
      rw [e2, hpp] at h3
      omega
    rw [if_neg hne, ← hkν, hz]

/-- The marks of a word do not change their form under renumbering. -/
theorem map_firstMarks (τ ν : ℕ → ℕ) (w : List ℕ) :
    (firstMarks ν w).map (Mark.map τ) = firstMarks (fun a => τ (ν a)) w := by
  rw [firstMarks, firstMarks, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

variable (K : Type*) [Field K] (β : Bool)

/-- The class of a word on the loop. -/
noncomputable def codeClass (w : List ℕ) : Classes K :=
  cls K (carrier β (firstMarks w.dedup.idxOf w) w.dedup.length)

theorem cls_flip {ms : List Mark} {n : ℕ} (h : ms.Perm (allMarks n)) (T : Finset ℕ) :
    (ms.map (flipMark T)).Perm (allMarks n) ∧
      cls K (carrier β (ms.map (flipMark T)) n) = cls K (carrier β ms n) := by
  have hperm : ∀ S : Finset ℕ, (ms.map (flipMark S)).Perm (allMarks n) := fun S => by
    refine (h.map _).trans ?_
    rw [allMarks, List.map_flatMap]
    refine List.Perm.flatMap_left _ fun k _ => ?_
    change List.Perm [flipMark S (Mark.over k), flipMark S (Mark.under k)] _
    by_cases hk : k ∈ S <;> simp only [flipMark, hk, if_true, if_false]
    · exact List.Perm.swap _ _ _
    · exact List.Perm.refl _
  refine ⟨hperm T, ?_⟩
  induction T using Finset.induction_on with
  | empty =>
    have e : ms.map (flipMark ∅) = ms := by
      refine (List.map_congr_left (g := id) fun z _ => ?_).trans (List.map_id ms)
      rcases z with (k | k) | _ <;> simp [flipMark] <;> rfl
    rw [e]
  | @insert c S hc ih =>
    rw [← ih]
    refine ((respects_cls K).rewrite _ _ trivial (isChordDiagram_carrier β (hperm S))
      (isChordDiagram_carrier β (hperm _)) (Or.inr (Or.inr ⟨c, ?_⟩))).symm
    rw [swapMarks, mapMarks_carrier, List.map_map]
    refine congrArg (carrier β · n) (List.map_congr_left fun z _ => ?_)
    have e := Orientation.flipMark_swap c S z
    rw [show Orientation.toggle c S = insert c S from if_neg hc] at e
    rw [e]
    rfl

/-- The class of the loop depends only on the word of the chord numbers, up to renaming. -/
theorem cls_eq_codeClass {ms : List Mark} {n : ℕ} (h : ms.Perm (allMarks n)) {w : List ℕ}
    (hw : ∀ a ∈ w, w.count a = 2) (ν : ℕ → ℕ) (hν : Set.InjOn ν {a | a ∈ w})
    (he : ms.map num = w.map ν) : cls K (carrier β ms n) = codeClass K β w := by
  classical
  set T := (Finset.range n).filter fun k => ms.idxOf (Mark.under k) < ms.idxOf (Mark.over k) with hT
  obtain ⟨hp, hc⟩ := cls_flip K β h T
  have hnd : ms.Nodup := h.nodup_iff.2 (nodup_allMarks n)
  have hinj := Orientation.flipMark_injective T
  have hidx : ∀ z ∈ ms, (ms.map (flipMark T)).idxOf (flipMark T z) = ms.idxOf z := fun z hz => by
    have hlt := List.idxOf_lt_length_of_mem hz
    have := (hnd.map hinj).idxOf_getElem (ms.idxOf z) (by simpa using hlt)
    simpa using this
  have hmem : ∀ k < n, Mark.over k ∈ ms ∧ Mark.under k ∈ ms := fun k hk =>
    ⟨h.mem_iff.2 (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_cons_self⟩),
      h.mem_iff.2 (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_cons_of_mem _
        List.mem_cons_self⟩)⟩
  have hord : ∀ k < n, (ms.map (flipMark T)).idxOf (Mark.over k) <
      (ms.map (flipMark T)).idxOf (Mark.under k) := fun k hk => by
    obtain ⟨ho, hu⟩ := hmem k hk
    have hne : ms.idxOf (Mark.over k) ≠ ms.idxOf (Mark.under k) := fun e =>
      SKTG.over_ne k k ((List.idxOf_inj ho).1 e)
    by_cases hk' : k ∈ T
    · have e1 : flipMark T (Mark.under k) = Mark.over k := if_pos hk'
      have e2 : flipMark T (Mark.over k) = Mark.under k := if_pos hk'
      have h1 := hidx _ hu
      have h2 := hidx _ ho
      rw [e1] at h1
      rw [e2] at h2
      rw [h1, h2]
      exact (Finset.mem_filter.1 hk').2
    · have e1 : flipMark T (Mark.over k) = Mark.over k := if_neg hk'
      have e2 : flipMark T (Mark.under k) = Mark.under k := if_neg hk'
      have h1 := hidx _ ho
      have h2 := hidx _ hu
      rw [e1] at h1
      rw [e2] at h2
      rw [h1, h2]
      simp only [hT, Finset.mem_filter, Finset.mem_range, hk, true_and, not_lt] at hk'
      omega
  have hnum : (ms.map (flipMark T)).map num = w.map ν := by
    rw [List.map_map, ← he]
    exact List.map_congr_left fun z _ => num_flipMark T z
  have hform := eq_firstMarks hp hord w ν hν hnum
  rw [← hc, hform]
  -- renumber
  have hn : n = w.dedup.length := by
    have hl : ms.length = w.length := by simpa using congrArg List.length he
    have hl' : ms.length = 2 * n := by
      rw [h.length_eq, allMarks, List.length_flatMap]
      simp [List.sum_replicate, mul_comm]
    have := length_eq hw
    omega
  subst hn
  set τ : ℕ → ℕ := fun k => w.dedup.idxOf ((w.dedup.find? fun a => ν a == k).getD 0) with hτ
  have hτν : ∀ a ∈ w, τ (ν a) = w.dedup.idxOf a := fun a ha => by
    simp only [hτ]
    rcases hb : w.dedup.find? (fun b => ν b == ν a) with _ | b
    · simpa using List.find?_eq_none.1 hb a (List.mem_dedup.2 ha)
    · rw [Option.getD_some, hν (List.mem_dedup.1 (List.mem_of_find?_eq_some hb)) ha
        (by simpa using List.find?_some hb)]
  have e : (firstMarks ν w).map (Mark.map τ) = firstMarks w.dedup.idxOf w := by
    rw [map_firstMarks, firstMarks, firstMarks]
    refine List.map_congr_left fun a ha => ?_
    have hmem : a.1 ∈ w := List.fst_mem_of_mem_zipIdx ha
    rw [hτν a.1 hmem]
  refine (respects_cls K).rewrite _ _ trivial (isChordDiagram_carrier β (hform ▸ hp))
    (isChordDiagram_carrier β (firstMarks_perm hw)) (Or.inr (Or.inl ⟨τ, ?_⟩))
  rw [mapMarks_carrier, e]

/-- Renaming the letters of a code keeps the class. -/
theorem codeClass_map {w : List ℕ} (hw : ∀ a ∈ w, w.count a = 2) {f : ℕ → ℕ}
    (hf : Set.InjOn f {a | a ∈ w}) (hw' : ∀ a ∈ w.map f, (w.map f).count a = 2) :
    codeClass K β (w.map f) = codeClass K β w := by
  refine cls_eq_codeClass K β (firstMarks_perm hw') hw (fun a => (w.map f).dedup.idxOf (f a))
    (fun a ha b hb e => hf ha hb ?_) ?_
  · exact (List.idxOf_inj (List.mem_dedup.2 (List.mem_map_of_mem ha))).1 e
  · rw [num_firstMarks, List.map_map]
    rfl

/-- The four codes of a four-term combination give a relation on the loop. -/
theorem codeClass_fourTerm {v : List ℕ} {a b i j : ℕ}
    (hcode : ∀ p ≤ v.length, ∀ c ∈ v.insertIdx p b, (v.insertIdx p b).count c = 2)
    (hi : v[i]? = some a) (hj : v[j]? = some a) (hij : i ≠ j) :
    codeClass K β (v.insertIdx i b) - codeClass K β (v.insertIdx (i + 1) b) +
      codeClass K β (v.insertIdx j b) - codeClass K β (v.insertIdx (j + 1) b) = 0 := by
  obtain ⟨hil, hia⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hjl, hja⟩ := List.getElem?_eq_some_iff.1 hj
  set x := v.insertIdx i b with hx
  set ν : ℕ → ℕ := x.dedup.idxOf with hν
  set n := x.dedup.length with hn
  have hperm : x.Perm (b :: v) := List.perm_insertIdx b v hil.le
  have hbmem : b ∈ x := hperm.mem_iff.2 List.mem_cons_self
  have hinj : Set.InjOn ν {c | c ∈ x} := fun c hc d hd e =>
    (List.idxOf_inj (List.mem_dedup.2 hc)).1 e
  have hba : b ≠ a := by
    intro e
    subst e
    have h2 : v.count b = 1 := by
      have := hcode i hil.le b hbmem
      rw [hperm.count_eq, List.count_cons_self] at this
      omega
    have h3 : 2 ≤ v.count b :=
      List.duplicate_iff_two_le_count.1 (List.duplicate_iff_exists_distinct_get.2
        (hij.lt_or_gt.elim (fun h => ⟨⟨i, hil⟩, ⟨j, hjl⟩, h, hia.symm, hja.symm⟩)
          fun h => ⟨⟨j, hjl⟩, ⟨i, hil⟩, h, hja.symm, hia.symm⟩))
    omega
  have hwf := hcode i hil.le
  -- the base diagram: the moving foot of `b` is the under passage
  set B := ν b with hB
  set A := ν a with hA
  have hamem : a ∈ x := hperm.mem_iff.2 (List.mem_cons_of_mem _ (hia ▸ List.getElem_mem hil))
  have hAB : A ≠ B := fun e => hba (hinj hamem hbmem e).symm
  have hF : (firstMarks ν x).Perm (allMarks n) := firstMarks_perm hwf
  have hxi : i < x.length := by rw [hperm.length_eq, List.length_cons]; omega
  have hFi : i < (firstMarks ν x).length := by simpa [firstMarks] using hxi
  set T : Finset ℕ := if (firstMarks ν x)[i] = Mark.over B then {B} else ∅ with hT
  obtain ⟨hp, -⟩ := cls_flip K β hF T
  set ms := (firstMarks ν x).map (flipMark T) with hms
  have hmsi : i < ms.length := by simpa [hms] using hFi
  have hnums : ms.map num = x.map ν := by
    rw [hms, List.map_map, ← num_firstMarks ν x]
    exact List.map_congr_left fun z _ => num_flipMark T z
  have hget : ms[i] = Mark.under B := by
    have hnumi : num (firstMarks ν x)[i] = B := by
      have := List.getElem_of_eq (num_firstMarks ν x) (i := i) (by simpa using hFi)
      simpa [hx, hB] using this
    obtain ⟨k, hk, hz⟩ := mem_allMarks (hF.mem_iff.1 (List.getElem_mem hFi))
    rcases hz with hz | hz <;> rw [hz] at hnumi <;> change k = B at hnumi <;> subst hnumi <;>
      simp [hms, hT, hz, flipMark, (SKTG.over_ne _ _).symm]
  set M := ms.eraseIdx i with hM
  have hMx : ms = M.insertIdx i (Mark.under B) := by
    rw [hM, ← hget, List.insertIdx_eraseIdx_getElem hmsi]
  have hMlen : M.length = v.length := by
    have := congrArg List.length hnums
    simp only [List.length_map] at this
    rw [hM, List.length_eraseIdx_of_lt hmsi, this, hperm.length_eq]
    rfl
  have hMperm : ms.Perm (Mark.under B :: M) :=
    hMx ▸ List.perm_insertIdx _ _ (hMlen ▸ hil.le)
  have hnd : (Mark.under B :: M).Nodup :=
    hMperm.nodup_iff.1 (hp.nodup_iff.2 (nodup_allMarks n))
  obtain ⟨hBM, hMnd⟩ := List.nodup_cons.1 hnd
  have hnumM : M.map num = v.map ν := by
    rw [hM, ← List.eraseIdx_map, hnums, hx, List.map_insertIdx, List.eraseIdx_insertIdx_self]
  have hterm : ∀ q ≤ v.length,
      cls K (carrier β (M.insertIdx q (Mark.under B)) n) = codeClass K β (v.insertIdx q b) := by
    intro q hq
    have hpq : (M.insertIdx q (Mark.under B)).Perm (allMarks n) :=
      ((List.perm_insertIdx _ _ (hMlen ▸ hq)).trans hMperm.symm).trans hp
    refine cls_eq_codeClass K β hpq (hcode q hq) ν (fun c hc d hd e => hinj ?_ ?_ e) ?_
    · exact hperm.mem_iff.2 ((List.perm_insertIdx b v hq).mem_iff.1 hc)
    · exact hperm.mem_iff.2 ((List.perm_insertIdx b v hq).mem_iff.1 hd)
    · rw [List.map_insertIdx, List.map_insertIdx, hnumM, num_under]
  have hiM : i < M.length := hMlen ▸ hil
  have hjM : j < M.length := hMlen ▸ hjl
  -- moving the foot next to a foot of `a`
  have hre : ∀ (q : ℕ) (hq : q < M.length) (t : Bool),
      ArrowRel.reattach (carrier β ms n) (Mark.under B) M[q] t =
        carrier β (M.insertIdx (if t then q else q + 1) (Mark.under B)) n := by
    intro q hq t
    rw [ArrowRel.reattach, bindMarks_carrier, hMx]
    refine congrArg (carrier β · n) ?_
    have hne : M[q] ≠ Mark.under B := fun e => hBM (e ▸ List.getElem_mem hq)
    have hid : ∀ l : List Mark, (∀ z ∈ l, z ≠ M[q] ∧ z ≠ Mark.under B) →
        (l.flatMap fun e => if e = Mark.under B then []
          else if e = M[q] then (if t then [Mark.under B, M[q]] else [M[q], Mark.under B])
          else [e]) = l := fun l hl => by
      induction l with
      | nil => rfl
      | cons c r ih =>
        obtain ⟨h1, h2⟩ := hl c List.mem_cons_self
        rw [List.flatMap_cons, if_neg h2, if_neg h1,
          ih fun z hz => hl z (List.mem_cons_of_mem _ hz)]
        rfl
    have hdec : M = M.take q ++ M[q] :: M.drop (q + 1) := by simp
    have hdrop : ∀ (g : Mark → List Mark), g (Mark.under B) = [] →
        (M.insertIdx i (Mark.under B)).flatMap g = M.flatMap g := fun g hg => by
      rw [insertIdx_eq _ _ _ hiM.le, List.flatMap_append, List.flatMap_cons, hg, List.nil_append,
        ← List.flatMap_append, List.take_append_drop]
    rw [hdrop _ (if_pos rfl)]
    have hspl : ∀ (l r : List Mark) (z : Mark), M = l ++ z :: r → z = M[q] → l.length = q →
        M.flatMap (fun e => if e = Mark.under B then []
          else if e = M[q] then (if t then [Mark.under B, M[q]] else [M[q], Mark.under B])
          else [e]) = M.insertIdx (if t then q else q + 1) (Mark.under B) := by
      intro l r z hM' hz hl
      have hzs' : ∀ y ∈ l ++ r, y ≠ M[q] ∧ y ≠ Mark.under B := fun y hy => by
        have hnd' : (l ++ z :: r).Nodup := hM' ▸ hMnd
        have hsub : y ∈ M := by
          rw [hM']
          rcases List.mem_append.1 hy with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
        refine ⟨fun e => ?_, fun e => hBM (e ▸ hsub)⟩
        rw [List.nodup_middle, List.nodup_cons] at hnd'
        exact hnd'.1 (hz ▸ e ▸ hy)
      have hle : (if t then q else q + 1) ≤ M.length := by cases t <;> simp <;> omega
      rw [insertIdx_eq _ _ _ hle]
      generalize M[q] = y at hz hzs' hid hne ⊢
      subst hz
      rw [hM', ← hl]
      rw [List.flatMap_append, List.flatMap_cons,
        hid _ fun w hw => hzs' w (List.mem_append_left _ hw),
        hid _ fun w hw => hzs' w (List.mem_append_right _ hw), if_neg hne, if_pos rfl]
      cases t
      · simp [List.take_append, List.drop_append, List.take_of_length_le, List.drop_of_length_le]
      · simp
    exact hspl _ _ _ hdec rfl (List.length_take_of_le hq.le)
  have hMnum : ∀ (q : ℕ) (hq : q < M.length), v[q]'(hMlen ▸ hq) = a →
      M[q] = Mark.over A ∨ M[q] = Mark.under A := by
    intro q hq e
    have h1 : num M[q] = A := by
      have := List.getElem_of_eq hnumM (i := q) (by simpa using hq)
      simpa [e, hA] using this
    obtain ⟨k, -, hz⟩ := mem_allMarks
      (hp.mem_iff.1 (hMperm.mem_iff.2 (List.mem_cons_of_mem _ (List.getElem_mem hq))))
    rcases hz with hz | hz <;> rw [hz] at h1 <;> change k = A at h1 <;> subst h1
    · exact Or.inl hz
    · exact Or.inr hz
  have hchord := isChordDiagram_carrier β hp
  have hlt : ∀ c ∈ x, ν c < (carrier β ms n).chords.length := fun c hc => by
    rw [show (carrier β ms n).chords = List.replicate n () by cases β <;> rfl]
    rw [List.length_replicate]
    exact List.idxOf_lt_length_of_mem (List.mem_dedup.2 hc)
  have h4 := (respects_cls K).fourT (carrier β ms n) B A trivial hchord (hlt b hbmem) (hlt a hamem)
    hAB.symm
  simp only [ArrowRel.fourTTerms, evalTerms_cons, evalTerms_nil, Int.cast_one, Int.cast_neg,
    one_smul, neg_smul, add_zero] at h4
  have key : ∀ (q : ℕ) (hq : q < M.length) (z : Mark), M[q] = z →
      cls K (ArrowRel.reattach (carrier β ms n) (Mark.under B) z true) =
          codeClass K β (v.insertIdx q b) ∧
        cls K (ArrowRel.reattach (carrier β ms n) (Mark.under B) z false) =
          codeClass K β (v.insertIdx (q + 1) b) := by
    intro q hq z hz
    subst hz
    rw [hre q hq true, hre q hq false]
    exact ⟨hterm q (hMlen ▸ hq.le), hterm (q + 1) (hMlen ▸ hq)⟩
  rcases hMnum i hiM hia with hi' | hi' <;> rcases hMnum j hjM hja with hj' | hj'
  · exact absurd ((hMnd.getElem_inj_iff).1 (hi'.trans hj'.symm)) hij
  · rw [(key i hiM _ hi').1, (key i hiM _ hi').2, (key j hjM _ hj').1, (key j hjM _ hj').2] at h4
    rw [← h4]
    abel
  · rw [(key i hiM _ hi').1, (key i hiM _ hi').2, (key j hjM _ hj').1, (key j hjM _ hj').2] at h4
    rw [← h4]
    abel
  · exact absurd ((hMnd.getElem_inj_iff).1 (hi'.trans hj'.symm)) hij

/-- The places of a letter are as many as its occurrences. -/
theorem card_filter_getD (v : List ℕ) (a : ℕ) :
    ((Finset.range v.length).filter fun j => v.getD j 0 = a).card = v.count a := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton l c ih =>
    have hl : (Finset.range l.length).filter (fun j => (l ++ [c]).getD j 0 = a) =
        (Finset.range l.length).filter fun j => l.getD j 0 = a :=
      Finset.filter_congr fun j hj => by
        rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hj)]
    have hlast : (l ++ [c]).getD l.length 0 = c := by
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rfl
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
      List.count_append, ← ih, hlast, hl]
    by_cases hc : c = a
    · rw [if_pos hc, Finset.card_insert_of_notMem fun h =>
        Finset.notMem_range_self (Finset.mem_filter.1 h).1, hc]
      simp
    · rw [if_neg hc]
      simp [hc]

/-- A code in which the letter `b` is inserted at the start and at the end have one class: move
the foot along the word one step at a time; the steps across the two feet of another chord
cancel by 4T, and the step across the other foot of `b` changes nothing. -/
theorem codeClass_insert_ends {v : List ℕ} {b : ℕ}
    (hcode : ∀ p ≤ v.length, ∀ c ∈ v.insertIdx p b, (v.insertIdx p b).count c = 2) :
    codeClass K β (v.insertIdx 0 b) = codeClass K β (v.insertIdx v.length b) := by
  classical
  set F : ℕ → Classes K := fun j => codeClass K β (v.insertIdx j b) with hF
  rw [← sub_eq_zero]
  show F 0 - F v.length = 0
  rw [← Finset.sum_range_sub' F v.length, ← Finset.sum_fiberwise_of_maps_to
    (g := fun j => v.getD j 0) (t := v.toFinset)
    (fun j hj => List.mem_toFinset.2 (by
      rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hj)]
      exact List.getElem_mem _))]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hav : a ∈ v := List.mem_toFinset.1 ha
  have hget : ∀ p, p ∈ (Finset.range v.length).filter (fun j => v.getD j 0 = a) ↔
      v[p]? = some a := fun p => by
    rw [Finset.mem_filter, Finset.mem_range, List.getElem?_eq_some_iff]
    exact ⟨fun ⟨h, e⟩ => ⟨h, by rwa [List.getD_eq_getElem _ _ h] at e⟩,
      fun ⟨h, e⟩ => ⟨h, by rwa [List.getD_eq_getElem _ _ h]⟩⟩
  have hcard := card_filter_getD v a
  have h0 := hcode 0 (Nat.zero_le _)
  rw [List.insertIdx_zero] at h0
  by_cases hab : a = b
  · subst hab
    have h1 : v.count a = 1 := by
      have := h0 a List.mem_cons_self
      rw [List.count_cons_self] at this
      omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (hcard.trans h1)
    rw [hp, Finset.sum_singleton]
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1
      ((hget p).1 (hp ▸ Finset.mem_singleton_self p))
    have hins : v.insertIdx p a = v.insertIdx (p + 1) a := by
      rw [insertIdx_eq _ _ _ hl.le, insertIdx_eq _ _ _ hl, List.take_succ_eq_append_getElem hl,
        List.drop_eq_getElem_cons hl, e]
      simp
    simp only [hF, hins, sub_self]
  · have h2 : v.count a = 2 := by
      have := h0 a (List.mem_cons_of_mem _ hav)
      rwa [List.count_cons_of_ne (Ne.symm hab)] at this
    obtain ⟨p, q, hpq, hfib⟩ := Finset.card_eq_two.1 (hcard.trans h2)
    rw [hfib, Finset.sum_pair hpq]
    have hp := (hget p).1 (hfib ▸ Finset.mem_insert_self _ _)
    have hq := (hget q).1 (hfib ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [← codeClass_fourTerm K β hcode hp hq hpq]
    simp only [hF]
    abel

/-- Moving the first letter of a code to its end keeps the class. -/
theorem codeClass_rotate {w : List ℕ} (hw : ∀ a ∈ w, w.count a = 2) (r : ℕ) :
    codeClass K β (w.rotate r) = codeClass K β w := by
  induction r with
  | zero => rw [List.rotate_zero]
  | succ r ih =>
    rw [← ih, ← List.rotate_rotate]
    have hperm := List.rotate_perm w r
    have hu : ∀ a ∈ w.rotate r, (w.rotate r).count a = 2 := fun a ha => by
      rw [hperm.count_eq]
      exact hw a (hperm.mem_iff.1 ha)
    generalize w.rotate r = u at hu ⊢
    rcases u with _ | ⟨b, t⟩
    · rfl
    · rw [List.rotate_cons_succ, List.rotate_zero, ← List.insertIdx_length_self,
        ← codeClass_insert_ends K β fun p hp c hc => ?_, List.insertIdx_zero]
      have hperm' : (t.insertIdx p b).Perm (b :: t) := List.perm_insertIdx b t hp
      rw [hperm'.count_eq]
      exact hu c (hperm'.mem_iff.1 hc)

/-- **Cutting a circle open** is well defined on chord diagrams modulo 4T: one linear map gives
the class of every code on the carrier. -/
theorem exists_linearMap_carrier :
    ∃ L : ChordDiagram.Space K 1 →ₗ[K] Classes K,
      ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w),
        L (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w h)) = codeClass K β (w 0) := by
  have hcount : ∀ {w : Fin 1 → List ℕ}, ChordDiagram.IsCode w →
      ∀ a ∈ w 0, (w 0).count a = 2 := fun {w} h a ha => by
    have := h 0 a ha
    rwa [Fin.sum_univ_one] at this
  let F : (Fin 1 → List ℕ) → Classes K := fun w => codeClass K β (w 0)
  have hlift : ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w),
      ChordDiagram.OnCircles.lift F (ChordDiagram.OnCircles.mk w h) = F w := by
    intro w h
    refine ChordDiagram.OnCircles.lift_mk F (fun w r hw => codeClass_rotate K β (hcount hw) (r 0))
      (fun w f hw hf => ?_) h
    have hinj : Set.InjOn f {a | a ∈ w 0} := fun p hp q hq e =>
      hf p (ChordDiagram.mem_flat.2 ⟨0, hp⟩) q (ChordDiagram.mem_flat.2 ⟨0, hq⟩) e
    refine codeClass_map K β (hcount hw) hinj fun a ha => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    rw [← hcount hw p hp, List.count, List.count, List.countP_map]
    refine List.countP_congr fun q hq => ?_
    simp only [Function.comp_apply, beq_iff_eq]
    exact ⟨fun e => hinj hq hp e, fun e => e ▸ rfl⟩
  suffices h4 : _ by
    obtain ⟨L, hL⟩ := ChordDiagram.Space.exists_linearMap_of_diagram K
      (ChordDiagram.OnCircles.lift F) h4
    exact ⟨L, fun w h => (hL _).trans (hlift w h)⟩
  intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
  obtain rfl : c₁ = 0 := Subsingleton.elim _ _
  obtain rfl : c₂ = 0 := Subsingleton.elim _ _
  have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.1 ha₁).1
  have hmiss : ChordDiagram.IsCodeMissing w b :=
    ChordDiagram.IsCodeMissing.of_isCode_insertAt hi₁.le h₁
  have hins : ∀ p, ChordDiagram.insertAt w 0 p b 0 = (w 0).insertIdx p b := fun p =>
    Function.update_self ..
  simp only [hlift, F, hins]
  refine codeClass_fourTerm K β (fun p hp => ?_) ha₁ ha₂ fun e => hne (by rw [e])
  exact hins p ▸ hcount (hmiss.isCode_insertAt 0 hp)

/-- A loop whose marks are the passages of `n` chords, each once, gives a chord diagram. -/
theorem isChordDiagram_loopDiag {ms : List Mark} {n : ℕ} (h : ms.Perm (allMarks n)) :
    IsChordDiagram (loopDiag ms n) :=
  isChordDiagram_carrier true h

/-- **Cutting a circle open on the loop of the noose** is well defined on chord diagrams modulo
4T: one linear map gives the class of every code on the loop. -/
theorem exists_linearMap :
    ∃ L : ChordDiagram.Space K 1 →ₗ[K] Classes K,
      ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w),
        L (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w h)) = codeClass K true (w 0) :=
  exists_linearMap_carrier K true

end WFoamB.LoopCode
