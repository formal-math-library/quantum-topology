/-
The matching of a non-elliptic B2 web.
-/
import Canon.Lemmas.Skein.Spider.B2.NormalForm
import Canon.Lemmas.Skein.Spider.B2.PairExchange
import Canon.Lemmas.Skein.Spider.B2.Tableau
import Canon.Lemmas.Skein.Spider.B2.Thicken

/-!
# Classification of non-elliptic webs

A non-elliptic web from the empty word has a normal form whose merges show no elliptic picture.
Crossing the chords at its merges and doubling its double chords gives a matching of the points
of its word, which determines the web; so these webs inject into weight paths.

* `Skein.B2.Built.clean`: merges of a non-elliptic normal form show no picture.
* `Skein.B2.eq_of_thicken_eq`: the matching determines the normal form.
* `Skein.B2.exists_code_nonElliptic`: the injection into paths.
-/

namespace Skein.B2

open PlanarWebSignature Strand

/-- The first letter under an end. -/
def start (ls : List Letter) (k : ℕ) : ℕ :=
  (split (ls.take k)).length

/-- The first letters under the merged ends. -/
def IsPair (ls : List Letter) (p : ℕ) : Prop :=
  ∃ k, ls[k]? = some Letter.pair ∧ start ls k = p

variable {ls ls' : List Letter} {f f' : ℕ → ℕ} {l : Slices} {k k' i p : ℕ} {e : Letter}

/-- The points under the ends are the points of their word. -/
theorem points_split : ∀ ls : List Letter, points (split ls) = points (colours ls)
  | [] => rfl
  | e :: ls => by
    rw [split, points_append, points_split ls]
    cases e <;> simp [colours, points, Letter.word, Letter.colour, width]

/-- The offsets under the ends are the offsets of their word. -/
theorem offset_start (ls : List Letter) (k : ℕ) :
    offset (split ls) (start ls k) = offset (colours ls) k := by
  conv_lhs => rw [← List.take_append_drop k ls, split_append]
  rw [offset, start, List.take_append_drop, List.take_left, points_split, offset, colours, colours,
    List.map_take]

/-- The next first letter. -/
theorem start_succ (h : ls[k]? = some e) : start ls (k + 1) = start ls k + e.word.length := by
  simp [start, List.take_add_one, h, split]

/-- First letters increase. -/
theorem start_mono (ls : List Letter) (h : k ≤ k') : start ls k ≤ start ls k' := by
  induction h with
  | refl => exact le_rfl
  | @step j _ ih =>
    refine ih.trans ?_
    simp [start, List.take_add_one]

/-- The letters under an end precede those under the next ends. -/
theorem start_add_le (h : ls[k]? = some e) (hk : k < k') :
    start ls k + e.word.length ≤ start ls k' :=
  start_succ h ▸ start_mono ls hk

/-- The letters under an end. -/
theorem getElem?_split (h : ls[k]? = some e) (hi : i < e.word.length) :
    (split ls)[start ls k + i]? = e.word[i]? := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  conv_lhs => enter [1]; rw [← List.take_append_drop k ls, List.drop_eq_getElem_cons hk,
    split_append, split]
  rw [start, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

/-- Every letter lies under an end. -/
theorem exists_start : ∀ {ls : List Letter} {i : ℕ}, i < (split ls).length →
    ∃ k e, ls[k]? = some e ∧ start ls k ≤ i ∧ i < start ls k + e.word.length
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | e :: ls, i, h => by
    by_cases hi : i < e.word.length
    · exact ⟨0, e, rfl, by simp [start, split], by simpa [start, split] using hi⟩
    · simp only [split, List.length_append] at h
      obtain ⟨k, e', hk, h₁, h₂⟩ := exists_start (ls := ls) (i := i - e.word.length) (by omega)
      simp only [start] at h₁ h₂
      exact ⟨k + 1, e', hk, by simp [start, split]; omega, by simp [start, split]; omega⟩

/-- A double letter is a bare end. -/
theorem exists_bare (hi : (split ls)[i]? = some double) :
    ∃ k, ls[k]? = some Letter.bare ∧ start ls k = i := by
  obtain ⟨k, e, hk, h₁, h₂⟩ := exists_start (List.getElem?_eq_some_iff.1 hi).1
  have he := getElem?_split hk (i := i - start ls k) (by omega)
  rw [show start ls k + (i - start ls k) = i by omega, hi] at he
  cases e with
  | bare => simp only [Letter.word, List.length_singleton] at h₂; exact ⟨k, hk, by omega⟩
  | single =>
    rcases hj : i - start ls k with _ | j <;> simp [hj, Letter.word] at he
  | pair =>
    rcases hj : i - start ls k with _ | _ | j <;> simp [hj, Letter.word] at he

/-- The letters under a merge are single. -/
theorem IsPair.singlesAt (h : IsPair ls p) : SinglesAt (split ls) p := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨by simpa [Letter.word] using getElem?_split hk (i := 0) (by decide),
    by simpa [Letter.word] using getElem?_split hk (i := 1) (by decide)⟩

/-- Merges do not overlap. -/
theorem IsPair.not_succ (h : IsPair ls p) : ¬ IsPair ls (p + 1) := by
  obtain ⟨k, hk, rfl⟩ := h
  rintro ⟨k', hk', he⟩
  rcases Nat.lt_trichotomy k k' with hl | rfl | hl
  · have := start_add_le hk hl
    simp only [Letter.word, List.length_cons, List.length_nil] at this
    omega
  · omega
  · have := start_add_le hk' hl
    simp only [Letter.word, List.length_cons, List.length_nil] at this
    omega

/-- A picture under the merge at `p` and the other merges is a picture of the normal form. -/
theorem isRed_of_isPair (hl : run [] l = some (split ls)) (hp : IsPair ls p)
    (h : ∀ ls', (∀ q, IsPair ls q → q + 2 ≤ p → IsPair ls' q) →
      run [] (l ++ mergeOp p) = some (split ls') → IsRed [] (l ++ mergeOp p ++ mergeAll ls')) :
    IsRed [] (l ++ mergeAll ls) := by
  obtain ⟨k, hk, rfl⟩ := hp
  obtain ⟨a, c, rfl, rfl⟩ : ∃ a c, ls = a ++ [Letter.pair] ++ c ∧ a.length = k := by
    obtain ⟨hk', e⟩ := List.getElem?_eq_some_iff.1 hk
    exact ⟨ls.take k, ls.drop (k + 1), by simp [← e], by simp; omega⟩
  have hs : start (a ++ [Letter.pair] ++ c) a.length = (split a).length := by simp [start]
  rw [hs] at h
  have hm : run (S := extendedSignature) (split (a ++ [Letter.pair] ++ c))
      (mergeOp (split a).length) = some (split (a ++ [Letter.bare] ++ c)) := by
    simpa [split, Letter.word, shift_joinOp] using runs_shift runs_mergeOp (split a) (split c)
  refine IsRed.of_iso (h (a ++ [Letter.bare] ++ c) (fun q hq hqp => ?_) ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := hq
    have hja : j < a.length := by
      by_contra hn
      have := start_mono (a ++ [Letter.pair] ++ c) (not_lt.1 hn)
      omega
    refine ⟨j, ?_, ?_⟩
    · rw [List.append_assoc, List.getElem?_append_left hja] at hj ⊢
      exact hj
    · simp only [start, List.append_assoc, List.take_append_of_le_length hja.le]
  · rw [runs_append (S := extendedSignature), hl]
    exact hm
  · simpa using (iso_merge_letter (a := a) (c := c)).symm.append_left hl

/-- The merges of a normal form without elliptic picture show none. -/
theorem Built.clean (hb : Built (split ls) f l) (hR : ¬ IsRed [] (l ++ mergeAll ls)) :
    Clean (IsPair ls) (split ls) f := by
  have one : ∀ p, IsPair ls p → ¬(f p = p + 1 ∨ Crosses f p (p + 1) ∨ ¬ NoCommon f p) :=
    fun p hp hbad => hR (isRed_of_isPair hb.runs_eq hp fun ls' _ _ =>
      (hb.isRed_merge hp.singlesAt hbad).append_right _)
  have short : ∀ p, IsPair ls p → ¬ Crosses f p (p + 1) ∧ NoCommon f p := fun p hp =>
    ⟨fun e => one p hp (.inr (.inl e)), by_contra fun e => one p hp (.inr (.inr e))⟩
  have two : ∀ p q, IsPair ls p → IsPair ls q → p + 2 ≤ q →
      ¬ IsRed [] (l ++ mergeOp q ++ mergeOp p) := fun p q hp hq hpq h =>
    hR (isRed_of_isPair hb.runs_eq hq fun ls₁ keep hr =>
      isRed_of_isPair hr (keep p hp hpq) fun ls₂ _ _ => h.append_right _)
  refine ⟨hb.good, fun p hp => hp.singlesAt, fun p hp => hp.not_succ,
    fun p hp e => one p hp (.inl e), fun p hp => (short p hp).1, fun p hp => (short p hp).2,
    fun p q hp hq hpq e => two p q hp hq hpq
      (hb.isRed_band hp.singlesAt hq.singlesAt hpq e.1 e.2 (short p hp).2),
    fun p q hp hq hpq e => two p q hp hq hpq (hb.isRed_outside hp.singlesAt hq.singlesAt hpq
      e.1 e.2 (short p hp).1 (short q hq).1 (short p hp).2 (short q hq).2),
    fun p q hp hq hpq e => two p q hp hq hpq (hb.isRed_inside hp.singlesAt hq.singlesAt hpq
      e.1 e.2 (short p hp).1 (short q hq).1 (short p hp).2 (short q hq).2),
    fun p q r hp hq hr hpq hqr e => hR (isRed_of_isPair hb.runs_eq hr fun ls₁ keep hr₁ =>
      isRed_of_isPair hr₁ (keep q hq hqr) fun ls₂ keep' hr₂ =>
        isRed_of_isPair hr₂ (keep' p (keep p hp (by omega)) hpq) fun ls₃ _ _ => ?_)⟩
  exact (hb.isRed_circle hp.singlesAt hq.singlesAt hr.singlesAt hpq hqr e.1 e.2.1 e.2.2
    (short p hp).2 (short q hq).2 (short r hr).2).append_right _

/-- The matching of the points of a normal form. -/
noncomputable def pointMatching (ls : List Letter) (f : ℕ → ℕ) : ℕ → ℕ :=
  thicken (split ls) (conjPairs (IsPair ls) f)

/-- The matching of a normal form has the three properties. -/
theorem Clean.pointMatching_spec (h : Clean (IsPair ls) (split ls) f) :
    IsMatching (points (colours ls)) (pointMatching ls f) ∧
      ThreeFree (points (colours ls)) (pointMatching ls f) ∧
      PairsCross (colours ls) (pointMatching ls f) := by
  rw [← points_split]
  refine ⟨h.good_conjPairs.isMatching_thicken, h.good_conjPairs.threeFree_thicken, fun k hk => ?_⟩
  rw [← offset_start]
  obtain ⟨e, he, hd⟩ : ∃ e, ls[k]? = some e ∧ e.colour = double := by simpa using hk
  cases e with
  | single => simp [Letter.colour] at hd
  | bare =>
    exact h.good_conjPairs.crosses_thicken_double
      (by simpa [Letter.word] using getElem?_split he (i := 0) (by decide))
  | pair =>
    have hp : IsPair ls (start ls k) := ⟨k, he, rfl⟩
    have hc := h.crosses_conjPairs_self hp
    obtain ⟨h₁, h₂⟩ := hp.singlesAt
    have := (h.good_conjPairs.crosses_thicken h₁ (e := 0) (by decide) h₂ (e' := 0) (by decide)
      hc.ne.1 hc.ne.2).2 hc
    simpa [pointMatching, offset_succ h₁, width] using this

/-- The bare ends are where the matching has a band. -/
theorem Clean.bare_iff (h : Clean (IsPair ls) (split ls) f) (he : ls[k]? = some e)
    (hd : e.colour = double) :
    e = Letter.bare ↔ ∃ k', (colours ls)[k']? = some double ∧
      pointMatching ls f (offset (colours ls) k) = offset (colours ls) k' ∧
      pointMatching ls f (offset (colours ls) k + 1) = offset (colours ls) k' + 1 := by
  have hg := h.good_conjPairs
  simp only [← offset_start, pointMatching]
  constructor
  · rintro rfl
    have hi : (split ls)[start ls k]? = some double := by
      simpa [Letter.word] using getElem?_split he (i := 0) (by decide)
    obtain ⟨k', hk', hs⟩ := exists_bare ((hg.colour _).trans hi)
    refine ⟨k', by simp [hk', Letter.colour], ?_, ?_⟩
    · simpa [hs] using thicken_offset_add (f := conjPairs (IsPair ls) f) hi (e := 0) (by decide)
    · simpa [hs] using thicken_offset_add (f := conjPairs (IsPair ls) f) hi (e := 1) (by decide)
  · rintro ⟨k', hk', e₁, e₂⟩
    cases e with
    | single => simp [Letter.colour] at hd
    | bare => rfl
    | pair =>
      have hp : IsPair ls (start ls k) := ⟨k, he, rfl⟩
      obtain ⟨h₁, h₂⟩ := hp.singlesAt
      have c₁ := (hg.colour _).trans h₁
      have c₂ := (hg.colour _).trans h₂
      have t₁ := thicken_offset_add (f := conjPairs (IsPair ls) f) h₁ (e := 0) (by decide)
      have t₂ := thicken_offset_add (f := conjPairs (IsPair ls) f) h₂ (e := 0) (by decide)
      simp only [Nat.add_zero] at t₁ t₂
      rw [t₁] at e₁
      rw [show offset (split ls) (start ls k) + 1 = offset (split ls) (start ls k + 1) from
        (offset_succ h₁).symm, t₂] at e₂
      obtain ⟨e', he', hd'⟩ : ∃ e, ls[k']? = some e ∧ e.colour = double := by simpa using hk'
      cases e' with
      | single => simp [Letter.colour] at hd'
      | bare =>
        have hi : (split ls)[start ls k']? = some double := by
          simpa [Letter.word] using getElem?_split he' (i := 0) (by decide)
        obtain ⟨hj, -⟩ := offset_add_inj c₁ (e := 0) (by decide) hi (e' := 0) (by decide)
          (by simpa using e₁)
        rw [hj, hi] at c₁
        simp at c₁
      | pair =>
        have hq : IsPair ls (start ls k') := ⟨k', he', rfl⟩
        obtain ⟨q₁, q₂⟩ := hq.singlesAt
        obtain ⟨j₁, -⟩ := offset_add_inj c₁ (e := 0) (by decide) q₁ (e' := 0) (by decide)
          (by simpa using e₁)
        obtain ⟨j₂, -⟩ := offset_add_inj c₂ (e := 0) (by decide) q₂ (e' := 0) (by decide)
          (by simpa [offset_succ q₁, width] using e₂)
        have s₁ := congrArg (swapPairs (IsPair ls)) j₁
        have s₂ := congrArg (swapPairs (IsPair ls)) j₂
        simp only [conjPairs, h.swapPairs_swapPairs, swapPairs_fst hp, h.swapPairs_snd hp,
          swapPairs_fst hq, h.swapPairs_snd hq] at s₁ s₂
        exfalso
        refine h.uncrossed _ hp ?_
        have n₁ := h.short _ hp
        have n₂ := h.good.matching.ne (start ls k) (List.getElem?_eq_some_iff.1 h₁).1
        rw [s₂] at n₁ n₂
        have : start ls k' ≠ start ls k + 1 := fun e => hp.not_succ (e ▸ hq)
        have : start ls k ≠ start ls k' + 1 := fun e => hq.not_succ (e ▸ hp)
        simp only [Crosses, Inside, s₁, s₂]
        omega

/-- The matching determines the normal form. -/
theorem eq_of_pointMatching_eq (h : Clean (IsPair ls) (split ls) f)
    (h' : Clean (IsPair ls') (split ls') f') (hc : colours ls = colours ls')
    (hg : pointMatching ls f = pointMatching ls' f') : ls = ls' ∧ f = f' := by
  obtain rfl : ls = ls' := by
    refine List.ext_getElem? fun k => ?_
    have hk := congrArg (·[k]?) hc
    simp only [colours, List.getElem?_map] at hk
    rcases he : ls[k]? with _ | e <;> rcases he' : ls'[k]? with _ | e' <;>
      simp only [he, he', Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq]
        at hk ⊢
    by_cases hd : e.colour = double
    · have := h.bare_iff he hd
      rw [hc, hg, ← h'.bare_iff he' (hk ▸ hd)] at this
      cases e <;> cases e' <;> simp_all [Letter.colour]
    · cases e <;> cases e' <;> simp_all [Letter.colour]
  refine ⟨rfl, ?_⟩
  have hconj : conjPairs (IsPair ls) f = conjPairs (IsPair ls) f' := by
    funext x
    by_cases hx : x < (split ls).length
    · obtain ⟨c, hc⟩ : ∃ c, (split ls)[x]? = some c := ⟨_, List.getElem?_eq_getElem hx⟩
      have hw : 0 < width c := by cases c <;> decide
      have := congrFun hg (offset (split ls) x + 0)
      rw [pointMatching, pointMatching, thicken_offset_add hc hw, thicken_offset_add hc hw] at this
      exact (offset_add_inj ((h.good_conjPairs.colour x).trans hc) hw
        ((h'.good_conjPairs.colour x).trans hc) hw this).1
    · rw [h.good_conjPairs.matching.outside x (not_lt.1 hx),
        h'.good_conjPairs.matching.outside x (not_lt.1 hx)]
  funext x
  have := congrArg (swapPairs (IsPair ls)) (congrFun hconj (swapPairs (IsPair ls) x))
  simpa only [conjPairs, h.swapPairs_swapPairs] using this

/-- The non-elliptic webs with given ends inject into the weight paths of their word to zero. -/
theorem exists_code_nonElliptic (x : List Strand) :
    ∃ code : {c : extendedSignature.WebClass [] x // IsNonElliptic c} → List Label,
      Function.Injective code ∧ ∀ c, Fits 0 (code c) 0 ∧ strands (code c) = x := by
  obtain ⟨code, hinj, hcode⟩ := exists_code x
  have key : ∀ c : {c : extendedSignature.WebClass [] x // IsNonElliptic c},
      ∃ ls f l, colours ls = x ∧ Built (split ls) f l ∧ Clean (IsPair ls) (split ls) f ∧
        ∃ hr : run [] (l ++ mergeAll ls) = some x, Quot.mk _ (webOf _ hr) = c.1 := by
    intro c
    obtain ⟨d, hd⟩ := Quot.exists_rep c.1
    have hn : IsNonElliptic (Quot.mk _ d) := hd ▸ c.2
    rcases normal_of_run (runs_slicesOf (S := extendedSignature) d.2) with
      hR | ⟨ls, f, l, hx, hb, hiso⟩
    · exact absurd hn (IsRed.not_nonElliptic hR)
    · have hr : run [] (l ++ mergeAll ls) = some x := hiso.runs_eq.symm.trans
        (runs_slicesOf (S := extendedSignature) d.2)
      have e := hiso.class_eq (runs_slicesOf (S := extendedSignature) d.2) hr
      rw [webOf_slicesOf (S := extendedSignature) d] at e
      exact ⟨ls, f, l, hx, hb, hb.clean fun h => IsRed.not_nonElliptic (h.of_iso hiso) hn,
        hr, e.symm.trans hd⟩
  choose LS F L hx hb hclean hrun hclass using key
  have mem : ∀ c, pointMatching (LS c) (F c) ∈
      {g | IsMatching (points x) g ∧ ThreeFree (points x) g ∧ PairsCross x g} := fun c => by
    simpa [hx c] using (hclean c).pointMatching_spec
  refine ⟨fun c => code (pointMatching (LS c) (F c)), fun c c' e => Subtype.ext ?_,
    fun c => hcode _ (mem c)⟩
  obtain ⟨els, ef⟩ := eq_of_pointMatching_eq (hclean c) (hclean c')
    ((hx c).trans (hx c').symm) (hinj (mem c) (mem c') e)
  have hb' := hb c'
  rw [← els, ← ef] at hb'
  have hiso : SliceIso (S := extendedSignature) [] (L c ++ mergeAll (LS c))
      (L c' ++ mergeAll (LS c')) := els ▸ ((hb c).iso hb').append_right (mergeAll (LS c))
  rw [← hclass c, ← hclass c']
  exact hiso.class_eq (hrun c) (hrun c')

end Skein.B2
