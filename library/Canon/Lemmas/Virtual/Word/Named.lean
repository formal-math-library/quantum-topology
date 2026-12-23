/-
The signed Gauss code of a closed virtual braid whose classical crossings carry names.
-/
import Canon.Lemmas.SharedLemmas.Bridges.CodeRealisation

/-!
# Closed words with named letters

A virtual braid is written as a list of letters `(i, o)`: the strands at the positions `i` and
`i + 1` cross, virtually if `o` is `none` and in the classical crossing named `c` if `o` is
`some c`.  A strand is followed down the word and around the closure from one named letter to the
next, which gives the signed Gauss code of the classical crossings of the closure.

## Main definitions and results

* `Virtual.NamedWord.first`: the first named letter that a strand meets.
* `Virtual.NamedWord.picture`: the closure, as a virtual link diagram.
* `Virtual.NamedWord.exists_diagramCode_picture`: its code.
-/

open Equiv Diagram Reidemeister Virtual Braid SharedLemmas.CodeRealisation

namespace Virtual.NamedWord

variable {C : Type*}

/-- A strand enters a word at the position `q`: its first passage through a named letter, or the
position at which it leaves the word if it meets none.  The letter `(i, some c)` is the crossing `c`
of the positions `i` and `i + 1`, of sign `s c`, and `(i, none)` is a virtual crossing. -/
def first (s : C → Bool) : List (ℕ × Option C) → ℕ → (C × Bool) ⊕ ℕ
  | [], q => .inr q
  | (i, none) :: L, q => first s L (Equiv.swap i (i + 1) q)
  | (i, some c) :: L, q =>
    if q = i then .inl (c, !s c) else if q = i + 1 then .inl (c, s c) else first s L q

/-- The next passage of a strand of the closure of a word that enters its end `L` at the position
`q`, when `top p` is the first passage of the strand that enters the word at `p`. -/
def next (s : C → Bool) (top : ℕ → C × Bool) (L : List (ℕ × Option C)) (q : ℕ) : C × Bool :=
  Sum.elim id top (first s L q)

variable {s : C → Bool} {L : List (ℕ × Option C)}

/-- A letter that does not cross at the position of a strand can be left out. -/
theorem first_cons_of_ne {a : ℕ × Option C} {q : ℕ} (h : ¬ (q = a.1 ∨ q = a.1 + 1)) :
    first s (a :: L) q = first s L q := by
  rw [not_or] at h
  obtain ⟨i, _ | c⟩ := a
  · rw [first, Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  · rw [first, if_neg h.1, if_neg h.2]

/-- Letters that do not cross at the position of a strand can be left out. -/
theorem first_drop_eq {q i k : ℕ} (hik : i ≤ k)
    (h : ∀ j (hj : j < L.length), i ≤ j → j < k → ¬ (q = L[j].1 ∨ q = L[j].1 + 1)) :
    first s (L.drop i) q = first s (L.drop k) q := by
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    rw [ih fun j hj h1 h2 => h j hj h1 (h2.trans (Nat.lt_succ_self k))]
    by_cases hk : k < L.length
    · rw [List.drop_eq_getElem_cons hk]
      exact first_cons_of_ne (h k hk hik (Nat.lt_succ_self k))
    · rw [List.drop_eq_nil_of_le (not_lt.1 hk), List.drop_eq_nil_of_le (by omega)]

/-- A strand crosses a virtual letter. -/
theorem first_drop_of_none {k : ℕ} (hk : k < L.length) (h : L[k].2 = none) (q : ℕ) :
    first s (L.drop k) q = first s (L.drop (k + 1)) (Equiv.swap L[k].1 (L[k].1 + 1) q) := by
  rw [List.drop_eq_getElem_cons hk, show L[k] = (L[k].1, none) from Prod.ext rfl h]
  rfl

/-- A strand stops at a named letter. -/
theorem first_drop_of_some {k : ℕ} (hk : k < L.length) {c : C} (h : L[k].2 = some c) {q : ℕ}
    (hq : q = L[k].1 ∨ q = L[k].1 + 1) :
    first s (L.drop k) q = .inl (c, if q = L[k].1 then !s c else s c) := by
  rw [List.drop_eq_getElem_cons hk, show L[k] = (L[k].1, some c) from Prod.ext rfl h, first]
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact absurd hq (not_or.2 ⟨h1, h2⟩)

section Picture

variable (s) (L) {n : ℕ} (hn : ∀ a ∈ L, a.1 + 1 < n)

/-- The braid word of a word with named letters; a virtual letter gets the sign `false`. -/
def letters : List (Fin (n - 1) × Bool) :=
  L.pmap (fun a h => (⟨a.1, by omega⟩, a.2.elim false s)) hn

/-- The braid word has as many letters. -/
theorem length_letters : (letters s L hn).length = L.length := List.length_pmap

variable {s L hn}

/-- A letter of the braid word is a letter of the named word. -/
theorem lt_length (j : Fin (letters s L hn).length) : j.val < L.length :=
  j.isLt.trans_eq (length_letters s L hn)

/-- The positions of a letter. -/
theorem get_letters_fst (j : Fin (letters s L hn).length) :
    ((letters s L hn).get j).1.val = (L[j.val]'(lt_length j)).1 :=
  congrArg (fun a : Fin (n - 1) × Bool => a.1.val) (List.getElem_pmap _ hn j.isLt)

/-- The sign of a letter. -/
theorem get_letters_snd (j : Fin (letters s L hn).length) :
    ((letters s L hn).get j).2 = (L[j.val]'(lt_length j)).2.elim false s :=
  congrArg Prod.snd (List.getElem_pmap _ hn j.isLt)

variable (s L hn)

/-- The letters without a name are virtual. -/
def isVirtual (j : Fin (letters s L hn).length) : Bool := (L[j.val]'(lt_length j)).2.isNone

/-- A virtual letter has the sign `false`. -/
theorem sign_of_isVirtual (j : Fin (letters s L hn).length) (h : isVirtual s L hn j = true) :
    ((letters s L hn).get j).2 = false := by
  rw [get_letters_snd, Option.isNone_iff_eq_none.1 h]
  rfl

/-- The closure of a word with named letters, with `l` further curves. -/
def picture (l : ℕ) : OrientedDiagram :=
  closedPicture (letters s L hn) (isVirtual s L hn) (sign_of_isVirtual s L hn) l

end Picture

section Code

variable {G : GaussCode C} {n : ℕ} {hn : ∀ a ∈ L, a.1 + 1 < n} {top : ℕ → C × Bool}

/-- The position at which a passage leaves its letter. -/
def departure (r : Fin (letters s L hn).length × Bool) : Fin n :=
  BraidGroup.adjSwap n ((letters s L hn).get r.1).1 (arrival (letters s L hn) r)

/-- A letter crosses at its two positions. -/
theorem touches_letters_iff {q : ℕ} {j : Fin (letters s L hn).length} :
    Touches (letters s L hn) q j ↔
      (q = (L[j.val]'(lt_length j)).1 ∨ q = (L[j.val]'(lt_length j)).1 + 1) := by
  unfold Touches
  rw [get_letters_fst]

/-- A passage leaves a letter at one of its positions. -/
theorem touches_departure (r : Fin (letters s L hn).length × Bool) :
    Touches (letters s L hn) (departure r).val r.1 :=
  touches_adjSwap _ r.1 _ (touches_arrival _ r)

/-- The strand of the passage with the sign of its letter leaves on the left, the other one on the
right. -/
theorem val_departure (r : Fin (letters s L hn).length × Bool) :
    (departure r).val = (L[r.1.val]'(lt_length r.1)).1 +
      if r.2 = (L[r.1.val]'(lt_length r.1)).2.elim false s then 0 else 1 := by
  rw [← get_letters_fst, ← get_letters_snd]
  unfold departure arrival BraidGroup.adjSwap
  split_ifs
  · exact congrArg Fin.val (Equiv.swap_apply_right _ _)
  · exact congrArg Fin.val (Equiv.swap_apply_left _ _)

/-- The exchange of two neighbouring positions, on their numbers. -/
theorem val_adjSwap (i : Fin (n - 1)) (q : Fin n) :
    (BraidGroup.adjSwap n i q).val = Equiv.swap i.val (i.val + 1) q.val := by
  unfold BraidGroup.adjSwap
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

variable {idx : C → Fin (letters s L hn).length}

variable (top idx) in
/-- The first passage through a named letter of a strand after a passage. -/
def after (r : Fin (letters s L hn).length × Bool) : Fin (letters s L hn).length × Bool :=
  Prod.map idx id (next s top (L.drop (r.1.val + 1)) (departure r).val)

variable (top idx) in
/-- The first passage through a named letter of a strand, from a passage on. -/
def landing (r : Fin (letters s L hn).length × Bool) : Fin (letters s L hn).length × Bool :=
  if isVirtual s L hn r.1 then after top idx r else r

/-- The first passage through a named letter, read from the position above a letter. -/
theorem landing_passageAt
    (hidx : ∀ (j : Fin (letters s L hn).length) c, (L[j.val]'(lt_length j)).2 = some c → idx c = j)
    {k : Fin (letters s L hn).length} {q : Fin n} (h : Touches (letters s L hn) q.val k) :
    landing top idx (passageAt (letters s L hn) k q) =
      Prod.map idx id (next s top (L.drop k.val) q.val) := by
  have hk := lt_length k
  have h1 : (passageAt (letters s L hn) k q).1 = k := rfl
  unfold landing next isVirtual
  rw [h1]
  cases hL : (L[k.val]'hk).2 with
  | none =>
    rw [first_drop_of_none hk hL, if_pos Option.isNone_none]
    unfold after departure
    rw [h1, arrival_passageAt _ h, val_adjSwap, get_letters_fst]
    rfl
  | some c =>
    rw [first_drop_of_some hk hL (touches_letters_iff.1 h), if_neg (by simp)]
    refine Prod.ext (hidx k c hL).symm ?_
    unfold passageAt
    rw [get_letters_fst, get_letters_snd, hL]
    rfl

/-- How far a passage is from the next named letter: the letters down to the bottom, and once more
through the word if no named letter comes before. -/
def height (r : Fin (letters s L hn).length × Bool) : ℕ :=
  if isVirtual s L hn r.1 then L.length - r.1.val +
    if (first s (L.drop (r.1.val + 1)) (departure r).val).isRight then L.length + 1 else 0
  else 0

/-- The height of a passage, read from the position above its letter. -/
theorem height_passageAt {k : Fin (letters s L hn).length} {q : Fin n}
    (h : Touches (letters s L hn) q.val k) :
    height (passageAt (letters s L hn) k q) ≤ L.length - k.val +
      if (first s (L.drop k.val) q.val).isRight then L.length + 1 else 0 := by
  have hk := lt_length k
  have h1 : (passageAt (letters s L hn) k q).1 = k := rfl
  unfold height isVirtual
  rw [h1]
  cases hL : (L[k.val]'hk).2 with
  | none =>
    rw [first_drop_of_none hk hL, if_pos Option.isNone_none]
    unfold departure
    rw [h1, arrival_passageAt _ h, val_adjSwap, get_letters_fst]
  | some c =>
    rw [if_neg (by simp)]
    exact Nat.zero_le _

/-- Below a passage the strand lands where its position leads it, and comes nearer. -/
theorem landing_nxt
    (hidx : ∀ (j : Fin (letters s L hn).length) c, (L[j.val]'(lt_length j)).2 = some c → idx c = j)
    (htop : ∀ a ∈ L, ∀ q, q = a.1 ∨ q = a.1 + 1 → first s L q = .inl (top q)) (l : ℕ)
    (r : Fin (letters s L hn).length × Bool) :
    landing top idx ((closedCode (letters s L hn) (isVirtual s L hn)
        (sign_of_isVirtual s L hn) l).nxt r) = after top idx r ∧
      (isVirtual s L hn r.1 = true →
        height ((closedCode (letters s L hn) (isVirtual s L hn)
          (sign_of_isVirtual s L hn) l).nxt r) < height r) := by
  have hr := touches_departure r
  have hk := isCyclicNext_nextLetterAt (letters s L hn) hr
  set k := nextLetterAt (letters s L hn) (departure r).val r.1
  rw [nxt_closedPicture r (q := departure r) rfl hk, landing_passageAt hidx hk.1]
  have hheight := height_passageAt hk.1
  have hr' := lt_length r.1
  have hk' := lt_length k
  generalize hq : departure r = q at hk hheight ⊢
  have htouch : ∀ (j : ℕ) (hj : j < L.length), ¬ Touches (letters s L hn) q.val
      ⟨j, hj.trans_eq (length_letters s L hn).symm⟩ → ¬ (q.val = L[j].1 ∨ q.val = L[j].1 + 1) :=
    fun j hj h => touches_letters_iff.not.1 h
  unfold after next
  obtain ⟨ht, ⟨hlt, hbetween⟩ | ⟨hle, hafter, hbefore⟩⟩ := hk
  · have hlt' : r.1.val < k.val := hlt
    have e : first s (L.drop (r.1.val + 1)) q.val = first s (L.drop k.val) q.val :=
      first_drop_eq (by omega) fun j hj h1 h2 =>
        htouch j hj (hbetween _ (Fin.lt_def.2 (show r.1.val < j by omega)) (Fin.lt_def.2 h2))
    rw [hq, e]
    refine ⟨rfl, fun hv => ?_⟩
    have hh : height r = L.length - r.1.val + _ := if_pos hv
    rw [hh, hq, e]
    omega
  · have hle' : k.val ≤ r.1.val := hle
    have e1 : first s (L.drop (r.1.val + 1)) q.val = .inr q.val := by
      rw [first_drop_eq (k := L.length) (by omega) fun j hj h1 _ =>
        htouch j hj (hafter _ (Fin.lt_def.2 (show r.1.val < j by omega))), List.drop_length]
      rfl
    have e2 : first s (L.drop k.val) q.val = .inl (top q.val) := by
      rw [← htop _ (List.getElem_mem hk') q.val (touches_letters_iff.1 ht)]
      exact (first_drop_eq (i := 0) (Nat.zero_le _) fun j hj _ h2 =>
        htouch j hj (hbefore _ (Fin.lt_def.2 h2))).symm
    rw [hq, e1, e2]
    refine ⟨rfl, fun hv => ?_⟩
    rw [e2] at hheight
    have hh : height r = L.length - r.1.val + _ := if_pos hv
    rw [hh, hq, e1]
    simp only [Sum.isRight_inl, Sum.isRight_inr, if_true, Bool.false_eq_true, if_false] at hheight ⊢
    omega

/-- A renaming that respects successors and signs. -/
theorem eq_map_of_embeds {C₀ C₁ : Type*} {A : GaussCode C₀} {B : GaussCode C₁} (e : C₀ ≃ C₁)
    (h : A.Embeds B e) : B = A.map e := by
  refine GaussCode.ext (Equiv.ext fun p => ?_) (funext fun c => ?_) h.2.2.2.symm
  · have h1 := h.2.1 (e.symm p.1, p.2)
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  · have h1 := h.2.2.1 (e.symm c)
    rw [Equiv.apply_symm_apply] at h1
    exact h1

/-- The sign of a letter in the Gauss code of a closed braid. -/
theorem closedCode_sgn {n : ℕ} (w : List (Fin (n - 1) × Bool)) (V : Fin w.length → Bool)
    (hV : ∀ j, V j = true → (w.get j).2 = false) (l : ℕ) (j : Fin w.length) :
    (closedCode w V hV l).sgn j = (w.get j).2 := by
  show ((decide ((0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 3) ==
    decide ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 3)) !=
      (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get j).2)) = _
  generalize (w.get j).2 = b
  revert b
  decide

/-- **The code of a closed word.**  A word in which every crossing of the code `G` is the name of
one letter, in which the positions of the letters lead from the top to named letters, and in which
every strand that leaves a named letter next meets the passage told by `G`, has a closure with the
code `G`. -/
theorem exists_diagramCode_picture {G : GaussCode C} (hn : ∀ a ∈ L, a.1 + 1 < n)
    (hnd : (L.filterMap Prod.snd).Nodup) (hall : ∀ c, c ∈ L.filterMap Prod.snd)
    (htop : ∀ a ∈ L, ∀ q, q = a.1 ∨ q = a.1 + 1 → first G.sgn L q = .inl (top q))
    (hnext : ∀ (j : ℕ) (hj : j < L.length) (c : C), L[j].2 = some c →
      next G.sgn top (L.drop (j + 1)) (L[j].1 + 1) = G.nxt (c, !G.sgn c) ∧
        next G.sgn top (L.drop (j + 1)) L[j].1 = G.nxt (c, G.sgn c)) :
    ∃ e : C ≃ (picture G.sgn L hn G.loops).ClassicalCrossing,
      Arrow.diagramCode (picture G.sgn L hn G.loops) = G.map e ∧
        ∀ (j : ℕ) (hj : j < L.length) (c : C), L[j].2 = some c → (e c).1.val = j := by
  have hex : ∀ c, ∃ j : Fin (letters G.sgn L hn).length, (L[j.val]'(lt_length j)).2 = some c :=
    fun c => by
      obtain ⟨a, ha, hc⟩ := List.mem_filterMap.1 (hall c)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact ⟨⟨j, hj.trans_eq (length_letters _ _ _).symm⟩, hc⟩
  choose idx hidx' using hex
  have hidx : ∀ (j : Fin (letters G.sgn L hn).length) c,
      (L[j.val]'(lt_length j)).2 = some c → idx c = j := fun j c hj => by
    have h := List.pairwise_iff_getElem.1 (List.pairwise_filterMap.1 hnd)
    rcases lt_trichotomy (idx c).val j.val with hlt | heq | hgt
    · exact absurd rfl (h _ _ (lt_length _) (lt_length _) hlt c (hidx' c) c hj)
    · exact Fin.ext heq
    · exact absurd rfl (h _ _ (lt_length _) (lt_length _) hgt c hj c (hidx' c))
  have hcl : ∀ c, isVirtual G.sgn L hn (idx c) = false := fun c => by
    rw [isVirtual, hidx' c]
    rfl
  have hmem : ∀ r : Fin (letters G.sgn L hn).length × Bool,
      r ∈ GaussCode.passagesOf (GaussCode.virtualList (isVirtual G.sgn L hn)) ↔
        isVirtual G.sgn L hn r.1 = true := fun r => by
    rw [GaussCode.mem_passagesOf, GaussCode.mem_virtualList]
  have hland := landing_nxt (hn := hn) hidx htop G.loops
  obtain ⟨K, hK⟩ : ∃ K, K = closedCode (letters G.sgn L hn) (isVirtual G.sgn L hn)
    (sign_of_isVirtual G.sgn L hn) G.loops := ⟨_, rfl⟩
  rw [← hK] at hland
  have key := skipList_eq_of_rank (σ := K.nxt) (f := landing top idx) (ρ := height)
    (GaussCode.nodup_passagesOf (cs := GaussCode.virtualList (isVirtual G.sgn L hn))
      (Finset.nodup_toList _))
    (fun r hr => if_neg ((hmem r).not.1 hr))
    fun r hr => ⟨(hland r).1.trans (if_pos ((hmem r).1 hr)).symm, (hland r).2 ((hmem r).1 hr)⟩
  have hemb : G.Embeds (K.killList (GaussCode.virtualList (isVirtual G.sgn L hn))) idx := by
    refine ⟨fun c c' h => ?_, fun r => ?_, fun c => ?_, ?_⟩
    · have h1 := hidx' c
      simp only [h] at h1
      exact Option.some.inj (h1.symm.trans (hidx' c'))
    · obtain ⟨c, b⟩ := r
      rw [GaussCode.killList_nxt]
      refine (key.1 _ ((hmem _).not.2 (by simp [hcl c]))).trans ((hland _).1.trans ?_)
      have hF' := hnext _ (lt_length (idx c)) c (hidx' c)
      have hd := val_departure (hn := hn) (idx c, b)
      simp only [hidx' c, Option.elim_some] at hd
      unfold after
      rw [hd]
      by_cases hb : b = G.sgn c
      · rw [if_pos hb, add_zero, hF'.2, hb]
        rfl
      · rw [if_neg hb, hF'.1, Bool.eq_not.2 hb]
        rfl
    · rw [GaussCode.killList_sgn, hK, closedCode_sgn, get_letters_snd, hidx' c]
      rfl
    · rw [GaussCode.killList_loops, key.2, hK]
      rfl
  have hX : (Arrow.diagramCode (picture G.sgn L hn G.loops)).Embeds
      (K.killList (GaussCode.virtualList (isVirtual G.sgn L hn))) Subtype.val := by
    rw [hK]
    exact GaussCode.classicalCode_embeds _ _
  have hg : G.Embeds (Arrow.diagramCode (picture G.sgn L hn G.loops)) fun c => ⟨idx c, hcl c⟩ :=
    GaussCode.Embeds.of_embeds hemb hX
  have hsur : Function.Surjective
      fun c => (⟨idx c, hcl c⟩ : (picture G.sgn L hn G.loops).ClassicalCrossing) := fun j => by
    have hj : (L[j.1.val]'(lt_length j.1)).2.isNone = false := j.2
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (by simpa using hj)
    exact ⟨c, Subtype.ext (hidx j.1 c hc)⟩
  exact ⟨Equiv.ofBijective _ ⟨hg.1, hsur⟩, eq_map_of_embeds (Equiv.ofBijective _ ⟨hg.1, hsur⟩) hg,
    fun j hj c hc => congrArg Fin.val (hidx ⟨j, hj.trans_eq (length_letters _ _ _).symm⟩ c hc)⟩

end Code

end Virtual.NamedWord
