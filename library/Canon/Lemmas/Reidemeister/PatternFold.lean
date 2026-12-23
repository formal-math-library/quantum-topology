/-
Folding an edge of a polygon back across its neighbour adds a threaded kink to the signed Gauss
code of the crossing pattern.
-/
import Canon.Lemmas.Reidemeister.PatternCode
import Canon.Lemmas.Reidemeister.GaussThread
import Canon.Lemmas.Reidemeister.CyclicPolygon

/-!
# Folds of a crossing pattern and threaded kinks

When an edge of a polygonal configuration is folded back across one of its two neighbours, the
crossing pattern changes by `Reidemeister.Pattern.Fold` or `Reidemeister.Pattern.FoldBack`: a new
crossing appears whose loop runs along two consecutive edges, and the loop is crossed by every
edge that crossed the folded edge.  Here this change is read on the signed Gauss codes of the two
patterns (`Reidemeister.PatternCode`): the new crossing is a threaded kink of the second code
(`Reidemeister.GaussCode.IsThreadedKink`), and the first code is the second one with the new
crossing removed and the two passages of every through strand exchanged.

* `Reidemeister.Pattern.Threaded`: what the two kinds of folds have in common, a loop along the
  edges `a` and `next a` between the two passages of a new crossing, threaded by some edges.
* `Reidemeister.Pattern.Fold.threaded`, `Reidemeister.Pattern.FoldBack.threaded`: both kinds of
  folds are threaded loops.
* `Reidemeister.GaussCode.threadSwap_apply_otherPassage`,
  `Reidemeister.GaussCode.threadSwap_apply_of_forall_ne`: the values of the exchange of passages
  along the through strands.
* `Reidemeister.PatternCode.nxt_eq_of_last_skip_first`: the successor of the last visit on an
  edge when the next edge has no crossing.
* `Reidemeister.PatternCode.exists_isThreadedKink_of_threaded`: a threaded loop of a pattern is a
  threaded kink of its code.
* `Reidemeister.PatternCode.exists_isThreadedKink_of_fold`,
  `Reidemeister.PatternCode.exists_isThreadedKink_of_foldBack`: the main results.
-/

open Set

namespace Reidemeister

/-- The elements of a finite set can be listed in the increasing order of a real function that is
injective on the set. -/
theorem exists_list_pairwise_lt {α : Type*} {S : Set α} (hS : S.Finite) (key : α → ℝ)
    (hinj : Set.InjOn key S) :
    ∃ l : List α, l.Pairwise (fun x y => key x < key y) ∧ ∀ x, x ∈ l ↔ x ∈ S := by
  classical
  let r : α → α → Prop := fun x y => key x ≤ key y
  have : Std.Total r := ⟨fun x y => le_total _ _⟩
  have : IsTrans α r := ⟨fun x y z => le_trans⟩
  have hperm := List.perm_insertionSort r hS.toFinset.toList
  have hmem : ∀ x, x ∈ hS.toFinset.toList.insertionSort r ↔ x ∈ S := fun x => by
    rw [hperm.mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset]
  refine ⟨hS.toFinset.toList.insertionSort r, ?_, hmem⟩
  have h1 : (hS.toFinset.toList.insertionSort r).Pairwise r := List.pairwise_insertionSort r _
  have h2 : (hS.toFinset.toList.insertionSort r).Nodup :=
    hperm.nodup_iff.2 hS.toFinset.nodup_toList
  refine (h1.and h2).imp_of_mem ?_
  rintro x y hx hy ⟨hxy, hne⟩
  exact lt_of_le_of_ne hxy fun h => hne (hinj ((hmem x).1 hx) ((hmem y).1 hy) h)

/-- A residue class modulo `m` that differs from its successor exists only for `m ≥ 2`. -/
theorem two_le_of_add_one_ne {m : ℕ} [NeZero m] {x : ZMod m} (h : x ≠ x + 1) : 2 ≤ m := by
  by_contra hm
  have h1 : m = 1 := by
    have := NeZero.ne m
    omega
  subst h1
  exact h (Subsingleton.elim _ _)

/-- A residue class modulo `m` that differs from its second successor exists only for
`m ≥ 3`. -/
theorem three_le_of_add_one_add_one_ne {m : ℕ} [NeZero m] {x : ZMod m} (h : x ≠ x + 1 + 1) :
    3 ≤ m := by
  by_contra hm
  have h1 : m = 1 ∨ m = 2 := by
    have := NeZero.ne m
    omega
  rcases h1 with rfl | rfl
  · exact h (Subsingleton.elim _ _)
  · apply h
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [add_assoc, h2, add_zero]

/-- Two passages through the same crossing lie on the same edge and visit the same edge, or each
of them lies on the edge that the other one visits. -/
theorem edge_eq_or_edge_eq_of_fst_eq {ι C : Type*} (edge : C → Bool → ι) {q q' : C × Bool}
    (h : q.1 = q'.1) :
    (edge q.1 q.2 = edge q'.1 q'.2 ∧ edge q.1 (!q.2) = edge q'.1 (!q'.2)) ∨
      (edge q.1 q.2 = edge q'.1 (!q'.2) ∧ edge q.1 (!q.2) = edge q'.1 q'.2) := by
  obtain ⟨c, β⟩ := q
  obtain ⟨c', β'⟩ := q'
  simp only at h
  subst h
  cases β <;> cases β' <;> simp

/-- Two truth values `x`, `y` that say whether two others `u`, `v` hold together with `l` and
with its negation agree exactly when `u` and `v` differ. -/
theorem beq_eq_bne_of_iff {x y u v : Bool} {l l' : Prop} (h1 : x = true ↔ (u = true ↔ l))
    (h2 : y = true ↔ (v = true ↔ l')) (h3 : l' ↔ ¬ l) : (x == y) = (u != v) := by
  have e : (x = true ↔ y = true) ↔ ¬ (u = true ↔ v = true) := by tauto
  clear h1 h2 h3
  cases x <;> cases y <;> cases u <;> cases v <;> simp_all

/-- Two truth values `x`, `y` that say whether two others `u`, `v` hold together with `l` and
with `l'` agree exactly when the agreement of `u` and `v` is the agreement of `l` and `l'`. -/
theorem beq_eq_beq_beq_of_iff {x y u v : Bool} {l l' w : Prop} [Decidable w]
    (h1 : x = true ↔ (u = true ↔ l)) (h2 : y = true ↔ (v = true ↔ l')) (h3 : (l ↔ l') ↔ w) :
    (x == y) = ((u == v) == decide w) := by
  have e : (x = true ↔ y = true) ↔ ((u = true ↔ v = true) ↔ decide w = true) := by
    rw [decide_eq_true_iff]
    tauto
  clear h1 h2 h3
  generalize decide w = d at e ⊢
  cases x <;> cases y <;> cases u <;> cases v <;> cases d <;> simp_all

namespace GaussCode

variable {C : Type*}

/-- The crossings of a list of pairs of passages that begins with the pair `p`. -/
theorem threadCrossings_cons (p : (C × Bool) × (C × Bool))
    (l : List ((C × Bool) × (C × Bool))) :
    threadCrossings (p :: l) = p.1.1 :: p.2.1 :: threadCrossings l := by
  simp [threadCrossings]

/-- The crossings of the pairs of a list are crossings of the list. -/
theorem mem_threadCrossings {p : (C × Bool) × (C × Bool)}
    {l : List ((C × Bool) × (C × Bool))} (hp : p ∈ l) :
    p.1.1 ∈ threadCrossings l ∧ p.2.1 ∈ threadCrossings l := by
  unfold threadCrossings
  exact ⟨List.mem_flatMap.2 ⟨p, hp, by simp⟩, List.mem_flatMap.2 ⟨p, hp, by simp⟩⟩

variable [DecidableEq C]

/-- The exchange along the through strands of a list fixes every passage that is not the other
passage of a passage of the list. -/
theorem threadSwap_apply_of_forall_ne {l : List ((C × Bool) × (C × Bool))} {y : C × Bool}
    (h : ∀ p ∈ l, y ≠ otherPassage p.1 ∧ y ≠ otherPassage p.2) : threadSwap l y = y := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    change threadSwap l (Equiv.swap (otherPassage p.1) (otherPassage p.2) y) = y
    rw [Equiv.swap_apply_of_ne_of_ne hp.1 hp.2]
    exact ih fun q hq => h q (List.mem_cons_of_mem p hq)

/-- The exchange along the through strands of a list of pairs of passages through different
crossings exchanges, for every pair of the list, the other passages of its two passages. -/
theorem threadSwap_apply_otherPassage {l : List ((C × Bool) × (C × Bool))}
    (hnd : (threadCrossings l).Nodup) {p : (C × Bool) × (C × Bool)} (hp : p ∈ l) :
    threadSwap l (otherPassage p.1) = otherPassage p.2 ∧
      threadSwap l (otherPassage p.2) = otherPassage p.1 := by
  induction l with
  | nil => exact absurd hp List.not_mem_nil
  | cons q l ih =>
    rw [threadCrossings_cons] at hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨h12, h1⟩, h2, hnd'⟩ := hnd
    rcases List.mem_cons.1 hp with rfl | hp'
    · have hfix : ∀ y : C × Bool, (y.1 = p.1.1 ∨ y.1 = p.2.1) → threadSwap l y = y := by
        intro y hy
        refine threadSwap_apply_of_forall_ne fun r hr => ⟨?_, ?_⟩
        · intro e
          have hm := (mem_threadCrossings hr).1
          rw [e, otherPassage_fst] at hy
          rcases hy with hy | hy
          · exact h1 (hy ▸ hm)
          · exact h2 (hy ▸ hm)
        · intro e
          have hm := (mem_threadCrossings hr).2
          rw [e, otherPassage_fst] at hy
          rcases hy with hy | hy
          · exact h1 (hy ▸ hm)
          · exact h2 (hy ▸ hm)
      constructor
      · change threadSwap l (Equiv.swap (otherPassage p.1) (otherPassage p.2)
          (otherPassage p.1)) = _
        rw [Equiv.swap_apply_left]
        exact hfix _ (Or.inr rfl)
      · change threadSwap l (Equiv.swap (otherPassage p.1) (otherPassage p.2)
          (otherPassage p.2)) = _
        rw [Equiv.swap_apply_right]
        exact hfix _ (Or.inl rfl)
    · have hm := mem_threadCrossings hp'
      have n1 : ∀ y : C × Bool, (y.1 = p.1.1 ∨ y.1 = p.2.1) →
          Equiv.swap (otherPassage q.1) (otherPassage q.2) y = y := by
        intro y hy
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · intro e
          rw [e, otherPassage_fst] at hy
          rcases hy with hy | hy
          · exact h1 (hy ▸ hm.1)
          · exact h1 (hy ▸ hm.2)
        · intro e
          rw [e, otherPassage_fst] at hy
          rcases hy with hy | hy
          · exact h2 (hy ▸ hm.1)
          · exact h2 (hy ▸ hm.2)
      constructor
      · change threadSwap l (Equiv.swap (otherPassage q.1) (otherPassage q.2)
          (otherPassage p.1)) = _
        rw [n1 (otherPassage p.1) (Or.inl rfl)]
        exact (ih hnd' hp').1
      · change threadSwap l (Equiv.swap (otherPassage q.1) (otherPassage q.2)
          (otherPassage p.2)) = _
        rw [n1 (otherPassage p.2) (Or.inr rfl)]
        exact (ih hnd' hp').2

end GaussCode

namespace Pattern

variable {ι : Type*} {next : ι → ι} {P Q : Pattern ι} {s t a : ι} {thr : ι → Prop}

/-- The change of a pattern in which a crossing of the edges `s` and `t` appears whose loop runs
along the edge `a` and the next edge, and is threaded by the edges `h` with `thr h`: these cross
both edges of the loop, in opposite orders along the two, as neighbours along `h`, which changes
their order.  Either the loop begins on `a` itself, behind the new crossing, and ends at the
start of the edge after `next a`; or it begins at the end of the edge before `a` and ends on
`next a` itself, before the new crossing.  Everything else is kept.  This is what the two ways of
folding an edge back across its neighbour have in common. -/
structure Threaded (next : ι → ι) (P Q : Pattern ι) (s t a : ι) (thr : ι → Prop) : Prop where
  ne : a ≠ next a
  not_cross : ¬ P.cross s t
  cross_new : Q.cross s t
  cross : ∀ c d, P.cross c d → Q.cross c d
  cross_old : ∀ c d, Q.cross c d → P.cross c d ∨ (c = s ∧ d = t) ∨ (c = t ∧ d = s)
  over_iff : ∀ c d, P.cross c d → (P.over c d ↔ Q.over c d)
  left_iff : ∀ c d, P.cross c d → (P.left c d ↔ Q.left c d)
  thr_cross : ∀ h, thr h → P.cross a h ∧ P.cross (next a) h
  flip : ∀ h, thr h → (Q.before h a (next a) ↔ P.before h (next a) a)
  before : ∀ c d d', P.cross c d → P.cross c d' →
    ¬ (thr c ∧ ((d = a ∧ d' = next a) ∨ (d = next a ∧ d' = a))) →
    (P.before c d d' ↔ Q.before c d d')
  adj : ∀ h, thr h → ∀ d, P.cross h d → d ≠ a → d ≠ next a →
    (P.before h d a ↔ P.before h d (next a))
  nested : ∀ h h', thr h → thr h' → (P.before a h h' ↔ P.before (next a) h' h)
  acyclic : ∀ h, thr h → ¬ (Q.over s t ∧ P.over h a ∧ P.over (next a) h) ∧
    ¬ (Q.over t s ∧ P.over a h ∧ P.over h (next a))
  anti : ∀ h, thr h → (P.left h a ↔ ¬ P.left h (next a))
  turn : ∀ h, thr h → ((Q.left s t ↔ P.left a h) ↔ Q.before h (next a) a)
  ends : (s = a ∧ next (next a) = t ∧ (∀ d, P.cross a d → (Q.before a t d ↔ thr d)) ∧
      (∀ d, P.cross (next a) d → thr d) ∧ ∀ d, P.cross t d → Q.before t s d) ∨
    (next s = a ∧ next a = t ∧ (∀ d, P.cross s d → Q.before s d t) ∧
      (∀ d, P.cross a d → thr d) ∧ ∀ d, P.cross t d → (Q.before t d s ↔ thr d))

/-- A through edge of a threaded loop is neither of the two edges of the new crossing. -/
theorem Threaded.ne_of_thr (hP : P.IsValid next) (hT : P.Threaded next Q s t a thr) {h : ι}
    (hh : thr h) : h ≠ s ∧ h ≠ t := by
  obtain ⟨c1, c2⟩ := hT.thr_cross h hh
  rcases hT.ends with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · constructor
    · intro e
      rw [e, h1] at c1
      exact hP.cross_irrefl _ c1
    · intro e
      rw [e, ← h2] at c2
      exact hP.not_cross_next _ c2
  · constructor
    · intro e
      rw [e, ← h1] at c1
      exact hP.not_cross_next _ (hP.cross_symm _ _ c1)
    · intro e
      rw [e, ← h2] at c1
      exact hP.not_cross_next _ c1

/-- The crossings of a through edge of a threaded loop are old ones. -/
theorem Threaded.cross_of_thr (hP : P.IsValid next) (hT : P.Threaded next Q s t a thr) {h d : ι}
    (hh : thr h) (hd : Q.cross h d) : P.cross h d := by
  rcases hT.cross_old h d hd with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h1
  · exact absurd h1 (hT.ne_of_thr hP hh).1
  · exact absurd h1 (hT.ne_of_thr hP hh).2

/-- The new crossing of a threaded loop lies on an edge and the edge after the next one. -/
theorem Threaded.stop_eq (hT : P.Threaded next Q s t a thr) : t = next (next s) := by
  rcases hT.ends with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · rw [h1, h2]
  · rw [h1, h2]

/-- The order of the old crossings along the first edge of a threaded loop is kept. -/
theorem Threaded.before_first (hP : P.IsValid next) (hT : P.Threaded next Q s t a thr) {d d' : ι}
    (hd : P.cross a d) (hd' : P.cross a d') : P.before a d d' ↔ Q.before a d d' := by
  refine hT.before a d d' hd hd' ?_
  rintro ⟨-, ⟨e, -⟩ | ⟨-, e⟩⟩
  · rw [e] at hd
    exact hP.cross_irrefl _ hd
  · rw [e] at hd'
    exact hP.cross_irrefl _ hd'

/-- The order of the old crossings along the second edge of a threaded loop is kept. -/
theorem Threaded.before_second (hP : P.IsValid next) (hT : P.Threaded next Q s t a thr)
    {d d' : ι} (hd : P.cross (next a) d) (hd' : P.cross (next a) d') :
    P.before (next a) d d' ↔ Q.before (next a) d d' := by
  refine hT.before (next a) d d' hd hd' ?_
  rintro ⟨-, ⟨-, e⟩ | ⟨e, -⟩⟩
  · rw [e] at hd'
    exact hP.cross_irrefl _ hd'
  · rw [e] at hd
    exact hP.cross_irrefl _ hd

/-- Behind a through edge, the first edge of a threaded loop meets through edges only. -/
theorem Threaded.thr_of_before (hQ : Q.IsValid next) (hT : P.Threaded next Q s t a thr)
    {h d : ι} (hh : thr h) (hd : Q.cross a d) (hb : Q.before a h d) : thr d := by
  have ch : Q.cross a h := hT.cross _ _ (hT.thr_cross h hh).1
  rcases hT.ends with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
  · have bt : Q.before a t h := (h3 h (hT.thr_cross h hh).1).2 hh
    have cat : Q.cross a t := h1 ▸ hT.cross_new
    rcases hT.cross_old a d hd with c | ⟨-, e⟩ | ⟨e, -⟩
    · by_contra hn
      have n1 : ¬ Q.before a t d := fun hb' => hn ((h3 d c).1 hb')
      have hne : t ≠ d := by
        rintro rfl
        exact hT.not_cross (h1 ▸ c)
      have b1 : Q.before a d t := (hQ.before_total a t d cat hd hne).resolve_left n1
      exact hQ.before_asymm ch hd hb (hQ.before_trans a d t h hd cat ch b1 bt)
    · rw [e] at hb
      exact absurd bt (hQ.before_asymm ch cat hb)
    · exact absurd (h1.trans e) (hQ.ne_of_cross hT.cross_new)
  · rcases hT.cross_old a d hd with c | ⟨e, -⟩ | ⟨e, -⟩
    · exact h4 d c
    · exact absurd ((congrArg next e).trans h1).symm hT.ne
    · exact absurd (e.trans h2.symm) hT.ne

/-- Ahead of a through edge, the second edge of a threaded loop meets through edges only. -/
theorem Threaded.thr_of_before_next (hP : P.IsValid next) (hQ : Q.IsValid next)
    (hT : P.Threaded next Q s t a thr) {h d : ι} (hh : thr h) (hd : Q.cross (next a) d)
    (hb : Q.before (next a) d h) : thr d := by
  have ch : Q.cross (next a) h := hT.cross _ _ (hT.thr_cross h hh).2
  rcases hT.ends with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
  · rcases hT.cross_old (next a) d hd with c | ⟨e, -⟩ | ⟨e, -⟩
    · exact h4 d c
    · exact absurd (e.trans h1).symm hT.ne
    · have hc := hT.cross_new
      rw [h1, ← e] at hc
      exact absurd hc (hQ.not_cross_next a)
  · subst h2
    have bs : Q.before (next a) h s := (h5 h (hT.thr_cross h hh).2).2 hh
    have cts : Q.cross (next a) s := hQ.cross_symm _ _ hT.cross_new
    rcases hT.cross_old (next a) d hd with c | ⟨e, -⟩ | ⟨-, e⟩
    · by_contra hn
      have n1 : ¬ Q.before (next a) d s := fun hb' => hn ((h5 d c).1 hb')
      have hne : d ≠ s := by
        rintro rfl
        exact hT.not_cross (hP.cross_symm _ _ c)
      have b1 : Q.before (next a) s d := (hQ.before_total _ d s hd cts hne).resolve_left n1
      exact hQ.before_asymm hd ch hb (hQ.before_trans _ h s d ch cts hd bs b1)
    · exact absurd e.symm (hQ.ne_of_cross hT.cross_new)
    · rw [e] at hb
      exact absurd bs (hQ.before_asymm cts ch hb)

/-- Along a through edge of a threaded loop the crossings with the two edges of the loop are
neighbours after the change as well. -/
theorem Threaded.adj_new (hP : P.IsValid next) (hT : P.Threaded next Q s t a thr) {h : ι}
    (hh : thr h) (d : ι) (hd : Q.cross h d) (h1 : d ≠ a) (h2 : d ≠ next a) :
    Q.before h d a ↔ Q.before h d (next a) := by
  have c := hT.cross_of_thr hP hh hd
  have ca := hP.cross_symm _ _ (hT.thr_cross h hh).1
  have ce := hP.cross_symm _ _ (hT.thr_cross h hh).2
  rw [← hT.before h d a c ca (by tauto), ← hT.before h d (next a) c ce (by tauto)]
  exact hT.adj h hh d c h1 h2

/-- **The order of the crossings along every edge at a threaded loop.**  The order before the
change is the order after the change with the crossings of every through edge with the two edges
of the loop exchanged. -/
theorem Threaded.before_swap_iff [DecidableEq ι] [DecidablePred thr] (hP : P.IsValid next)
    (hQ : Q.IsValid next) (hT : P.Threaded next Q s t a thr) {c d d' : ι} (hd : P.cross c d)
    (hd' : P.cross c d') :
    P.before c d d' ↔ Q.before c (if thr c then Equiv.swap a (next a) d else d)
      (if thr c then Equiv.swap a (next a) d' else d') := by
  by_cases hc : thr c
  · rw [if_pos hc, if_pos hc]
    exact IsValid.before_swap_iff hP hQ hT.ne (hP.cross_symm _ _ (hT.thr_cross c hc).1)
      (hP.cross_symm _ _ (hT.thr_cross c hc).2) (hT.cross c) (hT.flip c hc) (hT.adj c hc)
      (fun b b' hb hb' hn => hT.before c b b' hb hb' (by tauto)) hd hd'
  · rw [if_neg hc, if_neg hc]
    exact hT.before c d d' hd hd' fun h => hc h.1

/-- A fold is a threaded loop along the edge `g` and the folded edge `next g`. -/
theorem Fold.threaded (hP : P.IsValid next) (hQ : Q.IsValid next) {g : ι}
    (hF : P.Fold next Q g) :
    P.Threaded next Q g (next (next g)) g fun h => P.cross (next g) h := by
  refine ⟨hF.ne.1, fun h => hF.not_cross (hP.cross_symm _ _ h), hQ.cross_symm _ _ hF.cross_new,
    hF.cross, fun c d h => ?_, hF.over, hF.left, fun h hh => ⟨hF.through h hh, hh⟩, hF.flip,
    hF.before, hF.adj, hF.nested, fun h hh => ⟨(hF.acyclic h hh).2, (hF.acyclic h hh).1⟩,
    hF.anti, fun h hh => ?_, Or.inl ⟨rfl, rfl, hF.split, fun _ h => h, hF.first⟩⟩
  · rcases hF.cross_old c d h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · have cg := hF.through h hh
    have cge := hP.cross_symm _ _ cg
    have chh := hP.cross_symm _ _ hh
    have t := hF.turn h hh
    have f := hF.flip h hh
    have n := hQ.before_iff_not (hF.cross _ _ cge) (hF.cross _ _ chh) hF.ne.1
    tauto

/-- A fold at the start of an edge is a threaded loop along the folded edge `next f` and the
edge `next (next f)`. -/
theorem FoldBack.threaded (hP : P.IsValid next) (hQ : Q.IsValid next) {f : ι}
    (hF : P.FoldBack next Q f) :
    P.Threaded next Q f (next (next f)) (next f) fun h => P.cross (next f) h := by
  refine ⟨hF.ne.2.2, hF.not_cross, hF.cross_new, hF.cross, hF.cross_old, hF.over, hF.left,
    fun h hh => ⟨hh, hF.through h hh⟩, hF.flip, hF.before, hF.adj, hF.nested,
    fun h hh => ⟨fun k => (hF.acyclic h hh).1 ⟨k.1, k.2.2, k.2.1⟩,
      fun k => (hF.acyclic h hh).2 ⟨k.1, k.2.2, k.2.1⟩⟩,
    hF.anti, fun h hh => ?_, Or.inr ⟨rfl, rfl, hF.last, fun _ h => h, hF.split⟩⟩
  have ce := hF.through h hh
  have che := hP.cross_symm _ _ ce
  have chg := hP.cross_symm _ _ hh
  have t := hF.turn h hh
  have f := hF.flip h hh
  have a := hF.anti h hh
  have n1 := hQ.before_iff_not (hF.cross _ _ chg) (hF.cross _ _ che) hF.ne.2.2
  have n2 := hP.before_iff_not chg che hF.ne.2.2
  have l1 := hQ.left_iff _ _ hF.cross_new
  have l2 := hP.left_iff _ _ hh
  have l3 := hP.left_iff _ _ ce
  tauto

end Pattern

namespace PatternCode

variable {K : Type*} {m : ℕ} {C C' : Type*} {P Q : Pattern (K × ZMod m)}
  {θ θ' : K × ZMod m → K × ZMod m → ℝ} {G : GaussCode C} {G' : GaussCode C'}
  {edge : C → Bool → K × ZMod m} {edge' : C' → Bool → K × ZMod m}
  {next : K × ZMod m → K × ZMod m} {s t a : K × ZMod m} {thr : K × ZMod m → Prop} {X : C'}
  {b : Bool} {vg ve : K × ZMod m → C' × Bool}

/-- **The last visit on an edge is followed by the first visit on the edge after an edge without
crossings.**  If no crossing of the edge of the passage `q` comes after `q`, the next edge of the
polygon has no crossing, the passage `q'` lies on the edge after that one, and no crossing of
that edge comes before `q'`, then `q'` is the successor of `q`.  The polygons have at least three
edges. -/
theorem nxt_eq_of_last_skip_first [NeZero m] (hm : 3 ≤ m) (h : PatternCode P θ G edge)
    (hv : P.IsValid next) {q q' : C × Bool}
    (h1 : edge q'.1 q'.2 = ((edge q.1 q.2).1, (edge q.1 q.2).2 + 1 + 1))
    (hlast : ∀ d, P.cross (edge q.1 q.2) d → ¬ P.before (edge q.1 q.2) (edge q.1 (!q.2)) d)
    (hskip : ∀ d, ¬ P.cross ((edge q.1 q.2).1, (edge q.1 q.2).2 + 1) d)
    (hfirst : ∀ d, P.cross (edge q'.1 q'.2) d →
      ¬ P.before (edge q'.1 q'.2) d (edge q'.1 (!q'.2))) :
    G.nxt q = q' := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have c1 := h.cross_passage hv q
  have c2 := h.cross_passage hv q'
  have m1 := h.param_mem _ _ c1
  have m2 := h.param_mem _ _ c2
  have hcast : (((edge q.1 q.2).2.val + 2 : ℤ) : ZMod m) = (edge q'.1 q'.2).2 := by
    rw [h1]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  obtain ⟨j, hj⟩ := (zmod_intCast_eq_iff _ _).1 hcast
  have hjR : ((edge q.1 q.2).2.val : ℝ) + 2 = (edge q'.1 q'.2).2.val + j * m := by
    exact_mod_cast hj
  refine IsNextPassage.unique (h.pos_injective hv) (h.next q) ⟨?_, j, ?_, ?_, ?_⟩
  · simp only [visitPos, h1]
  · simp only [visitPos]
    linarith [m1.2, m2.1]
  · simp only [visitPos]
    linarith [m1.1, m2.2]
  · rintro c l hc ⟨hc1, hc2⟩
    have c3 := h.cross_passage hv c
    have m3 := h.param_mem _ _ c3
    have e1 := (h.pos_lt_iff hv q c l).1 hc1
    have e2 : (((edge c.1 c.2).2.val + l * m : ℤ) : ℝ) + θ (edge c.1 c.2) (edge c.1 (!c.2)) <
        (((edge q.1 q.2).2.val + 2 : ℤ) : ℝ) + θ (edge q'.1 q'.2) (edge q'.1 (!q'.2)) := by
      simp only [visitPos] at hc2
      push_cast at hc2 ⊢
      linarith
    rw [int_add_lt_int_add_iff m3 m2] at e2
    rcases e1 with e1 | e1
    · rcases e2 with e2 | e2
      · -- the visit of `c` lies on the edge without crossings
        have hc2' : (((edge c.1 c.2).2.val + l * m : ℤ) : ZMod m) = (edge q.1 q.2).2 + 1 := by
          have e3 : ((edge c.1 c.2).2.val : ℤ) + l * m = (edge q.1 q.2).2.val + 1 := by omega
          rw [e3]
          simp
        have hce : edge c.1 c.2 = ((edge q.1 q.2).1, (edge q.1 q.2).2 + 1) := by
          refine Prod.ext hc ?_
          simpa using hc2'
        rw [hce] at c3
        exact hskip _ c3
      · -- the visit of `c` lies on the edge of `q'`, before `q'`
        have hc2' : (((edge c.1 c.2).2.val + l * m : ℤ) : ZMod m) = (edge q'.1 q'.2).2 := by
          rw [e2.1]
          exact hcast
        have hce : edge c.1 c.2 = edge q'.1 q'.2 := by
          refine Prod.ext (hc.trans (by rw [h1]; rfl)) ?_
          simpa using hc2'
        rw [hce] at c3 e2
        exact hfirst _ c3 ((h.before_iff _ _ _ c3 c2).2 e2.2)
    · -- the visit of `c` lies on the edge of `q`, after `q`
      have hce : edge c.1 c.2 = edge q.1 q.2 :=
        Prod.ext hc ((zmod_val_eq_add_mul_iff _ _ _).1 e1.1).2.symm
      rw [hce] at c3 e1
      exact hlast _ c3 ((h.before_iff _ _ _ c1 c3).2 e1.2)

/-- The sign of the crossing of a passage: it is positive exactly when the passage is the upper
one and its edge is crossed from the right, or it is the lower one and its edge is crossed from
the left. -/
theorem sgn_passage_iff (h : PatternCode P θ G edge) (hv : P.IsValid next) (q : C × Bool) :
    G.sgn q.1 = true ↔ (q.2 = true ↔ P.left (edge q.1 q.2) (edge q.1 (!q.2))) := by
  obtain ⟨c, β⟩ := q
  cases β
  · have h1 := hv.left_iff _ _ (h.cross c)
    have h2 := h.sgn_iff c
    simp only [Bool.not_false, Bool.false_eq_true, false_iff]
    tauto
  · simp only [Bool.not_true, true_iff]
    exact h.sgn_iff c

/-- A passage of the code after the change at a threaded loop whose two edges crossed before is
not a passage of the new crossing. -/
theorem ne_of_cross_of_threaded (hPv : P.IsValid (cyclicNext K m))
    (hT : P.Threaded (cyclicNext K m) Q s t a thr) (hX1 : edge' X b = s)
    (hX2 : edge' X (!b) = t) {q : C' × Bool}
    (hq : P.cross (edge' q.1 q.2) (edge' q.1 (!q.2))) : q.1 ≠ X := by
  intro e
  have e1 : edge' (X, b).1 (X, b).2 = s := hX1
  have e2 : edge' (X, b).1 (!(X, b).2) = t := hX2
  rcases edge_eq_or_edge_eq_of_fst_eq edge' (q := q) (q' := (X, b)) e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, e1, e2] at hq
    exact hT.not_cross hq
  · rw [h1, h2, e1, e2] at hq
    exact hT.not_cross (hPv.cross_symm _ _ hq)

/-- The crossings of a threaded loop are different: the new crossing and, for every through edge,
its crossings with the two edges of the loop. -/
theorem nodup_of_threaded (hPv : P.IsValid (cyclicNext K m))
    (hT : P.Threaded (cyclicNext K m) Q s t a thr) (hX1 : edge' X b = s)
    (hX2 : edge' X (!b) = t)
    (hvg : ∀ h, thr h → edge' (vg h).1 (vg h).2 = a ∧ edge' (vg h).1 (!(vg h).2) = h)
    (hve : ∀ h, thr h →
      edge' (ve h).1 (ve h).2 = cyclicNext K m a ∧ edge' (ve h).1 (!(ve h).2) = h)
    (hs : List (K × ZMod m)) (hthr : ∀ x ∈ hs, thr x) (hnd : hs.Nodup) :
    (X :: GaussCode.threadCrossings (hs.map fun x => (vg x, ve x))).Nodup := by
  have k1 : ∀ h, thr h → (vg h).1 ≠ X ∧ (ve h).1 ≠ X := fun h hh =>
    ⟨ne_of_cross_of_threaded hPv hT hX1 hX2
        (by rw [(hvg h hh).1, (hvg h hh).2]; exact (hT.thr_cross h hh).1),
      ne_of_cross_of_threaded hPv hT hX1 hX2
        (by rw [(hve h hh).1, (hve h hh).2]; exact (hT.thr_cross h hh).2)⟩
  have k2 : ∀ h h', thr h → thr h' → (vg h).1 ≠ (ve h').1 := by
    intro h h' hh hh' e
    rcases edge_eq_or_edge_eq_of_fst_eq edge' e with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [(hvg h hh).1, (hve h' hh').1] at h1
      exact hT.ne h1
    · rw [(hvg h hh).1, (hve h' hh').2] at h1
      exact hPv.cross_irrefl a (h1 ▸ (hT.thr_cross h' hh').1)
  have k3 : ∀ h h', thr h → thr h' → h ≠ h' → (vg h).1 ≠ (vg h').1 := by
    intro h h' hh hh' hne e
    rcases edge_eq_or_edge_eq_of_fst_eq edge' e with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [(hvg h hh).2, (hvg h' hh').2] at h2
      exact hne h2
    · rw [(hvg h hh).1, (hvg h' hh').2] at h1
      exact hPv.cross_irrefl a (h1 ▸ (hT.thr_cross h' hh').1)
  have k4 : ∀ h h', thr h → thr h' → h ≠ h' → (ve h).1 ≠ (ve h').1 := by
    intro h h' hh hh' hne e
    rcases edge_eq_or_edge_eq_of_fst_eq edge' e with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [(hve h hh).2, (hve h' hh').2] at h2
      exact hne h2
    · rw [(hve h hh).1, (hve h' hh').2] at h1
      exact hPv.cross_irrefl _ (h1 ▸ (hT.thr_cross h' hh').2)
  have hmem : ∀ (l : List (K × ZMod m)) (c : C'),
      c ∈ GaussCode.threadCrossings (l.map fun x => (vg x, ve x)) →
        ∃ h' ∈ l, c = (vg h').1 ∨ c = (ve h').1 := by
    intro l c hc
    unfold GaussCode.threadCrossings at hc
    obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨h', hh', rfl⟩ := List.mem_map.1 hp
    refine ⟨h', hh', ?_⟩
    simpa using hc
  induction hs with
  | nil => exact List.nodup_singleton X
  | cons h hs ih =>
    have hh : thr h := hthr h List.mem_cons_self
    have hthr' : ∀ x ∈ hs, thr x := fun x hx => hthr x (List.mem_cons_of_mem _ hx)
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨ihX, ihnd⟩ := List.nodup_cons.1 (ih hthr' hnd')
    rw [List.map_cons, GaussCode.threadCrossings_cons]
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, ihnd⟩⟩⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm (k1 h hh).1, Ne.symm (k1 h hh).2, ihX⟩
    · simp only [List.mem_cons, not_or]
      refine ⟨k2 h h hh hh, fun hc => ?_⟩
      obtain ⟨h', hh', e | e⟩ := hmem hs _ hc
      · exact k3 h h' hh (hthr' h' hh') (fun e' => hnot (e' ▸ hh')) e
      · exact k2 h h' hh (hthr' h' hh') e
    · intro hc
      obtain ⟨h', hh', e | e⟩ := hmem hs _ hc
      · exact k2 h' h (hthr' h' hh') hh e.symm
      · exact k4 h h' hh (hthr' h' hh') (fun e' => hnot (e' ▸ hh')) e

/-- The two visits of the edges of a threaded loop to a through edge lie on a through strand of
the new crossing. -/
theorem isThrough_of_threaded [NeZero m] (hQ : PatternCode Q θ' G' edge')
    (hPv : P.IsValid (cyclicNext K m)) (hQv : Q.IsValid (cyclicNext K m))
    (hT : P.Threaded (cyclicNext K m) Q s t a thr) (hX1 : edge' X b = s)
    (hX2 : edge' X (!b) = t)
    (hvg : ∀ h, thr h → edge' (vg h).1 (vg h).2 = a ∧ edge' (vg h).1 (!(vg h).2) = h)
    (hve : ∀ h, thr h →
      edge' (ve h).1 (ve h).2 = cyclicNext K m a ∧ edge' (ve h).1 (!(ve h).2) = h)
    {h : K × ZMod m} (hh : thr h) : G'.IsThrough X b (vg h, ve h) := by
  classical
  have ca := (hT.thr_cross h hh).1
  have ce := (hT.thr_cross h hh).2
  have qcha := hT.cross _ _ (hPv.cross_symm _ _ ca)
  have qche := hT.cross _ _ (hPv.cross_symm _ _ ce)
  have g1 : edge' (vg h).1 (!(!(vg h).2)) = a := by
    rw [Bool.not_not]
    exact (hvg h hh).1
  have g2 : edge' (ve h).1 (!(!(ve h).2)) = cyclicNext K m a := by
    rw [Bool.not_not]
    exact (hve h hh).1
  have e1 : edge' (X, b).1 (X, b).2 = s := hX1
  have e2 : edge' (X, b).1 (!(X, b).2) = t := hX2
  -- the heights
  have o1 : Q.over s t ↔ b = true := by
    have o := hQ.over_passage_iff hQv (X, b)
    rw [e1, e2] at o
    exact o
  have o2 : P.over a h ↔ (vg h).2 = true := by
    have o := hQ.over_passage_iff hQv (vg h)
    rw [(hvg h hh).1, (hvg h hh).2] at o
    exact (hT.over_iff a h ca).trans o
  have o3 : P.over (cyclicNext K m a) h ↔ (ve h).2 = true := by
    have o := hQ.over_passage_iff hQv (ve h)
    rw [(hve h hh).1, (hve h hh).2] at o
    exact (hT.over_iff _ h ce).trans o
  -- the signs
  have s1 : G'.sgn X = true ↔ (b = true ↔ Q.left s t) := by
    have o := hQ.sgn_passage_iff hQv (X, b)
    rw [e1, e2] at o
    exact o
  have s2 : G'.sgn (vg h).1 = true ↔ ((vg h).2 = true ↔ Q.left a h) := by
    have o := hQ.sgn_passage_iff hQv (vg h)
    rw [(hvg h hh).1, (hvg h hh).2] at o
    exact o
  have s3 : G'.sgn (ve h).1 = true ↔ ((ve h).2 = true ↔ Q.left (cyclicNext K m a) h) := by
    have o := hQ.sgn_passage_iff hQv (ve h)
    rw [(hve h hh).1, (hve h hh).2] at o
    exact o
  have l1 : Q.left (cyclicNext K m a) h ↔ ¬ Q.left a h := by
    have k1 := hT.left_iff a h ca
    have k2 := hT.left_iff _ h ce
    have k3 := hPv.left_iff a h ca
    have k4 := hPv.left_iff _ h ce
    have k5 := hT.anti h hh
    clear s1 s2 s3 o1 o2 o3
    tauto
  have l2 : (Q.left s t ↔ Q.left a h) ↔ Q.before h (cyclicNext K m a) a := by
    have k1 := hT.left_iff a h ca
    have k2 := hT.turn h hh
    clear s1 s2 s3 o1 o2 o3 l1
    tauto
  refine ⟨decide (Q.before h (cyclicNext K m a) a), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [decide_eq_true_eq]
    split_ifs with hd
    · exact hQ.nxt_eq_of_adj hQv (c := (ve h).1) (b := !(ve h).2) (c' := (vg h).1)
        (b' := !(vg h).2) (hve h hh).2 g2 (hvg h hh).2 g1
        (fun d hd' h1 h2 => (hT.adj_new hPv hh d hd' h2 h1).symm) hd
    · exact hQ.nxt_eq_of_adj hQv (c := (vg h).1) (b := !(vg h).2) (c' := (ve h).1)
        (b' := !(ve h).2) (hvg h hh).2 g1 (hve h hh).2 g2
        (fun d hd' h1 h2 => hT.adj_new hPv hh d hd' h1 h2)
        ((hQv.before_iff_not qcha qche hT.ne).2 hd)
  · rintro ⟨hb, h1, h2⟩
    have h1' : (vg h).2 = false := h1
    have h2' : (ve h).2 = true := h2
    refine (hT.acyclic h hh).1 ⟨o1.2 hb, (hPv.over_iff a h ca).2 fun ho => ?_, o3.2 h2'⟩
    rw [o2.1 ho] at h1'
    exact absurd h1' (by simp)
  · rintro ⟨hb, h1, h2⟩
    have h1' : (vg h).2 = true := h1
    have h2' : (ve h).2 = false := h2
    refine (hT.acyclic h hh).2 ⟨(hQv.over_iff s t hT.cross_new).2 fun ho => ?_, o2.2 h1',
      (hPv.over_iff _ h ce).2 fun ho => ?_⟩
    · rw [o1.1 ho] at hb
      exact absurd hb (by simp)
    · rw [o3.1 ho] at h2'
      exact absurd h2' (by simp)
  · exact beq_eq_bne_of_iff s2 s3 l1
  · exact beq_eq_beq_beq_of_iff s1 s2 l2

/-- **The exchange along the through strands of a threaded loop, read on the visits.**  A passage
and its image lie on the same edge, and on every through edge the visits to the two edges of the
loop are exchanged. -/
theorem threadSwap_visit [DecidableEq K] [DecidableEq C'] [DecidablePred thr]
    (hQ : PatternCode Q θ' G' edge') (hQv : Q.IsValid (cyclicNext K m))
    (hvg : ∀ h, thr h → edge' (vg h).1 (vg h).2 = a ∧ edge' (vg h).1 (!(vg h).2) = h)
    (hve : ∀ h, thr h →
      edge' (ve h).1 (ve h).2 = cyclicNext K m a ∧ edge' (ve h).1 (!(ve h).2) = h)
    (hs : List (K × ZMod m)) (hmem : ∀ x, x ∈ hs ↔ thr x)
    (hnd : (GaussCode.threadCrossings (hs.map fun x => (vg x, ve x))).Nodup) (y : C' × Bool) :
    edge' (GaussCode.threadSwap (hs.map fun x => (vg x, ve x)) y).1
        (GaussCode.threadSwap (hs.map fun x => (vg x, ve x)) y).2 = edge' y.1 y.2 ∧
      edge' (GaussCode.threadSwap (hs.map fun x => (vg x, ve x)) y).1
        (!(GaussCode.threadSwap (hs.map fun x => (vg x, ve x)) y).2) =
        if thr (edge' y.1 y.2) then Equiv.swap a (cyclicNext K m a) (edge' y.1 (!y.2))
        else edge' y.1 (!y.2) := by
  have o1 : ∀ h, thr h → edge' (GaussCode.otherPassage (vg h)).1
      (GaussCode.otherPassage (vg h)).2 = h := fun h hh => (hvg h hh).2
  have o2 : ∀ h, thr h → edge' (GaussCode.otherPassage (vg h)).1
      (!(GaussCode.otherPassage (vg h)).2) = a := fun h hh => by
    change edge' (vg h).1 (!(!(vg h).2)) = a
    rw [Bool.not_not]
    exact (hvg h hh).1
  have o3 : ∀ h, thr h → edge' (GaussCode.otherPassage (ve h)).1
      (GaussCode.otherPassage (ve h)).2 = h := fun h hh => (hve h hh).2
  have o4 : ∀ h, thr h → edge' (GaussCode.otherPassage (ve h)).1
      (!(GaussCode.otherPassage (ve h)).2) = cyclicNext K m a := fun h hh => by
    change edge' (ve h).1 (!(!(ve h).2)) = cyclicNext K m a
    rw [Bool.not_not]
    exact (hve h hh).1
  by_cases h1 : ∃ h, thr h ∧
      (y = GaussCode.otherPassage (vg h) ∨ y = GaussCode.otherPassage (ve h))
  · obtain ⟨h, hh, rfl | rfl⟩ := h1
    · have hp : (vg h, ve h) ∈ hs.map fun x => (vg x, ve x) :=
        List.mem_map.2 ⟨h, (hmem h).2 hh, rfl⟩
      have e : GaussCode.threadSwap (hs.map fun x => (vg x, ve x))
          (GaussCode.otherPassage (vg h)) = GaussCode.otherPassage (ve h) :=
        (GaussCode.threadSwap_apply_otherPassage hnd hp).1
      rw [e, o1 h hh, o2 h hh, o3 h hh, o4 h hh, if_pos hh, Equiv.swap_apply_left]
      exact ⟨rfl, rfl⟩
    · have hp : (vg h, ve h) ∈ hs.map fun x => (vg x, ve x) :=
        List.mem_map.2 ⟨h, (hmem h).2 hh, rfl⟩
      have e : GaussCode.threadSwap (hs.map fun x => (vg x, ve x))
          (GaussCode.otherPassage (ve h)) = GaussCode.otherPassage (vg h) :=
        (GaussCode.threadSwap_apply_otherPassage hnd hp).2
      rw [e, o1 h hh, o2 h hh, o3 h hh, o4 h hh, if_pos hh, Equiv.swap_apply_right]
      exact ⟨rfl, rfl⟩
  · push Not at h1
    have hfix : GaussCode.threadSwap (hs.map fun x => (vg x, ve x)) y = y :=
      GaussCode.threadSwap_apply_of_forall_ne fun p hp => by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
        exact h1 h ((hmem h).1 hh)
    rw [hfix]
    refine ⟨rfl, ?_⟩
    split_ifs with hthr
    · rw [Equiv.swap_apply_of_ne_of_ne]
      · intro e
        exact (h1 _ hthr).1 (hQ.passage_ext hQv (o1 _ hthr).symm (e.trans (o2 _ hthr).symm))
      · intro e
        exact (h1 _ hthr).2 (hQ.passage_ext hQv (o3 _ hthr).symm (e.trans (o4 _ hthr).symm))
    · rfl

/-- The passages of a threaded loop between its two visits to a through edge `h`: the visits of
the first edge of the loop to the through edges behind `h`, in their order, and then the visits
of the second edge to the same through edges, in the opposite order. -/
theorem isThread_of_threaded_aux [NeZero m] (hQ : PatternCode Q θ' G' edge')
    (hPv : P.IsValid (cyclicNext K m)) (hQv : Q.IsValid (cyclicNext K m))
    (hT : P.Threaded (cyclicNext K m) Q s t a thr)
    (hvg : ∀ h, thr h → edge' (vg h).1 (vg h).2 = a ∧ edge' (vg h).1 (!(vg h).2) = h)
    (hve : ∀ h, thr h →
      edge' (ve h).1 (ve h).2 = cyclicNext K m a ∧ edge' (ve h).1 (!(ve h).2) = h)
    (h : K × ZMod m) (hs : List (K × ZMod m)) (hh : thr h) (hthr : ∀ x ∈ hs, thr x)
    (hsort : (h :: hs).Pairwise fun x y => P.before a x y)
    (hall : ∀ d, thr d → P.before a h d → d ∈ hs) :
    G'.IsThread (vg h) (ve h) (hs.map fun x => (vg x, ve x)) := by
  have hm : 2 ≤ m := two_le_of_add_one_ne (x := a.2) fun e => hT.ne (Prod.ext rfl e)
  induction hs generalizing h with
  | nil =>
    change G'.nxt (vg h) = ve h
    refine hQ.nxt_eq_of_last_first hm hQv ?_ ?_ ?_
    · rw [(hve h hh).1, (hvg h hh).1]
      rfl
    · intro d hd hb
      rw [(hvg h hh).1] at hd
      rw [(hvg h hh).1, (hvg h hh).2] at hb
      have hd' := hT.thr_of_before hQv hh hd hb
      have hmem := hall d hd'
        ((hT.before_first hPv (hT.thr_cross h hh).1 (hT.thr_cross d hd').1).2 hb)
      exact absurd hmem List.not_mem_nil
    · intro d hd hb
      rw [(hve h hh).1] at hd
      rw [(hve h hh).1, (hve h hh).2] at hb
      have hd' := hT.thr_of_before_next hPv hQv hh hd hb
      have b1 := (hT.before_second hPv (hT.thr_cross d hd').2 (hT.thr_cross h hh).2).2 hb
      have hmem := hall d hd' ((hT.nested h d hh hd').2 b1)
      exact absurd hmem List.not_mem_nil
  | cons h' hs ih =>
    have hh' : thr h' := hthr h' List.mem_cons_self
    obtain ⟨hs1, hs2⟩ := List.pairwise_cons.1 hsort
    have bhh' : P.before a h h' := hs1 h' List.mem_cons_self
    have hs3 := (List.pairwise_cons.1 hs2).1
    refine ⟨?_, ?_, ih h' hh' (fun x hx => hthr x (List.mem_cons_of_mem _ hx)) hs2 ?_⟩
    · refine hQ.nxt_eq_of_adjacent hQv ?_ ?_ ?_
      · rw [(hvg h hh).1, (hvg h' hh').1]
      · rw [(hvg h hh).1, (hvg h hh).2, (hvg h' hh').2]
        exact (hT.before_first hPv (hT.thr_cross h hh).1 (hT.thr_cross h' hh').1).1 bhh'
      · intro d hd hb1 hb2
        rw [(hvg h hh).1] at hd
        rw [(hvg h hh).1, (hvg h hh).2] at hb1
        rw [(hvg h hh).1, (hvg h' hh').2] at hb2
        have hd' := hT.thr_of_before hQv hh hd hb1
        have cd := (hT.thr_cross d hd').1
        have b1 := (hT.before_first hPv (hT.thr_cross h hh).1 cd).2 hb1
        rcases List.mem_cons.1 (hall d hd' b1) with rfl | hmem
        · exact hQv.before_irrefl _ _ hb2
        · have b2 := (hT.before_first hPv (hT.thr_cross h' hh').1 cd).1 (hs3 d hmem)
          exact hQv.before_asymm hd (hT.cross _ _ (hT.thr_cross h' hh').1) hb2 b2
    · refine hQ.nxt_eq_of_adjacent hQv ?_ ?_ ?_
      · rw [(hve h hh).1, (hve h' hh').1]
      · rw [(hve h' hh').1, (hve h' hh').2, (hve h hh).2]
        exact (hT.before_second hPv (hT.thr_cross h' hh').2 (hT.thr_cross h hh).2).1
          ((hT.nested h h' hh hh').1 bhh')
      · intro d hd hb1 hb2
        rw [(hve h' hh').1] at hd
        rw [(hve h' hh').1, (hve h' hh').2] at hb1
        rw [(hve h' hh').1, (hve h hh).2] at hb2
        have hd' := hT.thr_of_before_next hPv hQv hh hd hb2
        have cd := (hT.thr_cross d hd').2
        have b1 := (hT.before_second hPv cd (hT.thr_cross h hh).2).2 hb2
        rcases List.mem_cons.1 (hall d hd' ((hT.nested h d hh hd').2 b1)) with rfl | hmem
        · exact hQv.before_irrefl _ _ hb1
        · have b2 := (hT.nested h' d hh' hd').1 (hs3 d hmem)
          have b3 := (hT.before_second hPv cd (hT.thr_cross h' hh').2).1 b2
          exact hQv.before_asymm (hT.cross _ _ (hT.thr_cross h' hh').2) hd hb1 b3
    · intro d hd' hb
      have b1 := hPv.before_trans a h h' d (hT.thr_cross h hh).1 (hT.thr_cross h' hh').1
        (hT.thr_cross d hd').1 bhh' hb
      rcases List.mem_cons.1 (hall d hd' b1) with rfl | hmem
      · exact absurd hb (hPv.before_irrefl _ _)
      · exact hmem

/-- **The passages along a threaded loop.**  Between the two passages of the new crossing, the
code meets the visits of the first edge of the loop to the through edges, in their order, and
then the visits of the second edge to the same through edges, in the opposite order. -/
theorem isThread_of_threaded [NeZero m] (hQ : PatternCode Q θ' G' edge')
    (hPv : P.IsValid (cyclicNext K m)) (hQv : Q.IsValid (cyclicNext K m))
    (hT : P.Threaded (cyclicNext K m) Q s t a thr) (hX1 : edge' X b = s)
    (hX2 : edge' X (!b) = t)
    (hvg : ∀ h, thr h → edge' (vg h).1 (vg h).2 = a ∧ edge' (vg h).1 (!(vg h).2) = h)
    (hve : ∀ h, thr h →
      edge' (ve h).1 (ve h).2 = cyclicNext K m a ∧ edge' (ve h).1 (!(ve h).2) = h)
    (hs : List (K × ZMod m)) (hmem : ∀ x, x ∈ hs ↔ thr x)
    (hsort : hs.Pairwise fun x y => P.before a x y) :
    G'.IsThread (X, b) (X, !b) (hs.map fun x => (vg x, ve x)) := by
  have hm2 : 2 ≤ m := two_le_of_add_one_ne (x := a.2) fun e => hT.ne (Prod.ext rfl e)
  have hne : s ≠ t := hQv.ne_of_cross hT.cross_new
  have hst := hT.stop_eq
  have e1 : edge' (X, b).1 (X, b).2 = s := hX1
  have e2 : edge' (X, b).1 (!(X, b).2) = t := hX2
  have e3 : edge' (X, !b).1 (X, !b).2 = t := hX2
  have e4 : edge' (X, !b).1 (!(X, !b).2) = s := by
    change edge' X (!(!b)) = s
    rw [Bool.not_not]
    exact hX1
  have cts : Q.cross t s := hQv.cross_symm _ _ hT.cross_new
  cases hs with
  | nil =>
    have hno : ∀ d, ¬ thr d := fun d hd => absurd ((hmem d).2 hd) List.not_mem_nil
    have hm : 3 ≤ m := three_le_of_add_one_add_one_ne (x := s.2) fun e =>
      hne ((Prod.ext rfl e : s = cyclicNext K m (cyclicNext K m s)).trans hst.symm)
    change G'.nxt (X, b) = (X, !b)
    rcases hT.ends with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · refine hQ.nxt_eq_of_last_skip_first hm hQv ?_ ?_ ?_ ?_
      · rw [e3, e1, hst]
        rfl
      · intro d hd hb
        rw [e1] at hd
        rw [e1, e2] at hb
        rw [h1] at hd hb
        rcases hT.cross_old a d hd with c | ⟨-, e⟩ | ⟨e, -⟩
        · exact hno d ((h3 d c).1 hb)
        · rw [e] at hb
          exact hQv.before_irrefl _ _ hb
        · exact hne (h1.trans e)
      · intro d hd
        rw [e1, h1] at hd
        have hd' : Q.cross (cyclicNext K m a) d := hd
        rcases hT.cross_old _ d hd' with c | ⟨e, -⟩ | ⟨e, -⟩
        · exact hno d (h4 d c)
        · exact hT.ne (e.trans h1).symm
        · have hc := hT.cross_new
          rw [h1, ← e] at hc
          exact hQv.not_cross_next a hc
      · intro d hd hb
        rw [e3] at hd
        rw [e3, e4] at hb
        rcases hT.cross_old t d hd with c | ⟨e, -⟩ | ⟨-, e⟩
        · exact hQv.before_asymm hd cts hb (h5 d c)
        · exact hne e.symm
        · rw [e] at hb
          exact hQv.before_irrefl _ _ hb
    · refine hQ.nxt_eq_of_last_skip_first hm hQv ?_ ?_ ?_ ?_
      · rw [e3, e1, hst]
        rfl
      · intro d hd hb
        rw [e1] at hd
        rw [e1, e2] at hb
        rcases hT.cross_old s d hd with c | ⟨-, e⟩ | ⟨e, -⟩
        · exact hQv.before_asymm hT.cross_new hd hb (h3 d c)
        · rw [e] at hb
          exact hQv.before_irrefl _ _ hb
        · exact hne e
      · intro d hd
        rw [e1] at hd
        have hd' : Q.cross (cyclicNext K m s) d := hd
        rw [h1] at hd'
        rcases hT.cross_old a d hd' with c | ⟨e, -⟩ | ⟨e, -⟩
        · exact hno d (h4 d c)
        · exact hT.ne ((congrArg _ e).trans h1).symm
        · exact hT.ne (e.trans h2.symm)
      · intro d hd hb
        rw [e3] at hd
        rw [e3, e4] at hb
        rcases hT.cross_old t d hd with c | ⟨e, -⟩ | ⟨-, e⟩
        · exact hno d ((h5 d c).1 hb)
        · exact hne e.symm
        · rw [e] at hb
          exact hQv.before_irrefl _ _ hb
  | cons h hs =>
    have hh : thr h := (hmem h).1 List.mem_cons_self
    obtain ⟨hs1, hs2⟩ := List.pairwise_cons.1 hsort
    have hthr : ∀ x ∈ hs, thr x := fun x hx => (hmem x).1 (List.mem_cons_of_mem _ hx)
    have hall' : ∀ d, thr d → d = h ∨ P.before a h d := fun d hd => by
      rcases List.mem_cons.1 ((hmem d).2 hd) with e | e
      · exact Or.inl e
      · exact Or.inr (hs1 d e)
    have hall : ∀ d, thr d → P.before a h d → d ∈ hs := fun d hd hb => by
      rcases List.mem_cons.1 ((hmem d).2 hd) with e | e
      · rw [e] at hb
        exact absurd hb (hPv.before_irrefl _ _)
      · exact e
    have ca := (hT.thr_cross h hh).1
    have ce := (hT.thr_cross h hh).2
    refine ⟨?_, ?_, isThread_of_threaded_aux hQ hPv hQv hT hvg hve h hs hh hthr hsort hall⟩
    · rcases hT.ends with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · refine hQ.nxt_eq_of_adjacent hQv ?_ ?_ ?_
        · rw [(hvg h hh).1, e1, h1]
        · rw [e1, e2, (hvg h hh).2, h1]
          exact (h3 h ca).2 hh
        · intro d hd hb1 hb2
          rw [e1] at hd
          rw [e1, e2] at hb1
          rw [e1, (hvg h hh).2] at hb2
          rw [h1] at hd hb1 hb2
          rcases hT.cross_old a d hd with c | ⟨-, e⟩ | ⟨e, -⟩
          · rcases hall' d ((h3 d c).1 hb1) with rfl | b1
            · exact hQv.before_irrefl _ _ hb2
            · exact hQv.before_asymm hd (hT.cross _ _ ca) hb2
                ((hT.before_first hPv ca c).1 b1)
          · rw [e] at hb1
            exact hQv.before_irrefl _ _ hb1
          · exact hne (h1.trans e)
      · refine hQ.nxt_eq_of_last_first hm2 hQv ?_ ?_ ?_
        · rw [(hvg h hh).1, e1, ← h1]
          rfl
        · intro d hd hb
          rw [e1] at hd
          rw [e1, e2] at hb
          rcases hT.cross_old s d hd with c | ⟨-, e⟩ | ⟨e, -⟩
          · exact hQv.before_asymm hT.cross_new hd hb (h3 d c)
          · rw [e] at hb
            exact hQv.before_irrefl _ _ hb
          · exact hne e
        · intro d hd hb
          rw [(hvg h hh).1] at hd
          rw [(hvg h hh).1, (hvg h hh).2] at hb
          rcases hT.cross_old a d hd with c | ⟨e, -⟩ | ⟨e, -⟩
          · rcases hall' d (h4 d c) with rfl | b1
            · exact hQv.before_irrefl _ _ hb
            · exact hQv.before_asymm hd (hT.cross _ _ ca) hb
                ((hT.before_first hPv ca c).1 b1)
          · exact hT.ne ((congrArg _ e).trans h1).symm
          · exact hT.ne (e.trans h2.symm)
    · rcases hT.ends with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · refine hQ.nxt_eq_of_last_first hm2 hQv ?_ ?_ ?_
        · rw [e3, (hve h hh).1, ← h2]
          rfl
        · intro d hd hb
          rw [(hve h hh).1] at hd
          rw [(hve h hh).1, (hve h hh).2] at hb
          rcases hT.cross_old _ d hd with c | ⟨e, -⟩ | ⟨e, -⟩
          · rcases hall' d (h4 d c) with rfl | b1
            · exact hQv.before_irrefl _ _ hb
            · exact hQv.before_asymm (hT.cross _ _ ce) hd hb
                ((hT.before_second hPv c ce).1 ((hT.nested h d hh (h4 d c)).1 b1))
          · exact hT.ne (e.trans h1).symm
          · have hc := hT.cross_new
            rw [h1, ← e] at hc
            exact hQv.not_cross_next a hc
        · intro d hd hb
          rw [e3] at hd
          rw [e3, e4] at hb
          rcases hT.cross_old t d hd with c | ⟨e, -⟩ | ⟨-, e⟩
          · exact hQv.before_asymm hd cts hb (h5 d c)
          · exact hne e.symm
          · rw [e] at hb
            exact hQv.before_irrefl _ _ hb
      · refine hQ.nxt_eq_of_adjacent hQv ?_ ?_ ?_
        · rw [e3, (hve h hh).1, h2]
        · rw [(hve h hh).1, (hve h hh).2, e4, h2]
          exact (h5 h (h2 ▸ ce)).2 hh
        · intro d hd hb1 hb2
          rw [(hve h hh).1] at hd
          rw [(hve h hh).1, (hve h hh).2] at hb1
          rw [(hve h hh).1, e4] at hb2
          rcases hT.cross_old _ d hd with c | ⟨e, -⟩ | ⟨-, e⟩
          · have hd' : thr d := (h5 d (h2 ▸ c)).1 (h2 ▸ hb2)
            rcases hall' d hd' with rfl | b1
            · exact hQv.before_irrefl _ _ hb1
            · exact hQv.before_asymm (hT.cross _ _ ce) hd hb1
                ((hT.before_second hPv c ce).1 ((hT.nested h d hh hd').1 b1))
          · exact hne (h2.symm.trans e).symm
          · rw [e] at hb2
            exact hQv.before_irrefl _ _ hb2

/-- **A threaded loop of a pattern is a threaded kink of its code.**  Let `G` and `G'` be the
codes of two valid patterns that differ by a threaded loop.  Then the new crossing is a threaded
kink of `G'`, whose through strands are the through edges of the loop, and `G` is the code `G'`
with the new crossing removed and with the two passages of every through strand exchanged, read
on the old crossings. -/
theorem exists_isThreadedKink_of_threaded [Finite K] [NeZero m] [DecidableEq C']
    (hP : PatternCode P θ G edge) (hQ : PatternCode Q θ' G' edge')
    (hPv : P.IsValid (cyclicNext K m)) (hQv : Q.IsValid (cyclicNext K m))
    (hT : P.Threaded (cyclicNext K m) Q s t a thr) :
    ∃ (X : C') (b : Bool) (l : List ((C' × Bool) × (C' × Bool))) (f : C → C'),
      G'.IsThreadedKink X b l ∧ G.Embeds ((G'.kill X).conj (GaussCode.threadSwap l)) f ∧
        (∀ c, c = X ↔ ∀ c₀, f c₀ ≠ c) ∧ ∀ c β, edge' (f c) β = edge c β := by
  classical
  obtain ⟨⟨X, b⟩, hX1, hX2⟩ := hQ.exists_passage hQv hT.cross_new
  have hX1' : edge' X b = s := hX1
  have hX2' : edge' X (!b) = t := hX2
  have hne : Nonempty (C' × Bool) := ⟨(X, b)⟩
  choose! vg hvg using fun (h : K × ZMod m) (hh : thr h) =>
    hQ.exists_passage hQv (hT.cross _ _ (hT.thr_cross h hh).1)
  choose! ve hve using fun (h : K × ZMod m) (hh : thr h) =>
    hQ.exists_passage hQv (hT.cross _ _ (hT.thr_cross h hh).2)
  -- the through edges in their order along the first edge of the loop
  obtain ⟨hs, hsort, hmem⟩ := exists_list_pairwise_lt (Set.toFinite {h | thr h})
    (fun h => θ a h) (fun x hx y hy e =>
      hP.param_injective hPv (hT.thr_cross x hx).1 (hT.thr_cross y hy).1 e)
  have hmem' : ∀ x, x ∈ hs ↔ thr x := hmem
  have hsort' : hs.Pairwise fun x y => P.before a x y :=
    hsort.imp_of_mem fun {x y} hx hy hxy => (hP.before_iff a x y
      (hT.thr_cross x ((hmem' x).1 hx)).1 (hT.thr_cross y ((hmem' y).1 hy)).1).2 hxy
  have hnd : hs.Nodup := hsort.imp fun {x y} hxy e => by
    rw [e] at hxy
    exact lt_irrefl _ hxy
  have hndX := nodup_of_threaded hPv hT hX1' hX2' hvg hve hs (fun x hx => (hmem' x).1 hx) hnd
  -- the old crossings
  obtain ⟨f, hf⟩ := hP.exists_map hQ fun a' b' h1 h2 =>
    ⟨hT.cross _ _ h1, (hT.over_iff _ _ h1).1 h2⟩
  have hrange : ∀ c, c ≠ X → ∃ c₀, f c₀ = c := by
    intro c hc
    rcases hT.cross_old _ _ (hQ.cross c) with c1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨c₀, h3, h4⟩ := hP.exists_crossing _ _ c1 ((hT.over_iff _ _ c1).2 (hQ.over c))
      exact ⟨c₀, hQ.injective _ _ (by rw [hf, h3]) (by rw [hf, h4])⟩
    · exact absurd (congrArg Prod.fst (hQ.passage_ext hQv (q := (c, true)) (q' := (X, b))
        (h1.trans hX1'.symm) (h2.trans hX2'.symm))) hc
    · exact absurd (congrArg Prod.fst (hQ.passage_ext hQv (q := (c, false)) (q' := (X, b))
        (h2.trans hX1'.symm) (h1.trans hX2'.symm))) hc
  have hfX : ∀ c₀, f c₀ ≠ X := fun c₀ =>
    ne_of_cross_of_threaded hPv hT hX1' hX2' (q := (f c₀, true)) (by
      change P.cross (edge' (f c₀) true) (edge' (f c₀) false)
      rw [hf, hf]
      exact hP.cross c₀)
  -- the exchange of the passages of the through strands
  have hvis := threadSwap_visit hQ hQv hvg hve hs hmem' hndX.of_cons
  have hρX : ∀ β, GaussCode.threadSwap (hs.map fun x => (vg x, ve x)) (X, β) = (X, β) := by
    intro β
    refine GaussCode.threadSwap_apply_of_forall_ne fun p hp => ?_
    have hm := GaussCode.mem_threadCrossings hp
    have hX := (List.nodup_cons.1 hndX).1
    constructor
    · intro e
      have e' : X = p.1.1 := congrArg Prod.fst e
      exact hX (e' ▸ hm.1)
    · intro e
      have e' : X = p.2.1 := congrArg Prod.fst e
      exact hX (e' ▸ hm.2)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = GaussCode.threadSwap (hs.map fun x => (vg x, ve x)) := ⟨_, rfl⟩
  rw [← hρ] at hvis hρX
  have hr_vis : ∀ q : C × Bool,
      edge' (ρ.symm (f q.1, q.2)).1 (ρ.symm (f q.1, q.2)).2 = edge q.1 q.2 ∧
        edge' (ρ.symm (f q.1, q.2)).1 (!(ρ.symm (f q.1, q.2)).2) =
          if thr (edge q.1 q.2) then Equiv.swap a (cyclicNext K m a) (edge q.1 (!q.2))
          else edge q.1 (!q.2) := by
    intro q
    obtain ⟨v1, v2⟩ := hvis (ρ.symm (f q.1, q.2))
    rw [Equiv.apply_symm_apply] at v1 v2
    have v1' : edge q.1 q.2 = edge' (ρ.symm (f q.1, q.2)).1 (ρ.symm (f q.1, q.2)).2 :=
      (hf q.1 q.2).symm.trans v1
    have v2' : edge q.1 (!q.2) =
        if thr (edge q.1 q.2) then Equiv.swap a (cyclicNext K m a)
          (edge' (ρ.symm (f q.1, q.2)).1 (!(ρ.symm (f q.1, q.2)).2))
        else edge' (ρ.symm (f q.1, q.2)).1 (!(ρ.symm (f q.1, q.2)).2) := by
      rw [v1']
      exact (hf q.1 (!q.2)).symm.trans v2
    refine ⟨v1'.symm, ?_⟩
    by_cases hthr : thr (edge q.1 q.2)
    · rw [if_pos hthr] at v2' ⊢
      rw [v2', Equiv.swap_apply_self]
    · rw [if_neg hthr] at v2' ⊢
      exact v2'.symm
  have hr : ∀ q : C × Bool, (ρ.symm (f q.1, q.2)).1 ∉ [X] := by
    intro q hq
    rw [List.mem_singleton] at hq
    have e : ρ.symm (f q.1, q.2) = (X, (ρ.symm (f q.1, q.2)).2) := Prod.ext hq rfl
    have e' := hρX (ρ.symm (f q.1, q.2)).2
    rw [← e, Equiv.apply_symm_apply] at e'
    exact hfX q.1 ((congrArg Prod.fst e').trans hq)
  have hsurj : ∀ c : C' × Bool, c.1 ∉ [X] → ∃ q : C × Bool, ρ.symm (f q.1, q.2) = c := by
    intro c hc
    rw [List.mem_singleton] at hc
    have hy : (ρ c).1 ≠ X := by
      intro e
      have e1 : ρ c = (X, (ρ c).2) := Prod.ext e rfl
      have e2 := hρX (ρ c).2
      rw [← e1] at e2
      exact hc ((congrArg Prod.fst (ρ.injective e2)).symm.trans e)
    obtain ⟨c₀, hc₀⟩ := hrange _ hy
    refine ⟨(c₀, (ρ c).2), ?_⟩
    rw [Equiv.symm_apply_eq]
    exact Prod.ext hc₀ rfl
  obtain ⟨n1, n2⟩ := killList_nxt_map hP hQ hPv hQv (List.nodup_singleton X)
    (fun q => ρ.symm (f q.1, q.2)) hr hsurj
    (fun a' b' => if thr a' then Equiv.swap a (cyclicNext K m a) b' else b')
    (fun q => (hr_vis q).1) (fun q => (hr_vis q).2)
    (fun a' b' b'' h1 h2 => hT.before_swap_iff hPv hQv h1 h2)
  refine ⟨X, b, hs.map fun x => (vg x, ve x), f,
    ⟨isThread_of_threaded hQ hPv hQv hT hX1' hX2' hvg hve hs hmem' hsort', hndX, ?_⟩,
    ⟨hP.map_injective hf, ?_, ?_, ?_⟩, ?_, hf⟩
  · intro p hp
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
    exact isThrough_of_threaded hQ hPv hQv hT hX1' hX2' hvg hve ((hmem' h).1 hh)
  · intro p
    rw [← hρ, GaussCode.conj_nxt_apply]
    change ρ ((G'.killList [X]).nxt (ρ.symm (f p.1, p.2))) = _
    rw [n1 p, Equiv.apply_symm_apply]
  · intro c
    exact hP.sgn_eq_of_left_iff hQ (fun β => hf c β) (hT.left_iff _ _ (hP.cross c))
  · exact n2
  · intro c
    constructor
    · rintro rfl c₀
      exact hfX c₀
    · intro hc
      by_contra hne'
      obtain ⟨c₀, h⟩ := hrange c hne'
      exact hc c₀ h

/-- **Folding an edge back across the edge before it adds a threaded kink.**  Let `G` and `G'` be
the codes of two valid patterns that differ by a fold (`Reidemeister.Pattern.Fold`).  Then the
new crossing is a threaded kink of `G'`, and `G` is the code `G'` with this crossing removed and
with the two passages of every through strand exchanged, read on the old crossings. -/
theorem exists_isThreadedKink_of_fold [Finite K] [NeZero m] [DecidableEq C']
    (hP : PatternCode P θ G edge) (hQ : PatternCode Q θ' G' edge')
    (hPv : P.IsValid (cyclicNext K m)) (hQv : Q.IsValid (cyclicNext K m)) {g : K × ZMod m}
    (hF : P.Fold (cyclicNext K m) Q g) :
    ∃ (X : C') (b : Bool) (l : List ((C' × Bool) × (C' × Bool))) (f : C → C'),
      G'.IsThreadedKink X b l ∧ G.Embeds ((G'.kill X).conj (GaussCode.threadSwap l)) f ∧
        (∀ c, c = X ↔ ∀ c₀, f c₀ ≠ c) ∧ ∀ c β, edge' (f c) β = edge c β :=
  exists_isThreadedKink_of_threaded hP hQ hPv hQv (hF.threaded hPv hQv)

/-- **Folding an edge back across the edge after it adds a threaded kink.**  Let `G` and `G'` be
the codes of two valid patterns that differ by a fold at the start of an edge
(`Reidemeister.Pattern.FoldBack`).  Then the new crossing is a threaded kink of `G'`, and `G` is
the code `G'` with this crossing removed and with the two passages of every through strand
exchanged, read on the old crossings. -/
theorem exists_isThreadedKink_of_foldBack [Finite K] [NeZero m] [DecidableEq C']
    (hP : PatternCode P θ G edge) (hQ : PatternCode Q θ' G' edge')
    (hPv : P.IsValid (cyclicNext K m)) (hQv : Q.IsValid (cyclicNext K m)) {f₀ : K × ZMod m}
    (hF : P.FoldBack (cyclicNext K m) Q f₀) :
    ∃ (X : C') (b : Bool) (l : List ((C' × Bool) × (C' × Bool))) (f : C → C'),
      G'.IsThreadedKink X b l ∧ G.Embeds ((G'.kill X).conj (GaussCode.threadSwap l)) f ∧
        (∀ c, c = X ↔ ∀ c₀, f c₀ ≠ c) ∧ ∀ c β, edge' (f c) β = edge c β :=
  exists_isThreadedKink_of_threaded hP hQ hPv hQv (hF.threaded hPv hQv)

end PatternCode

end Reidemeister
