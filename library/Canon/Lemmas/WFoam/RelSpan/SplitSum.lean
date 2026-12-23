import Canon.Lemmas.WFoam.RelSpan.Basic

/-!
# Sums over the distributions of the marks of a word between two copies of its edge

The unzip of an arrow diagram is a sum over the distributions of the marks of the word of the
unzipped edge between its two copies (`WFoamB.ArrowOp.splitWord`). This file gives the rules
for such sums (`WFoamB.ArrowOp.splitSum`): words that start with a wen or with an arrow end,
concatenation, and the word in which an arrow end has been moved next to another one, before
it or after it (`WFoamB.ArrowOp.splitSum_reF_sub`): the terms in which the two ends go to
different copies do not depend on the side, so the difference of the two sums is the sum of the
differences in which both ends lie on one copy.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace ArrowOp

variable {M : Type*}

/-! ### The letters that replace a mark -/

/-- The mark that is moved is removed from its place. -/
theorem reF_self (m m' : Mark) (β : Bool) : reF m m' β m = [] := if_pos rfl

/-- The mark next to which `m` is moved is replaced by the two marks, in their order. -/
theorem reF_right {m m' : Mark} (h : m' ≠ m) (β : Bool) :
    reF m m' β m' = if β then [m, m'] else [m', m] := by
  unfold reF
  rw [if_neg h, if_pos rfl]

/-- The other marks are kept. -/
theorem reF_of_ne {m m' z : Mark} (h1 : z ≠ m) (h2 : z ≠ m') (β : Bool) :
    reF m m' β z = [z] := by
  unfold reF
  rw [if_neg h1, if_neg h2]

/-- The removal of the mark `m` removes `m`. -/
theorem rmF_self (m : Mark) : rmF m m = [] := if_pos rfl

/-- The removal of the mark `m` keeps the other marks. -/
theorem rmF_of_ne {m z : Mark} (h : z ≠ m) : rmF m z = [z] := if_neg h

/-- A word without the marks `m` and `m'` is not changed when `m` is moved next to `m'`. -/
theorem flatMap_reF_of_not_mem {m m' : Mark} (β : Bool) {a : List Mark} (h1 : m ∉ a)
    (h2 : m' ∉ a) : a.flatMap (reF m m' β) = a := by
  induction a with
  | nil => rfl
  | cons z t ih =>
    rw [List.mem_cons, not_or] at h1 h2
    rw [List.flatMap_cons, ih h1.2 h2.2, reF_of_ne (Ne.symm h1.1) (Ne.symm h2.1)]
    rfl

/-- The mark `m` does not occur in a word from which it is removed. -/
theorem not_mem_flatMap_rmF (m : Mark) (w : List Mark) : m ∉ w.flatMap (rmF m) := by
  rw [flatMap_rmF]
  intro h
  simpa using (List.mem_filter.1 h).2

/-- The other marks of a word from which `m` is removed are those of the word. -/
theorem mem_flatMap_rmF_iff {m x : Mark} (h : x ≠ m) (w : List Mark) :
    x ∈ w.flatMap (rmF m) ↔ x ∈ w := by
  rw [flatMap_rmF, List.mem_filter]
  simp [h]

/-! ### The distributions of a word that starts with a given mark -/

/-- In a distribution of a word that starts with a wen, both copies start with the wen. -/
theorem mem_splitWord_cons_wen {t : List Mark} {p : List Mark × List Mark} :
    p ∈ splitWord (Mark.wen :: t) ↔
      ∃ q ∈ splitWord t, p = (Mark.wen :: q.1, Mark.wen :: q.2) := by
  rw [splitWord_cons_wen, List.mem_map]
  exact exists_congr fun q => and_congr_right fun _ => eq_comm

/-- In a distribution of a word that starts with an arrow end, the arrow end goes to one of the
two copies. -/
theorem mem_splitWord_cons_of_ne {x : Mark} (hx : x ≠ Mark.wen) {t : List Mark}
    {p : List Mark × List Mark} :
    p ∈ splitWord (x :: t) ↔
      ∃ q ∈ splitWord t, p = (x :: q.1, q.2) ∨ p = (q.1, x :: q.2) := by
  rw [splitWord_cons_of_ne hx, List.mem_flatMap]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- A distribution of the word without the mark `m` gives a distribution of the word in which
`m` is moved next to `m'`: the mark `m` goes to the copy of `m'`. -/
theorem mem_splitWord_flatMap_reF {m m' : Mark} (hm : m ≠ Mark.wen) (hm' : m' ≠ Mark.wen)
    (hne : m ≠ m') (β : Bool) {w : List Mark} {p : List Mark × List Mark}
    (hp : p ∈ splitWord (w.flatMap (rmF m))) :
    (p.1.flatMap (reF m m' β), p.2.flatMap (reF m m' β)) ∈
      splitWord (w.flatMap (reF m m' β)) := by
  induction w generalizing p with
  | nil =>
    simp only [List.flatMap_nil, splitWord, List.mem_singleton] at hp ⊢
    subst hp
    rfl
  | cons z t ih =>
    rw [List.flatMap_cons] at hp ⊢
    by_cases hz : z = m
    · subst hz
      rw [rmF_self, List.nil_append] at hp
      rw [reF_self, List.nil_append]
      exact ih hp
    · rw [rmF_of_ne hz, List.singleton_append] at hp
      by_cases hz' : z = m'
      · subst hz'
        rw [reF_right hz]
        obtain ⟨q, hq, rfl | rfl⟩ := (mem_splitWord_cons_of_ne hm').1 hp
        · cases β
          · exact (mem_splitWord_cons_of_ne hm').2 ⟨_, (mem_splitWord_cons_of_ne hm).2
              ⟨_, ih hq, Or.inl rfl⟩, Or.inl (by
                simp only [List.flatMap_cons, reF_right hz]
                rfl)⟩
          · exact (mem_splitWord_cons_of_ne hm).2 ⟨_, (mem_splitWord_cons_of_ne hm').2
              ⟨_, ih hq, Or.inl rfl⟩, Or.inl (by
                simp only [List.flatMap_cons, reF_right hz]
                rfl)⟩
        · cases β
          · exact (mem_splitWord_cons_of_ne hm').2 ⟨_, (mem_splitWord_cons_of_ne hm).2
              ⟨_, ih hq, Or.inr rfl⟩, Or.inr (by
                simp only [List.flatMap_cons, reF_right hz]
                rfl)⟩
          · exact (mem_splitWord_cons_of_ne hm).2 ⟨_, (mem_splitWord_cons_of_ne hm').2
              ⟨_, ih hq, Or.inr rfl⟩, Or.inr (by
                simp only [List.flatMap_cons, reF_right hz]
                rfl)⟩
      · rw [reF_of_ne hz hz', List.singleton_append]
        by_cases hw : z = Mark.wen
        · subst hw
          obtain ⟨q, hq, rfl⟩ := mem_splitWord_cons_wen.1 hp
          exact mem_splitWord_cons_wen.2 ⟨_, ih hq, by
            simp only [List.flatMap_cons, reF_of_ne hz hz']
            rfl⟩
        · obtain ⟨q, hq, rfl | rfl⟩ := (mem_splitWord_cons_of_ne hw).1 hp
          · exact (mem_splitWord_cons_of_ne hw).2 ⟨_, ih hq, Or.inl (by
              simp only [List.flatMap_cons, reF_of_ne hz hz']
              rfl)⟩
          · exact (mem_splitWord_cons_of_ne hw).2 ⟨_, ih hq, Or.inr (by
              simp only [List.flatMap_cons, reF_of_ne hz hz']
              rfl)⟩

/-- The distributions of a word whose arrows are renumbered are the distributions of the word,
renumbered. -/
theorem splitWord_map (f : ℕ → ℕ) (w : List Mark) :
    splitWord (w.map (Mark.map f)) =
      (splitWord w).map fun p => (p.1.map (Mark.map f), p.2.map (Mark.map f)) := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    by_cases hx : x = Mark.wen
    · subst hx
      change splitWord (Mark.wen :: t.map (Mark.map f)) = _
      rw [splitWord_cons_wen, splitWord_cons_wen, ih, List.map_map, List.map_map]
      rfl
    · have hx' : Mark.map f x ≠ Mark.wen := fun h => hx ((mark_map_eq_wen f x).1 h)
      rw [List.map_cons, splitWord_cons_of_ne hx', splitWord_cons_of_ne hx, ih,
        List.flatMap_map, List.map_flatMap]
      rfl

/-! ### Sums over the distributions -/

section Monoid

variable [AddCommMonoid M]

/-- The sum of `F wi wo` over the distributions `(wi, wo)` of the marks of the word `w` between
two copies of its edge. -/
def splitSum (F : List Mark → List Mark → M) (w : List Mark) : M :=
  ((splitWord w).map fun p => F p.1 p.2).sum

/-- The sum over the distributions of the empty word has one term. -/
theorem splitSum_nil (F : List Mark → List Mark → M) : splitSum F [] = F [] [] := by
  simp [splitSum, splitWord]

/-- The sum over the distributions of a word that starts with a wen: the wen goes to both
copies. -/
theorem splitSum_cons_wen (F : List Mark → List Mark → M) (w : List Mark) :
    splitSum F (Mark.wen :: w) = splitSum (fun a b => F (Mark.wen :: a) (Mark.wen :: b)) w := by
  unfold splitSum
  rw [splitWord_cons_wen, List.map_map]
  rfl

/-- The sum over the distributions of a word that starts with an arrow end: the arrow end goes
to the first copy or to the second. -/
theorem splitSum_cons {x : Mark} (hx : x ≠ Mark.wen) (F : List Mark → List Mark → M)
    (w : List Mark) :
    splitSum F (x :: w) = splitSum (fun a b => F (x :: a) b) w +
      splitSum (fun a b => F a (x :: b)) w := by
  unfold splitSum
  rw [splitWord_cons_of_ne hx]
  exact sum_map_flatMap_cons x (splitWord w) fun p => F p.1 p.2

/-- Sums over the distributions of a word with equal terms are equal. -/
theorem splitSum_congr {F G : List Mark → List Mark → M} {w : List Mark}
    (h : ∀ p ∈ splitWord w, F p.1 p.2 = G p.1 p.2) : splitSum F w = splitSum G w := by
  unfold splitSum
  exact congrArg List.sum (List.map_congr_left h)

/-- The sum over the distributions of a word is additive in its terms. -/
theorem splitSum_add (F G : List Mark → List Mark → M) (w : List Mark) :
    splitSum (fun a b => F a b + G a b) w = splitSum F w + splitSum G w := by
  unfold splitSum
  exact List.sum_map_add

/-- The sum over the distributions of a concatenation. -/
theorem splitSum_append (F : List Mark → List Mark → M) (u v : List Mark) :
    splitSum F (u ++ v) =
      splitSum (fun a b => splitSum (fun a' b' => F (a ++ a') (b ++ b')) v) u := by
  induction u generalizing F with
  | nil => rw [List.nil_append, splitSum_nil]; rfl
  | cons x u ih =>
    by_cases hx : x = Mark.wen
    · subst hx
      rw [List.cons_append, splitSum_cons_wen, splitSum_cons_wen, ih]
      rfl
    · rw [List.cons_append, splitSum_cons hx, splitSum_cons hx, ih, ih]
      rfl

/-- The sum over the distributions of a word whose arrows are renumbered. -/
theorem splitSum_map (f : ℕ → ℕ) (F : List Mark → List Mark → M) (w : List Mark) :
    splitSum F (w.map (Mark.map f)) =
      splitSum (fun a b => F (a.map (Mark.map f)) (b.map (Mark.map f))) w := by
  unfold splitSum
  rw [splitWord_map, List.map_map]
  rfl

/-- A multiple of a sum over the distributions of a word. -/
theorem smul_splitSum {R : Type*} [Semiring R] [Module R M] (r : R)
    (F : List Mark → List Mark → M) (w : List Mark) :
    r • splitSum F w = splitSum (fun a b => r • F a b) w := by
  unfold splitSum
  rw [List.smul_sum, List.map_map]
  rfl

/-- A sum over the distributions of a word lies in an additive submonoid as soon as its terms
do. -/
theorem splitSum_mem {S : Type*} [SetLike S M] [AddSubmonoidClass S M] {s : S}
    {F : List Mark → List Mark → M} {w : List Mark}
    (h : ∀ p ∈ splitWord w, F p.1 p.2 ∈ s) : splitSum F w ∈ s := by
  unfold splitSum
  refine list_sum_mem fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact h p hp

end Monoid

section Group

variable [AddCommGroup M]

/-- The sum over the distributions of a word, of differences. -/
theorem splitSum_sub (F G : List Mark → List Mark → M) (w : List Mark) :
    splitSum (fun a b => F a b - G a b) w = splitSum F w - splitSum G w := by
  unfold splitSum
  induction splitWord w with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    abel

/-- An arrow end `m` moved next to another end `m'` of the word, before it or after it: the
difference of the two sums over the distributions is the sum, over the distributions of the
word without `m`, of the differences in which `m` lies next to `m'` on its copy. The terms in
which the two ends lie on different copies cancel, as they do not depend on the side. -/
theorem splitSum_reF_sub {m m' : Mark} (hm : m ≠ Mark.wen) (hm' : m' ≠ Mark.wen)
    (hne : m ≠ m') (H : Bool → List Mark → List Mark → M) {w : List Mark}
    (hw : w.count m' ≤ 1) (hH : m' ∈ w → ∀ a b, H true a b = H false a b) :
    splitSum (H true) (w.flatMap (reF m m' true)) -
        splitSum (H false) (w.flatMap (reF m m' false)) =
      splitSum (fun a b => H true (a.flatMap (reF m m' true)) (b.flatMap (reF m m' true)) -
        H false (a.flatMap (reF m m' false)) (b.flatMap (reF m m' false)))
        (w.flatMap (rmF m)) := by
  induction w generalizing H with
  | nil =>
    simp only [List.flatMap_nil, splitSum_nil]
  | cons z t ih =>
    have hH' : m' ∈ t → ∀ a b, H true a b = H false a b := fun h =>
      hH (List.mem_cons_of_mem _ h)
    simp only [List.flatMap_cons]
    by_cases hz : z = m
    · subst hz
      have ht : t.count m' ≤ 1 := by
        rw [List.count_cons_of_ne hne] at hw
        exact hw
      rw [rmF_self, reF_self, reF_self, List.nil_append, List.nil_append, List.nil_append]
      exact ih H ht hH'
    · rw [rmF_of_ne hz, List.singleton_append]
      by_cases hz' : z = m'
      · subst hz'
        have ht : z ∉ t := fun h => by
          have h1 : 0 < t.count z := List.count_pos_iff.2 h
          rw [List.count_cons_self] at hw
          omega
        have hE : ∀ a b, H true a b = H false a b := hH List.mem_cons_self
        have e1 : ∀ β, t.flatMap (reF m z β) = t.flatMap (rmF m) := fun β => by
          refine List.flatMap_congr fun x hx => ?_
          by_cases hxm : x = m
          · rw [hxm, reF_self, rmF_self]
          · rw [reF_of_ne hxm (fun h : x = z => ht (h ▸ hx)), rmF_of_ne hxm]
        have e2 : ∀ (β : Bool) (p : List Mark × List Mark),
            p ∈ splitWord (t.flatMap (rmF m)) →
            p.1.flatMap (reF m z β) = p.1 ∧ p.2.flatMap (reF m z β) = p.2 := fun β p hp => by
          have hmem := mem_of_mem_splitWord hp
          have n1 : ∀ x, x ∈ p.1 ∨ x ∈ p.2 → x ≠ m ∧ x ≠ z := fun x hx => by
            have hx' := (hmem x).1 hx
            refine ⟨fun h => not_mem_flatMap_rmF m t (h ▸ hx'), fun h => ht ?_⟩
            rw [h] at hx'
            exact (mem_flatMap_rmF_iff (Ne.symm hne) t).1 hx'
          exact ⟨flatMap_reF_of_not_mem β (fun h => (n1 m (Or.inl h)).1 rfl)
              (fun h => (n1 z (Or.inl h)).2 rfl),
            flatMap_reF_of_not_mem β (fun h => (n1 m (Or.inr h)).1 rfl)
              (fun h => (n1 z (Or.inr h)).2 rfl)⟩
        rw [reF_right hz, reF_right hz, e1, e1]
        simp only [if_true, Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
        rw [splitSum_cons hm, splitSum_cons hm', splitSum_cons hm', splitSum_cons hm',
          splitSum_cons hm, splitSum_cons hm, splitSum_cons hm']
        have r1 : splitSum (fun a b => H true ((z :: a).flatMap (reF m z true))
              (b.flatMap (reF m z true)) - H false ((z :: a).flatMap (reF m z false))
              (b.flatMap (reF m z false))) (t.flatMap (rmF m)) =
            splitSum (fun a b => H false (m :: z :: a) b - H false (z :: m :: a) b)
              (t.flatMap (rmF m)) := by
          refine splitSum_congr fun p hp => ?_
          simp only [List.flatMap_cons, reF_right hz, (e2 true p hp).1, (e2 true p hp).2,
            (e2 false p hp).1, (e2 false p hp).2, hE]
          rfl
        have r2 : splitSum (fun a b => H true (a.flatMap (reF m z true))
              ((z :: b).flatMap (reF m z true)) - H false (a.flatMap (reF m z false))
              ((z :: b).flatMap (reF m z false))) (t.flatMap (rmF m)) =
            splitSum (fun a b => H false a (m :: z :: b) - H false a (z :: m :: b))
              (t.flatMap (rmF m)) := by
          refine splitSum_congr fun p hp => ?_
          simp only [List.flatMap_cons, reF_right hz, (e2 true p hp).1, (e2 true p hp).2,
            (e2 false p hp).1, (e2 false p hp).2, hE]
          rfl
        rw [r1, r2, splitSum_sub, splitSum_sub]
        simp only [hE]
        abel
      · have ht : t.count m' ≤ 1 := by
          rw [List.count_cons_of_ne hz'] at hw
          exact hw
        rw [reF_of_ne hz hz', reF_of_ne hz hz', List.singleton_append, List.singleton_append]
        by_cases hwen : z = Mark.wen
        · subst hwen
          rw [splitSum_cons_wen, splitSum_cons_wen, splitSum_cons_wen,
            ih (fun β a b => H β (Mark.wen :: a) (Mark.wen :: b)) ht fun h a b => hH' h _ _]
          refine splitSum_congr fun p _ => ?_
          simp only [List.flatMap_cons, reF_of_ne hz hz']
          rfl
        · rw [splitSum_cons hwen, splitSum_cons hwen, splitSum_cons hwen,
            add_sub_add_comm, ih (fun β a b => H β (z :: a) b) ht fun h a b => hH' h _ _,
            ih (fun β a b => H β a (z :: b)) ht fun h a b => hH' h _ _]
          congr 1
          · refine splitSum_congr fun p _ => ?_
            simp only [List.flatMap_cons, reF_of_ne hz hz']
            rfl
          · refine splitSum_congr fun p _ => ?_
            simp only [List.flatMap_cons, reF_of_ne hz hz']
            rfl

end Group

end ArrowOp

end WFoamB
