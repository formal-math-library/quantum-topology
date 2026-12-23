import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.List.Chain
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycles filled by triangles along a descent

A graph is given by a relation `R`, and a relation `P` says which vertices are in general
position. Two lists of vertices are triangle homotopic when they differ by repetitions and by short
cuts across triangles. Suppose that of every finite chain in general position which is not near a
base vertex some vertex can be traded, between any two of its neighbours in the chain, for two
lower ones in general position to the chain. Then vertices are joined to the base vertex and
cycles are filled by triangles: this is the combinatorial half of a surgery flow.

## Main results

* `Canon.exists_isChain_of_descent`: vertices are joined to the base vertex;
* `Canon.isTriangleHomotopic_of_descent`: cycles are filled by triangles.
-/

namespace Canon

open Relation

variable {V : Type*} (R : V → V → Prop)

/-- A repetition is dropped, or the middle corner of a triangle is cut. -/
def IsTriangleMove (p q : List V) : Prop :=
  ∃ u v : List V, (∃ a, p = u ++ a :: a :: v ∧ q = u ++ a :: v) ∨
    ∃ a b c, R a b ∧ R b c ∧ R a c ∧ p = u ++ a :: b :: c :: v ∧ q = u ++ a :: c :: v

/-- Homotopy of lists of vertices across triangles. -/
def IsTriangleHomotopic : List V → List V → Prop := EqvGen (IsTriangleMove R)

variable {R}

namespace IsTriangleHomotopic

theorem refl (p : List V) : IsTriangleHomotopic R p p := EqvGen.refl p

theorem symm {p q : List V} (h : IsTriangleHomotopic R p q) : IsTriangleHomotopic R q p :=
  EqvGen.symm _ _ h

theorem trans {p q r : List V} (h : IsTriangleHomotopic R p q) (h' : IsTriangleHomotopic R q r) :
    IsTriangleHomotopic R p r :=
  EqvGen.trans _ _ _ h h'

theorem dup (u v : List V) (a : V) :
    IsTriangleHomotopic R (u ++ a :: a :: v) (u ++ a :: v) :=
  EqvGen.rel _ _ ⟨u, v, .inl ⟨a, rfl, rfl⟩⟩

theorem cut (u v : List V) {a b c : V} (hab : R a b) (hbc : R b c) (hac : R a c) :
    IsTriangleHomotopic R (u ++ a :: b :: c :: v) (u ++ a :: c :: v) :=
  EqvGen.rel _ _ ⟨u, v, .inr ⟨a, b, c, hab, hbc, hac, rfl, rfl⟩⟩

/-- A homotopy takes place within any longer list. -/
theorem context (u v : List V) {p q : List V} (h : IsTriangleHomotopic R p q) :
    IsTriangleHomotopic R (u ++ p ++ v) (u ++ q ++ v) := by
  induction h with
  | rel p q h =>
    refine EqvGen.rel _ _ ?_
    obtain ⟨s, t, ⟨a, rfl, rfl⟩ | ⟨a, b, c, h1, h2, h3, rfl, rfl⟩⟩ := h
    · exact ⟨u ++ s, t ++ v, .inl ⟨a, by simp, by simp⟩⟩
    · exact ⟨u ++ s, t ++ v, .inr ⟨a, b, c, h1, h2, h3, by simp, by simp⟩⟩
  | refl p => exact EqvGen.refl _
  | symm p q _ ih => exact symm ih
  | trans p q r _ _ ih ih' => exact trans ih ih'

/-- A cycle of neighbours of one vertex collapses. -/
theorem cone (hrefl : ∀ a, R a a) (hsymm : ∀ {a b}, R a b → R b a) {o : V} :
    ∀ (x : V) (l : List V), (x :: l).IsChain R → (∀ a ∈ x :: l, R o a) →
      IsTriangleHomotopic R (x :: l) [x, o, (x :: l).getLast (by simp)] := by
  intro x l
  induction l generalizing x with
  | nil =>
    intro _ ho
    simpa using ((cut [] [] (hsymm (ho x (by simp))) (ho x (by simp)) (hrefl x)).trans
      (dup [] [] x)).symm
  | cons b t ih =>
    intro hc ho
    rw [List.isChain_cons_cons] at hc
    have h := (ih b hc.2 fun a ha => ho a (by simp [ha])).context [x] []
    simp only [List.cons_append, List.nil_append, List.append_nil] at h
    rw [List.getLast_cons (by simp)]
    exact h.trans (cut [] [_] hc.1 (hsymm (ho b (by simp))) (hsymm (ho x (by simp))))

end IsTriangleHomotopic

section Descent

variable {P : V → V → Prop} (hrefl : ∀ a, R a a) (hsymm : ∀ {a b}, R a b → R b a)
  (hPrefl : ∀ a, P a a) (hPsymm : ∀ {a b}, P a b → P b a)
  {S : Set V} (μ : V → ℕ) {o : V} (hzero : ∀ x ∈ S, μ x ≤ 1 → R o x)
  (hflow : ∀ s : List V, s.IsChain R → (∀ x ∈ s, x ∈ S) → (∀ x ∈ s, ∀ y ∈ s, P x y) →
    (∃ x ∈ s, 1 < μ x) → ∃ z ∈ s, ∀ a ∈ s, ∀ b ∈ s, R a z → R z b →
      ∃ p ∈ S, ∃ q ∈ S, μ p < μ z ∧ μ q < μ z ∧ R z p ∧ R z q ∧ R p q ∧ R a p ∧ R q b ∧
        P p q ∧ ∀ c ∈ s, P p c ∧ P q c)

include hrefl hsymm hPrefl hzero hflow in
/-- A descent joins every vertex to the base vertex. -/
theorem exists_isChain_of_descent (x : V) (hx : x ∈ S) :
    ∃ l : List V, (x :: l).IsChain R ∧ (x :: l).getLast (by simp) = o := by
  induction hn : μ x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h0 : μ x ≤ 1
    · exact ⟨[o], by simpa using hsymm (hzero x hx h0), rfl⟩
    obtain ⟨z, hz, hpq⟩ := hflow [x] (List.isChain_singleton x) (by simpa using hx)
      (by simpa using hPrefl x) ⟨x, by simp, by omega⟩
    rw [List.mem_singleton] at hz
    subst hz
    obtain ⟨p, hp, q, -, hlt, -, hR, -⟩ := hpq z (by simp) z (by simp) (hrefl z) (hrefl z)
    obtain ⟨l, hl, hl'⟩ := ih (μ p) (hn ▸ hlt) p hp rfl
    exact ⟨p :: l, List.isChain_cons_cons.2 ⟨hR, hl⟩, by simpa using hl'⟩

include hPrefl hPsymm in
/-- General position survives the trade of vertices for two others in general position to all. -/
private theorem pairwise_of_new {s t : List V} {p q : V} (hs : ∀ x ∈ s, ∀ y ∈ s, P x y)
    (hpq : P p q) (hps : ∀ c ∈ s, P p c ∧ P q c) (ht : ∀ c ∈ t, c = p ∨ c = q ∨ c ∈ s) :
    ∀ x ∈ t, ∀ y ∈ t, P x y := by
  intro x hx y hy
  rcases ht x hx with rfl | rfl | hx <;> rcases ht y hy with rfl | rfl | hy
  exacts [hPrefl _, hpq, (hps y hy).1, hPsymm hpq, hPrefl _, (hps y hy).2, hPsymm (hps x hx).1,
    hPsymm (hps x hx).2, hs x hx y hy]

private theorem pow_add_pow_lt {i j k : ℕ} (hi : i < k) (hj : j < k) : 3 ^ i + 3 ^ j < 3 ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 : 3 ^ i ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 3 ^ j ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 0 < 3 ^ m := by positivity
  rw [pow_succ]
  omega

include hrefl hsymm hPrefl hPsymm hzero hflow in
/-- A descent fills every cycle by triangles. -/
theorem isTriangleHomotopic_of_descent (x : V) (l : List V) (hc : (x :: l).IsChain R)
    (hlast : (x :: l).getLast (by simp) = x) (hS : ∀ a ∈ x :: l, a ∈ S)
    (hP : ∀ a ∈ x :: l, ∀ b ∈ x :: l, P a b) :
    IsTriangleHomotopic R (x :: l) [x] := by
  induction hn : (l.map (3 ^ μ ·)).sum using Nat.strong_induction_on generalizing x l with
  | h n ih =>
  by_cases hl : l = []
  · subst hl
    exact IsTriangleHomotopic.refl _
  by_cases h0 : ∀ a ∈ x :: l, μ a ≤ 1
  · have hox : R o x := hzero x (hS x (by simp)) (h0 x (by simp))
    refine (IsTriangleHomotopic.cone hrefl hsymm x l hc
      fun a ha => hzero a (hS a ha) (h0 a ha)).trans ?_
    rw [hlast]
    exact (IsTriangleHomotopic.cut [] [] (hsymm hox) hox (hrefl x)).trans
      (IsTriangleHomotopic.dup [] [] x)
  push Not at h0
  obtain ⟨z, hz, hpq⟩ := hflow (x :: l) hc hS hP h0
  have hzl : z ∈ l := by
    rcases List.mem_cons.1 hz with rfl | h
    · cases l with
      | nil => exact absurd rfl hl
      | cons b t =>
        rw [List.getLast_cons (List.cons_ne_nil b t)] at hlast
        exact hlast ▸ List.getLast_mem _
    · exact h
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hzl
  set a := (x :: u).getLast (by simp)
  have ha : a ∈ x :: (u ++ z :: v) := by
    rw [← List.cons_append]
    exact List.mem_append_left _ (List.getLast_mem _)
  rw [← List.cons_append, List.isChain_append] at hc
  have haz : R a z := hc.2.2 a (List.getLast?_eq_some_getLast (by simp)) z rfl
  have hza := haz
  cases v with
  | cons b t =>
    -- an occurrence inside the cycle
    obtain ⟨hzb, hbt⟩ := List.isChain_cons_cons.1 hc.2.1
    obtain ⟨p, hp, q, hq, hlp, hlq, hzp, hzq, hpq', hap, hqb, hPpq, hPs⟩ :=
      hpq a ha b (by simp) haz hzb
    have hnew : IsTriangleHomotopic R (x :: (u ++ z :: b :: t))
        (x :: (u ++ p :: q :: b :: t)) := by
      obtain ⟨w, hw⟩ : ∃ w, x :: u = w ++ [a] := ⟨_, (List.dropLast_append_getLast (by simp)).symm⟩
      have e : ∀ m, x :: (u ++ m) = w ++ a :: m := fun m => by
        rw [← List.cons_append, hw, List.append_assoc, List.singleton_append]
      rw [e, e]
      refine (IsTriangleHomotopic.cut w (b :: t) hap (hsymm hzp) hza).symm.trans ?_
      have h1 := (IsTriangleHomotopic.cut (w ++ [a]) (b :: t) hpq' (hsymm hzq)
        (hsymm hzp)).symm
      have h2 := IsTriangleHomotopic.cut (w ++ [a, p]) t (hsymm hzq) hzb hqb
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2
      exact h1.trans h2
    refine hnew.trans (ih _ ?_ x (u ++ p :: q :: b :: t) ?_ ?_ ?_ ?_ rfl)
    · rw [← hn]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      linarith [pow_add_pow_lt hlp hlq]
    · rw [← List.cons_append, List.isChain_append]
      refine ⟨hc.1, List.isChain_cons_cons.2 ⟨hpq', List.isChain_cons_cons.2 ⟨hqb, hbt⟩⟩, ?_⟩
      intro a' ha' c hc'
      obtain rfl : a' = a := by
        rw [List.getLast?_eq_some_getLast (by simp)] at ha'
        exact (Option.some.inj ha').symm
      obtain rfl : c = p := (Option.some.inj hc').symm
      exact hap
    · simpa using hlast
    · intro c hc'
      simp only [List.mem_cons, List.mem_append] at hc' hS
      rcases hc' with h | h | rfl | rfl | h | h
      exacts [hS c (.inl h), hS c (.inr (.inl h)), hp, hq, hS c (.inr (.inr (.inr (.inl h)))),
        hS c (.inr (.inr (.inr (.inr h))))]
    · exact pairwise_of_new hPrefl hPsymm hP hPpq hPs fun c hc' => by
        simp only [List.mem_cons, List.mem_append] at hc' ⊢
        tauto
  | nil =>
    -- the base of the cycle
    obtain rfl : z = x := by simpa using hlast
    cases u with
    | nil => exact IsTriangleHomotopic.dup [] [] z
    | cons b t =>
      have hzb : R z b := (List.isChain_cons_cons.1 hc.1).1
      obtain ⟨p, hp, q, hq, hlp, hlq, hzp, hzq, hpq', hap, hqb, hPpq, hPs⟩ :=
        hpq a ha b (by simp) haz hzb
      obtain ⟨w, hw⟩ : ∃ w, z :: b :: t = w ++ [a] :=
        ⟨_, (List.dropLast_append_getLast (by simp)).symm⟩
      have h1 : IsTriangleHomotopic R (z :: (b :: t ++ [z])) (z :: q :: (b :: t ++ [z])) :=
        (IsTriangleHomotopic.cut [] (t ++ [z]) hzq hqb hzb).symm
      have h2 : IsTriangleHomotopic R (z :: q :: (b :: t ++ [z]))
          (z :: q :: (b :: t ++ [p, q, z])) := by
        have hw' : ∀ m, z :: q :: (b :: t ++ m) = z :: q :: w.tail ++ a :: m := fun m => by
          cases w with
          | nil => simp at hw
          | cons w0 w1 =>
            simp only [List.cons_append, List.cons.injEq] at hw
            rw [List.tail_cons, ← List.cons_append, hw.2]
            simp
        rw [hw', hw']
        refine (IsTriangleHomotopic.cut _ [] hap (hsymm hzp) hza).symm.trans ?_
        have h := (IsTriangleHomotopic.cut (z :: q :: w.tail ++ [a]) [] hpq' (hsymm hzq)
          (hsymm hzp)).symm
        simpa using h
      have hcyc : IsTriangleHomotopic R (q :: (b :: t ++ [p, q])) [q] := by
        refine ih _ ?_ q (b :: t ++ [p, q]) ?_ (by simp) ?_ ?_ rfl
        · rw [← hn]
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
            List.map_nil, List.sum_nil]
          linarith [pow_add_pow_lt hlp hlq]
        · refine List.isChain_cons_cons.2 ⟨hqb, ?_⟩
          change ((b :: t) ++ [p, q]).IsChain R
          rw [List.isChain_append]
          refine ⟨(List.isChain_cons_cons.1 hc.1).2, by simpa using hpq', ?_⟩
          intro a' ha' c hc'
          obtain rfl : a' = a := by
            rw [List.getLast?_eq_some_getLast (by simp)] at ha'
            rw [← Option.some.inj ha']
            simp [a]
          obtain rfl : c = p := (Option.some.inj hc').symm
          exact hap
        · intro c hc'
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc' hS
          rcases hc' with rfl | (h | h) | rfl | rfl
          exacts [hq, hS c (.inr (.inl (.inl h))), hS c (.inr (.inl (.inr h))), hp, hq]
        · exact pairwise_of_new hPrefl hPsymm hP hPpq hPs fun c hc' => by
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc' ⊢
            tauto
      have h3 := hcyc.context [z] [z]
      simp only [List.cons_append, List.nil_append, List.append_assoc] at h3 h1 h2 ⊢
      refine h1.trans (h2.trans (h3.trans ?_))
      exact (IsTriangleHomotopic.cut [] [] hzq (hsymm hzq) (hrefl z)).trans
        (IsTriangleHomotopic.dup [] [] z)

end Descent

end Canon
