import Canon.Lemmas.Quantum.Wire.Classical

/-!
# Straight-line reversible programs

A reversible program that computes Boolean functions into fresh wires is a list of assignments.
An assignment `(c, terms)` is a target wire `c` and a list of terms, each term a list of control
wires; it stands for the controlled negations of `c` by the wires of each term, so that a target
that held `false` receives the exclusive or, over the terms, of the conjunctions of the control
wires.

* `Quantum.Wire.assignOps`: the controlled negations of an assignment.
* `Quantum.Wire.termsVal`: the value of a list of terms on given values of the wires.
* `Quantum.Wire.runOps_flatMap_assignOps`: if the targets increase along the list, every control
  wire is less than the target of its assignment, and the targets hold `false` at the start, then
  the program changes no other wire and leaves on each target the value of its terms on the final
  values of the wires. So the final values solve the equations that the assignments write.
* `Quantum.Wire.termsVal_map_range`: the value of a family of terms of which at most one holds.
* `Quantum.Wire.pairwise_flatMap_range`, `Quantum.Wire.assignOps_valid`: the targets of blocks
  of assignments that lie in consecutive intervals increase, and the controlled negations of the
  assignments are valid members of a program on `n` wires.
-/

namespace Quantum

namespace Wire

/-- The program of an assignment `(c, terms)`: for each term, a list of control wires, the
negation of the target wire `c` controlled by the wires of the term. -/
def assignOps (a : ℕ × List (List ℕ)) : List (List ℕ) :=
  a.2.map fun ctl => ctl ++ [a.1]

/-- The value of a list of terms on the values `s` of the wires: the exclusive or, over the
terms, of the conjunction of the values of the wires of the term. -/
def termsVal (terms : List (List ℕ)) (s : ℕ → Bool) : Bool :=
  terms.foldr (fun ctl acc => xor (ctl.all s) acc) false

/-- The empty list of terms has the value `false`. -/
@[simp]
theorem termsVal_nil (s : ℕ → Bool) : termsVal [] s = false :=
  rfl

/-- The value of a list of terms: the exclusive or of the conjunction of the wires of the first
term and the value of the other terms. -/
@[simp]
theorem termsVal_cons (ctl : List ℕ) (terms : List (List ℕ)) (s : ℕ → Bool) :
    termsVal (ctl :: terms) s = xor (ctl.all s) (termsVal terms s) :=
  rfl

/-- The value of a list of terms depends only on the values of the wires of the terms. -/
theorem termsVal_congr {terms : List (List ℕ)} {s t : ℕ → Bool}
    (h : ∀ ctl ∈ terms, ∀ i ∈ ctl, s i = t i) : termsVal terms s = termsVal terms t := by
  induction terms with
  | nil => rfl
  | cons ctl terms ih =>
    rw [termsVal_cons, termsVal_cons, ih fun c hc => h c (List.mem_cons_of_mem _ hc)]
    congr 1
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun i hi => by rw [h ctl List.mem_cons_self i hi]

/-- The value of a concatenation of lists of terms. -/
theorem termsVal_append (terms terms' : List (List ℕ)) (s : ℕ → Bool) :
    termsVal (terms ++ terms') s = xor (termsVal terms s) (termsVal terms' s) := by
  induction terms with
  | nil => simp
  | cons ctl terms ih => rw [List.cons_append, termsVal_cons, termsVal_cons, ih, Bool.xor_assoc]

/-- The value of a family of terms of which at most one holds: if the `i`-th term holds exactly
when `P i`, and `P` holds for at most one `i < n`, then the exclusive or of the terms tells
whether `P` holds for some `i < n`. -/
theorem termsVal_map_range (n : ℕ) (g : ℕ → List ℕ) (s : ℕ → Bool) (P : ℕ → Prop)
    [DecidablePred P] (hg : ∀ i < n, (g i).all s = decide (P i))
    (huniq : ∀ i < n, ∀ j < n, P i → P j → i = j) :
    termsVal ((List.range n).map g) s = decide (∃ i < n, P i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, termsVal_append,
      ih (fun i hi => hg i (Nat.lt_succ_of_lt hi))
        (fun i hi j hj => huniq i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)),
      List.map_singleton, termsVal_cons, termsVal_nil, Bool.xor_false, hg n (Nat.lt_succ_self n)]
    by_cases hn : P n
    · have hnone : ¬∃ i < n, P i := fun ⟨i, hi, hP⟩ =>
        absurd (huniq i (Nat.lt_succ_of_lt hi) n (Nat.lt_succ_self n) hP hn) hi.ne
      have hsome : ∃ i < n + 1, P i := ⟨n, Nat.lt_succ_self n, hn⟩
      rw [decide_eq_true hn, decide_eq_false hnone, decide_eq_true hsome]
      rfl
    · have hiff : (∃ i < n + 1, P i) ↔ ∃ i < n, P i := by
        constructor
        · rintro ⟨i, hi, hP⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
          · exact ⟨i, h, hP⟩
          · exact absurd (h ▸ hP) hn
        · rintro ⟨i, hi, hP⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, hP⟩
      rw [decide_eq_false hn, Bool.xor_false, decide_eq_decide.2 hiff]

/-- A controlled negation written as its controls followed by its target. -/
theorem applyOp_append_singleton (ctl : List ℕ) (c : ℕ) (s : ℕ → Bool) :
    applyOp (ctl ++ [c]) s = Function.update s c (xor (s c) (ctl.all s)) := by
  simp [applyOp]

/-- The program of one assignment whose target is not among its controls: the target takes the
exclusive or of its value and the value of the terms, and no other wire changes. -/
theorem runOps_assignOps (a : ℕ × List (List ℕ)) (s : ℕ → Bool)
    (hctl : ∀ ctl ∈ a.2, ∀ i ∈ ctl, i ≠ a.1) :
    runOps (assignOps a) s = Function.update s a.1 (xor (s a.1) (termsVal a.2 s)) := by
  obtain ⟨c, terms⟩ := a
  simp only [assignOps] at *
  induction terms generalizing s with
  | nil => simp
  | cons ctl terms ih =>
    rw [List.map_cons, runOps_cons, ih _ fun c' hc' => hctl c' (List.mem_cons_of_mem _ hc'),
      applyOp_append_singleton, termsVal_cons]
    have h1 : termsVal terms (Function.update s c (xor (s c) (ctl.all s))) = termsVal terms s :=
      termsVal_congr fun c' hc' i hi =>
        Function.update_of_ne (hctl c' (List.mem_cons_of_mem _ hc') i hi) _ _
    rw [h1, Function.update_self, Function.update_idem]
    congr 1
    cases s c <;> cases ctl.all s <;> cases termsVal terms s <;> rfl

/-- **Straight-line programs.** Let the targets of a list of assignments increase along the
list, let every control wire of an assignment be less than its target, and let the targets hold
`false`. Then the program of the assignments changes no wire that is not a target, and it leaves
on each target the value of its terms on the final values of the wires. -/
theorem runOps_flatMap_assignOps (A : List (ℕ × List (List ℕ))) (s : ℕ → Bool)
    (hsorted : A.Pairwise fun a b => a.1 < b.1)
    (hctl : ∀ a ∈ A, ∀ ctl ∈ a.2, ∀ i ∈ ctl, i < a.1)
    (h0 : ∀ a ∈ A, s a.1 = false) :
    (∀ i, (∀ a ∈ A, a.1 ≠ i) → runOps (A.flatMap assignOps) s i = s i) ∧
      ∀ a ∈ A, runOps (A.flatMap assignOps) s a.1 =
        termsVal a.2 (runOps (A.flatMap assignOps) s) := by
  induction A generalizing s with
  | nil => exact ⟨fun i _ => rfl, fun a ha => absurd ha List.not_mem_nil⟩
  | cons a A ih =>
    rw [List.pairwise_cons] at hsorted
    have hne : ∀ ctl ∈ a.2, ∀ i ∈ ctl, i ≠ a.1 := fun ctl hc i hi =>
      (hctl a List.mem_cons_self ctl hc i hi).ne
    set s₁ := runOps (assignOps a) s with hs₁
    have hs₁' : s₁ = Function.update s a.1 (termsVal a.2 s) := by
      rw [hs₁, runOps_assignOps a s hne, h0 a List.mem_cons_self, Bool.false_xor]
    have h0' : ∀ b ∈ A, s₁ b.1 = false := fun b hb => by
      rw [hs₁', Function.update_of_ne (hsorted.1 b hb).ne']
      exact h0 b (List.mem_cons_of_mem _ hb)
    obtain ⟨ih1, ih2⟩ := ih s₁ hsorted.2
      (fun b hb => hctl b (List.mem_cons_of_mem _ hb)) h0'
    have hrun : runOps ((a :: A).flatMap assignOps) s = runOps (A.flatMap assignOps) s₁ := by
      rw [List.flatMap_cons, runOps_append]
    have hself : s₁ a.1 = termsVal a.2 s := by rw [hs₁', Function.update_self]
    have hother : ∀ i, i ≠ a.1 → s₁ i = s i := fun i hi => by
      rw [hs₁', Function.update_of_ne hi]
    rw [hrun]
    refine ⟨fun i hi => ?_, fun b hb => ?_⟩
    · rw [ih1 i fun b hb => hi b (List.mem_cons_of_mem _ hb),
        hother i (hi a List.mem_cons_self).symm]
    · rcases List.mem_cons.1 hb with rfl | hb
      · rw [ih1 b.1 fun c hc => (hsorted.1 c hc).ne', hself]
        refine termsVal_congr fun ctl hc i hi => ?_
        have hlt := hctl b List.mem_cons_self ctl hc i hi
        rw [ih1 i fun c hc' => (hlt.trans (hsorted.1 c hc')).ne', hother i hlt.ne]
      · exact ih2 b hb

/-- Lists of assignments that lie in consecutive intervals, each with increasing targets, have
increasing targets when put one after the other: here the `t`-th list has its targets in the
interval from `lo t` to `lo (t + 1)`. -/
theorem pairwise_flatMap_range {f : ℕ → List (ℕ × List (List ℕ))} {n : ℕ} (lo : ℕ → ℕ)
    (hlo : ∀ t, lo t ≤ lo (t + 1))
    (hf : ∀ t < n, (f t).Pairwise fun a b => a.1 < b.1)
    (hmem : ∀ t < n, ∀ a ∈ f t, lo t ≤ a.1 ∧ a.1 < lo (t + 1)) :
    ((List.range n).flatMap f).Pairwise fun a b => a.1 < b.1 := by
  have hmono : ∀ t t', t ≤ t' → lo t ≤ lo t' := fun t t' h =>
    Nat.le_induction le_rfl (fun k _ ih => ih.trans (hlo k)) t' h
  rw [List.pairwise_flatMap]
  refine ⟨fun t ht => hf t (List.mem_range.1 ht), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro t t' ht ht' htt' a ha b hb
  exact lt_of_lt_of_le (hmem t (List.mem_range.1 ht) a ha).2
    ((hmono (t + 1) t' htt').trans (hmem t' (List.mem_range.1 ht') b hb).1)

/-- The controlled negations of the program of a list of assignments are nonempty lists of at
most three distinct wires less than `n`, when every term has at most two controls, distinct and
less than the target, and the targets are less than `n`. -/
theorem assignOps_valid {A : List (ℕ × List (List ℕ))} {n : ℕ}
    (hctl : ∀ a ∈ A, ∀ ctl ∈ a.2, ctl.length ≤ 2 ∧ ctl.Nodup ∧ ∀ i ∈ ctl, i < a.1)
    (hn : ∀ a ∈ A, a.1 < n) :
    ∀ op ∈ A.flatMap assignOps, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ i ∈ op, i < n := by
  intro op hop
  obtain ⟨a, ha, hop⟩ := List.mem_flatMap.1 hop
  obtain ⟨ctl, hc, rfl⟩ := List.mem_map.1 hop
  obtain ⟨h1, h2, h3⟩ := hctl a ha ctl hc
  refine ⟨by simp, by simp; omega, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h2, List.nodup_singleton _, fun i hi j hj => ?_⟩
    rw [List.mem_singleton] at hj
    rw [hj]
    exact (h3 i hi).ne
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact (h3 i hi).trans (hn a ha)
    · rw [List.mem_singleton] at hi
      rw [hi]
      exact hn a ha

end Wire

end Quantum
