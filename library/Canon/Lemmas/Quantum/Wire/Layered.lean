import Canon.Lemmas.Quantum.Wire.StraightLine

/-!
# Layered lists of assignments

`Quantum.Wire.runOps_flatMap_assignOps` describes the program of a list of assignments whose
targets increase. This file has the same description for lists put together from blocks whose
targets need not be listed in increasing order.

* `Quantum.Wire.IsLayered lo hi A`: the targets of the assignments of `A` are distinct wires of
  the interval from `lo` to `hi`, every control wire of an assignment is less than its target,
  and no control wire of an assignment is the target of a later assignment.
* `Quantum.Wire.IsBlock lo hi A`: the targets are distinct wires of the interval from `lo` to
  `hi` and the control wires are less than `lo`. A block is layered, and so is a layered list
  followed by a layered list in a higher interval.
* `Quantum.Wire.runOps_flatMap_assignOps_of_isLayered`: after the program of a layered list every
  target holds its former value plus the value of its terms on the final values of the wires.
* `Quantum.Wire.termsVal_flatMap_range_ite`: the value of a family of terms, taken over the
  indices that satisfy a condition, of which at most one holds.
-/

namespace Quantum

namespace Wire

/-- The value of the terms `g k` for the `k < n` that satisfy `p`, when at most the term of the
index `k₀` among them holds: it tells whether `k₀ < n`, `p k₀` and the term `g k₀` holds. -/
theorem termsVal_flatMap_range_ite (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (g : ℕ → List ℕ)
    (s : ℕ → Bool) (k₀ : ℕ) (h : ∀ k < n, p k → (g k).all s = true → k = k₀) :
    termsVal ((List.range n).flatMap fun k => if p k then [g k] else []) s =
      decide (k₀ < n ∧ p k₀ ∧ (g k₀).all s = true) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, termsVal_append,
      ih fun k hk => h k (Nat.lt_succ_of_lt hk)]
    have hn := h n (Nat.lt_succ_self n)
    by_cases hp : p n
    · by_cases hf : (g n).all s = true
      · have := hn hp hf
        subst this
        simp [hp, hf]
      · have hne : ¬(k₀ = n ∧ p k₀ ∧ (g k₀).all s = true) := fun ⟨e, _, h3⟩ => hf (e ▸ h3)
        have : (k₀ < n + 1 ∧ p k₀ ∧ (g k₀).all s = true) ↔
            (k₀ < n ∧ p k₀ ∧ (g k₀).all s = true) := by
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨?_, h2, h3⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | h1
            · exact h1
            · exact absurd ⟨h1, h2, h3⟩ hne
          · rintro ⟨h1, h2, h3⟩
            exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
        simp only [this]
        rw [Bool.not_eq_true] at hf
        simp [hp, hf]
    · have : (k₀ < n + 1 ∧ p k₀ ∧ (g k₀).all s = true) ↔
          (k₀ < n ∧ p k₀ ∧ (g k₀).all s = true) := by
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | h1
          · exact h1
          · exact absurd (h1 ▸ h2) hp
        · rintro ⟨h1, h2, h3⟩
          exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
      simp only [this]
      simp [hp]

/-- A list of assignments is layered between `lo` and `hi` when the targets are distinct and lie
in the interval from `lo` to `hi`, every control wire of an assignment is less than its target,
and no control wire of an assignment is the target of a later assignment. Then an assignment
reads only wires that are never written or that have been written for the last time. -/
def IsLayered (lo hi : ℕ) (A : List (ℕ × List (List ℕ))) : Prop :=
  A.Pairwise (fun a b => a.1 ≠ b.1 ∧ ∀ ctl ∈ a.2, ∀ i ∈ ctl, i ≠ b.1) ∧
    ∀ a ∈ A, lo ≤ a.1 ∧ a.1 < hi ∧ ∀ ctl ∈ a.2, ∀ i ∈ ctl, i < a.1

/-- A list of assignments is a block between `lo` and `hi` when the targets are distinct and lie
in the interval from `lo` to `hi`, and the terms have at most two control wires, all distinct
and less than `lo`. -/
def IsBlock (lo hi : ℕ) (A : List (ℕ × List (List ℕ))) : Prop :=
  (A.map Prod.fst).Nodup ∧ ∀ a ∈ A, lo ≤ a.1 ∧ a.1 < hi ∧
    ∀ ctl ∈ a.2, (∀ i ∈ ctl, i < lo) ∧ ctl.Nodup ∧ ctl.length ≤ 2

/-- A block is layered. -/
theorem IsBlock.isLayered {A : List (ℕ × List (List ℕ))} {lo hi : ℕ} (h : IsBlock lo hi A) :
    IsLayered lo hi A := by
  refine ⟨?_, fun a ha => ⟨(h.2 a ha).1, (h.2 a ha).2.1, fun ctl hctl i hi =>
    lt_of_lt_of_le (((h.2 a ha).2.2 ctl hctl).1 i hi) (h.2 a ha).1⟩⟩
  have hnd := h.1
  rw [List.Nodup, List.pairwise_map] at hnd
  refine (hnd.and (List.pairwise_of_forall_mem_list fun a ha b hb ctl hctl i hi => ?_)).imp
    fun h => h
  exact (lt_of_lt_of_le (((h.2 a ha).2.2 ctl hctl).1 i hi) (h.2 b hb).1).ne

/-- A list of assignments layered between `lo` and `mid` followed by one layered between `mid`
and `hi` is layered between `lo` and `hi`. -/
theorem IsLayered.append {A B : List (ℕ × List (List ℕ))} {lo mid hi : ℕ}
    (h : IsLayered lo mid A) (h' : IsLayered mid hi B) (hlm : lo ≤ mid) (hmh : mid ≤ hi) :
    IsLayered lo hi (A ++ B) := by
  refine ⟨List.pairwise_append.2 ⟨h.1, h'.1, fun a ha b hb => ⟨?_, fun ctl hctl i hi => ?_⟩⟩,
    fun a ha => ?_⟩
  · exact (lt_of_lt_of_le (h.2 a ha).2.1 (h'.2 b hb).1).ne
  · exact (lt_of_lt_of_le (((h.2 a ha).2.2 ctl hctl i hi).trans (h.2 a ha).2.1)
      (h'.2 b hb).1).ne
  · rcases List.mem_append.1 ha with ha | ha
    · exact ⟨(h.2 a ha).1, lt_of_lt_of_le (h.2 a ha).2.1 hmh, (h.2 a ha).2.2⟩
    · exact ⟨hlm.trans (h'.2 a ha).1, (h'.2 a ha).2.1, (h'.2 a ha).2.2⟩

/-- After the program of a layered list of assignments, the target of every assignment holds its
former value plus, modulo two, the value of its terms on the final values of the wires; and a
wire that is no target keeps its value. -/
theorem runOps_flatMap_assignOps_of_isLayered {A : List (ℕ × List (List ℕ))} {lo hi : ℕ}
    (h : IsLayered lo hi A) (s : ℕ → Bool) :
    (∀ a ∈ A, runOps (A.flatMap assignOps) s a.1 =
        xor (s a.1) (termsVal a.2 (runOps (A.flatMap assignOps) s))) ∧
      ∀ i, (∀ a ∈ A, i ≠ a.1) → runOps (A.flatMap assignOps) s i = s i := by
  induction A generalizing s with
  | nil => simp
  | cons a A ih =>
    obtain ⟨hpw, hlt⟩ := h
    rw [List.pairwise_cons] at hpw
    have ha : ∀ ctl ∈ a.2, ∀ i ∈ ctl, i ≠ a.1 := fun ctl hctl i hi =>
      ((hlt a List.mem_cons_self).2.2 ctl hctl i hi).ne
    obtain ⟨ih1, ih2⟩ := ih ⟨hpw.2, fun b hb => hlt b (List.mem_cons_of_mem _ hb)⟩
      (Function.update s a.1 (xor (s a.1) (termsVal a.2 s)))
    rw [List.flatMap_cons, runOps_append, runOps_assignOps a s ha]
    set s₁ := Function.update s a.1 (xor (s a.1) (termsVal a.2 s)) with hs₁
    refine ⟨fun b hb => ?_, fun i hi => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · rw [ih2 b.1 fun c hc => (hpw.1 c hc).1, hs₁, Function.update_self]
        congr 1
        refine termsVal_congr fun ctl hctl i hi => ?_
        rw [ih2 i fun c hc => (hpw.1 c hc).2 ctl hctl i hi, hs₁,
          Function.update_of_ne (ha ctl hctl i hi)]
      · rw [ih1 b hb, hs₁, Function.update_of_ne (hpw.1 b hb).1.symm]
    · rw [ih2 i fun b hb => hi b (List.mem_cons_of_mem _ hb), hs₁,
        Function.update_of_ne (hi a List.mem_cons_self)]

/-- The program of a list of assignments layered between `lo` and `hi` changes no wire outside
the interval from `lo` to `hi`. -/
theorem runOps_flatMap_assignOps_of_not_mem {A : List (ℕ × List (List ℕ))} {lo hi : ℕ}
    (h : IsLayered lo hi A) (s : ℕ → Bool) {i : ℕ} (hi' : i < lo ∨ hi ≤ i) :
    runOps (A.flatMap assignOps) s i = s i := by
  refine (runOps_flatMap_assignOps_of_isLayered h s).2 i fun a ha e => ?_
  have := h.2 a ha
  omega

/-- The controlled negations of the program of a list of assignments layered between `lo` and
`hi` whose terms have at most two control wires, all distinct: each has at least one and at most
three wires, all distinct and less than `hi`, and its last wire is at least `lo`. -/
theorem IsLayered.forall_mem_flatMap_assignOps {A : List (ℕ × List (List ℕ))} {lo hi : ℕ}
    (h : IsLayered lo hi A) (hctl : ∀ a ∈ A, ∀ ctl ∈ a.2, ctl.Nodup ∧ ctl.length ≤ 2) :
    ∀ op ∈ A.flatMap assignOps, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ (∀ i ∈ op, i < hi) ∧
      ∀ c ∈ op.getLast?, lo ≤ c := by
  intro op hop
  obtain ⟨h1, h2, h3, h4⟩ := assignOps_valid (A := A) (n := hi)
    (fun a ha ctl hc => ⟨(hctl a ha ctl hc).2, (hctl a ha ctl hc).1, (h.2 a ha).2.2 ctl hc⟩)
    (fun a ha => (h.2 a ha).2.1) op hop
  refine ⟨h1, h2, h3, h4, fun c hc => ?_⟩
  obtain ⟨a, ha, hop⟩ := List.mem_flatMap.1 hop
  obtain ⟨ctl, -, rfl⟩ := List.mem_map.1 hop
  rw [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
    Option.some.injEq] at hc
  exact hc ▸ (h.2 a ha).1

/-- The list of the values `f j a` for `j < A` and `a < B` has no repetition when `f` takes
distinct values at distinct pairs of such numbers. -/
theorem nodup_flatMap_map_range {β : Type*} {A B : ℕ} {f : ℕ → ℕ → β}
    (h : ∀ j < A, ∀ a < B, ∀ j' < A, ∀ a' < B, f j a = f j' a' → j = j' ∧ a = a') :
    ((List.range A).flatMap fun j => (List.range B).map fun a => f j a).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun j hj => List.Nodup.map_on (fun a ha a' ha' e => ?_) List.nodup_range,
    List.nodup_range.pairwise_of_forall_ne fun j hj j' hj' hne => ?_⟩
  · rw [List.mem_range] at hj ha ha'
    exact (h j hj a ha j hj a' ha' e).2
  · rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a', ha', e⟩ := List.mem_map.1 hx'
    rw [List.mem_range] at hj hj' ha ha'
    exact hne (h j' hj' a' ha' j hj a ha e).1.symm

/-- The list of the values `f j a e` for `j < A`, `a < B` and `e < C` has no repetition when
`f` takes distinct values at distinct triples of such numbers. -/
theorem nodup_flatMap_flatMap_map_range {β : Type*} {A B C : ℕ} {f : ℕ → ℕ → ℕ → β}
    (h : ∀ j < A, ∀ a < B, ∀ e < C, ∀ j' < A, ∀ a' < B, ∀ e' < C,
      f j a e = f j' a' e' → j = j' ∧ a = a' ∧ e = e') :
    ((List.range A).flatMap fun j => (List.range B).flatMap fun a =>
      (List.range C).map fun e => f j a e).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun j hj => nodup_flatMap_map_range fun a ha e he a' ha' e' he' eq => ?_,
    List.nodup_range.pairwise_of_forall_ne fun j hj j' hj' hne => ?_⟩
  · rw [List.mem_range] at hj
    exact (h j hj a ha e he j hj a' ha' e' he' eq).2
  · rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a', ha', hx'⟩ := List.mem_flatMap.1 hx'
    obtain ⟨e', he', eq⟩ := List.mem_map.1 hx'
    rw [List.mem_range] at hj hj' ha ha' he he'
    exact hne (h j' hj' a' ha' e' he' j hj a ha e he eq).1.symm

end Wire

end Quantum
