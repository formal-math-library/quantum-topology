/-
The closure of a list under successor maps, up to a bound.
-/
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation

/-!
# Closing a list under successor maps

The cells met by a list of darts are found by adding, round by round, the darts that follow those
found so far. The rounds stop growing once the list is longer than a bound, so they stay short;
a test afterwards tells whether the list has become closed.

## Main definitions

* `Knottedness.growList`, `Knottedness.closeList`: one round, and as many rounds as the bound.
* `Knottedness.isClosedUnder`: the test.

## Main results

* `Knottedness.mem_closeList_iff`: a closed result consists of what the maps reach.
* `Knottedness.isClosedUnder_closeList`: the result is closed when few members are reachable.
-/

namespace NormalSurfaces.Knottedness

variable {α : Type*} [DecidableEq α] (succs : α → List α) (bound : ℕ)

/-- One round: the successors are added, unless the list is already longer than the bound. -/
def growList (S : List α) : List α :=
  if S.length ≤ bound then (S ++ S.flatMap succs).dedup else S

/-- As many rounds as the bound, and one more. -/
def closeList (S : List α) : List α :=
  (growList succs bound)^[bound + 1] S.dedup

/-- Whether the successors of all members are members. -/
def isClosedUnder (S : List α) : Bool :=
  S.all fun a => (succs a).all fun b => decide (b ∈ S)

/-- Being reached from the list along successors. -/
def IsReached (S : List α) (b : α) : Prop :=
  ∃ a ∈ S, Relation.ReflTransGen (fun x y => y ∈ succs x) a b

variable {succs bound}

/-- A round keeps the members. -/
theorem subset_growList (S : List α) : S ⊆ growList succs bound S := by
  intro a ha
  unfold growList
  split_ifs <;> simp [ha]

/-- A round keeps lists without repetition so. -/
theorem nodup_growList {S : List α} (h : S.Nodup) : (growList succs bound S).Nodup := by
  unfold growList
  split_ifs
  · exact List.nodup_dedup _
  · exact h

/-- The rounds have no repetitions. -/
theorem nodup_iterate_growList (S : List α) (n : ℕ) :
    ((growList succs bound)^[n] S.dedup).Nodup := by
  induction n with
  | zero => exact List.nodup_dedup S
  | succ n ih => rw [Function.iterate_succ_apply']; exact nodup_growList ih

/-- The result has no repetitions. -/
theorem nodup_closeList (S : List α) : (closeList succs bound S).Nodup :=
  nodup_iterate_growList S _

/-- The members are in the rounds. -/
theorem subset_iterate_growList (S : List α) (n : ℕ) :
    S ⊆ (growList succs bound)^[n] S.dedup := by
  induction n with
  | zero => exact fun a ha => List.mem_dedup.2 ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun a ha => subset_growList _ (ih ha)

/-- What the rounds find is reached. -/
theorem isReached_of_mem_iterate {S : List α} {n : ℕ} {b : α}
    (h : b ∈ (growList succs bound)^[n] S.dedup) : IsReached succs S b := by
  induction n generalizing b with
  | zero => exact ⟨b, List.mem_dedup.1 h, .refl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', growList] at h
    split_ifs at h
    · rcases List.mem_append.1 (List.mem_dedup.1 h) with h | h
      · exact ih h
      · obtain ⟨a, ha, hb⟩ := List.mem_flatMap.1 h
        obtain ⟨s, hs, hr⟩ := ih ha
        exact ⟨s, hs, hr.tail hb⟩
    · exact ih h

/-- What the test says. -/
theorem isClosedUnder_iff {S : List α} :
    isClosedUnder succs S = true ↔ ∀ a ∈ S, ∀ b ∈ succs a, b ∈ S := by
  simp [isClosedUnder]

/-- A closed result consists exactly of what is reached. -/
theorem mem_closeList_iff {S : List α}
    (hc : isClosedUnder succs (closeList succs bound S) = true) {b : α} :
    b ∈ closeList succs bound S ↔ IsReached succs S b := by
  refine ⟨isReached_of_mem_iterate, ?_⟩
  rintro ⟨a, ha, hr⟩
  induction hr with
  | refl => exact subset_iterate_growList S _ ha
  | tail _ hy ih => exact (isClosedUnder_iff.1 hc) _ ih _ hy

/-- If at most `bound` members are reached, the result is closed. -/
theorem isClosedUnder_closeList {S : List α}
    (h : ∀ L : List α, L.Nodup → (∀ b ∈ L, IsReached succs S b) → L.length ≤ bound) :
    isClosedUnder succs (closeList succs bound S) = true := by
  let round (n : ℕ) : List α := (growList succs bound)^[n] S.dedup
  have hlen : ∀ n, (round n).length ≤ bound := fun n =>
    h _ (nodup_iterate_growList S n) fun b hb => isReached_of_mem_iterate hb
  have hstep : ∀ n, round (n + 1) = ((round n) ++ (round n).flatMap succs).dedup := fun n => by
    simp only [round, Function.iterate_succ_apply', growList]
    exact if_pos (hlen n)
  by_contra hopen
  have hgrow : ∀ n ≤ bound + 1, n ≤ (round n).length := by
    intro n
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro hn
      have hnot : ¬ ∀ a ∈ round n, ∀ b ∈ succs a, b ∈ round n := by
        intro hcl
        refine hopen (isClosedUnder_iff.2 fun a ha b hb => ?_)
        have hfix : ∀ k, round (n + k) ⊆ round n := by
          intro k
          induction k with
          | zero => exact fun _ => id
          | succ k ihk =>
            intro c hc
            rw [← Nat.add_assoc, hstep] at hc
            rcases List.mem_append.1 (List.mem_dedup.1 hc) with hc | hc
            · exact ihk hc
            · obtain ⟨e, he, hce⟩ := List.mem_flatMap.1 hc
              exact hcl e (ihk he) c hce
        have hback : round n ⊆ round (bound + 1) := by
          obtain ⟨k, hk⟩ := Nat.le.dest (show n ≤ bound + 1 by omega)
          rw [← hk]
          clear hk
          induction k with
          | zero => exact fun _ => id
          | succ k ihk =>
            intro c hc
            rw [← Nat.add_assoc, hstep]
            exact List.mem_dedup.2 (List.mem_append_left _ (ihk hc))
        have ha' : a ∈ round n := by
          obtain ⟨k, hk⟩ := Nat.le.dest (show n ≤ bound + 1 by omega)
          exact hfix k (by rw [hk]; exact ha)
        exact hback (hcl a ha' b hb)
      push Not at hnot
      obtain ⟨a, ha, b, hb, hbn⟩ := hnot
      have hsub : b :: round n ⊆ round (n + 1) := by
        rw [hstep]
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact List.mem_dedup.2 (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, ha, hb⟩))
        · exact List.mem_dedup.2 (List.mem_append_left _ hc)
      have h₁ := (List.Nodup.subperm
        (List.nodup_cons.2 ⟨hbn, nodup_iterate_growList S n⟩) hsub).length_le
      simp only [List.length_cons] at h₁
      have := ih (by omega)
      omega
  have := hgrow (bound + 1) (Nat.le_refl _)
  have := hlen (bound + 1)
  omega

end NormalSurfaces.Knottedness
