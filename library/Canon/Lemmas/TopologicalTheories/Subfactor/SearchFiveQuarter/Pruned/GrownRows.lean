/-
Rows grown entry by entry under a test on their first parts.
-/
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Step

/-!
# Rows grown entry by entry

A test that passes a row only if it passes the rows below it can be asked of the first parts of a
row, completed by zeros, so a row is dropped with all that start as it does.

## Main definitions

* `FarTopology.Subf.growsUnder`: the first parts of a row pass a test.
* `FarTopology.Subf.grownRows`: the candidate rows with this property, listed by growing them.

## Main results

* `FarTopology.Subf.grownRows_eq`: they are the candidate rows filtered by it.
-/

open SmallIndexSubfactors.Enumeration

namespace FarTopology.Subf

/-- At each entry of `rest` that is not zero the row `pre ++ rest` cut off there passes `P`. -/
def growsUnder (P : List ℕ → Bool) : List ℕ → List ℕ → Bool
  | _, [] => true
  | pre, a :: rest => (a == 0 || P (pre ++ a :: List.replicate rest.length 0)) &&
      growsUnder P (pre ++ [a]) rest

/-- The rows that prolong `pre` by `m` entries, squares adding up to at most `k`, not all zero,
each entry that is not zero kept only if the row cut off there passes `P`. -/
def grownRows (P : List ℕ → Bool) : ℕ → ℕ → List ℕ → List (List ℕ)
  | _, 0, pre => if pre.any (fun a => a != 0) then [pre] else []
  | k, m + 1, pre => ((List.range (k + 1)).filter fun a => Nat.ble (a * a) k).flatMap fun a =>
      if a == 0 || P (pre ++ a :: List.replicate m 0) then
        grownRows P (k - a * a) m (pre ++ [a]) else []

/-- A bounded row has the length asked for. -/
theorem length_of_mem_boundedRows : ∀ {m k : ℕ} {r : List ℕ}, r ∈ boundedRows k m → r.length = m
  | 0, k, r, h => by simp_all [boundedRows]
  | m + 1, k, r, h => by
    simp only [boundedRows, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, -, r, hr, rfl⟩ := h
    simp [length_of_mem_boundedRows hr]

/-- The grown rows that prolong `pre`. -/
theorem grownRows_eq_filter (P : List ℕ → Bool) : ∀ (m k : ℕ) (pre : List ℕ),
    grownRows P k m pre = (((boundedRows k m).filter (growsUnder P pre)).map (pre ++ ·)).filter
      fun r => r.any fun a => a != 0
  | 0, k, pre => by
    simp only [grownRows, boundedRows, List.filter_cons, List.filter_nil, growsUnder, if_true,
      List.map_cons, List.map_nil, List.append_nil]
  | m + 1, k, pre => by
    simp only [grownRows, boundedRows, List.filter_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun a _ => ?_
    have hcong : (boundedRows (k - a * a) m).filter (growsUnder P pre ∘ (a :: ·)) =
        (boundedRows (k - a * a) m).filter fun r =>
          (a == 0 || P (pre ++ a :: List.replicate m 0)) && growsUnder P (pre ++ [a]) r :=
      List.filter_congr fun r hr => by
        rw [Function.comp_apply, growsUnder, length_of_mem_boundedRows hr]
    conv_rhs => arg 2; arg 2; rw [List.filter_map, hcong]
    cases hP : a == 0 || P (pre ++ a :: List.replicate m 0) with
    | false => simp
    | true =>
      simp only [if_true, Bool.true_and, grownRows_eq_filter P m, List.map_map]
      exact congrArg _ (List.map_congr_left fun r _ => by simp)

/-- **The grown rows are the candidate rows that pass all along.** -/
theorem grownRows_eq (P : List ℕ → Bool) (k m : ℕ) :
    grownRows P k m [] = (candidateRows k m).filter (growsUnder P []) := by
  rw [grownRows_eq_filter, candidateRows, List.filter_filter, List.filter_map,
    List.filter_filter]
  simp [Bool.and_comm]

/-- A test that passes all rows below `r` passes its first parts. -/
theorem growsUnder_of_le {P : List ℕ → Bool} {r : List ℕ}
    (h : ∀ r' : List ℕ, r'.length = r.length → (∀ i, r'.getD i 0 ≤ r.getD i 0) → P r' = true) :
    ∀ pre rest : List ℕ, pre ++ rest = r → growsUnder P pre rest = true
  | _, [], _ => rfl
  | pre, a :: rest, he => by
    rw [growsUnder, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨Or.inr (h _ (by simp [← he]) fun i => ?_),
      growsUnder_of_le h _ rest (by simpa using he)⟩
    subst he
    rcases lt_or_ge i pre.length with hi | hi
    · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hi]
    · rw [List.getD_append_right _ _ _ _ hi, List.getD_append_right _ _ _ _ hi]
      cases i - pre.length with
      | zero => simp
      | succ j => simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp

end FarTopology.Subf
