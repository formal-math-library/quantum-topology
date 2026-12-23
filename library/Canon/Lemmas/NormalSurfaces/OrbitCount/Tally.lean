/-
The component types with multiplicities, from the finished orbits.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Collecting the finished orbits by their types

The algorithm leaves entries saying how many orbits have a given weight and parity.  The types
of the components are the pairs of a weight and whether the orbit is even; entries of one type are
collected, and types with no orbit are left out.

## Main results

* `OrbitCount.nodup_componentTypes`, `OrbitCount.snd_pos_of_mem_componentTypes`.
* `OrbitCount.multiplicity_componentTypes`, `OrbitCount.sum_map_fst_eq_card`: the list
  describes the multiset of the orbits.
-/

namespace NormalSurfaces.OrbitCount

/-- The total multiplicity of `v` in a list of values with multiplicities. -/
def multiplicity {κ : Type*} [DecidableEq κ] (O : List (κ × ℕ)) (v : κ) : ℕ :=
  ((O.filter fun e => decide (e.1 = v)).map Prod.snd).sum

/-- The members of a list of values with multiplicities, each value once and no multiplicity
zero. -/
def collect {κ : Type*} [DecidableEq κ] (O : List (κ × ℕ)) : List (κ × ℕ) :=
  ((O.filter fun e => decide (0 < e.2)).map Prod.fst).dedup.map fun v => (v, multiplicity O v)

/-- The types of the finished orbits with multiplicities: the weight and whether the orbit is
even. -/
def componentTypes {M : Type*} [DecidableEq M] (found : List (ℕ × M × Bool)) :
    List ((M × Bool) × ℕ) :=
  collect (found.map fun e => ((e.2.1, !e.2.2), e.1))

variable {κ : Type*} [DecidableEq κ]

/-- A member of a list counts for its own value. -/
theorem multiplicity_cons (e : κ × ℕ) (O : List (κ × ℕ)) (v : κ) :
    multiplicity (e :: O) v = (if e.1 = v then e.2 else 0) + multiplicity O v := by
  by_cases h : e.1 = v <;> simp [multiplicity, h]

/-- A value with positive multiplicity has a member with positive multiplicity. -/
theorem multiplicity_pos_iff {O : List (κ × ℕ)} {v : κ} :
    0 < multiplicity O v ↔ ∃ m, (v, m) ∈ O ∧ 0 < m := by
  induction O with
  | nil => simp [multiplicity]
  | cons e O ih =>
    obtain ⟨w, m⟩ := e
    rw [multiplicity_cons, Nat.add_pos_iff_pos_or_pos, ih]
    simp only [List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨k, hk, hk'⟩)
      · by_cases hw : w = v
        · exact ⟨m, Or.inl ⟨hw.symm, rfl⟩, by simpa [hw] using h⟩
        · simp [hw] at h
      · exact ⟨k, Or.inr hk, hk'⟩
    · rintro ⟨k, ⟨rfl, rfl⟩ | hk, hk'⟩
      · exact Or.inl (by simpa using hk')
      · exact Or.inr ⟨k, hk, hk'⟩

/-- No value is listed twice. -/
theorem nodup_collect (O : List (κ × ℕ)) : ((collect O).map Prod.fst).Nodup := by
  simp [collect, Function.comp_def, List.nodup_dedup]

/-- Every listed multiplicity is positive. -/
theorem snd_pos_of_mem_collect {O : List (κ × ℕ)} {e : κ × ℕ} (he : e ∈ collect O) :
    0 < e.2 := by
  simp only [collect, List.mem_map, List.mem_dedup, List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨v, ⟨⟨w, m⟩, ⟨hm, hm'⟩, rfl⟩, rfl⟩ := he
  exact multiplicity_pos_iff.2 ⟨m, hm, hm'⟩

/-- Collecting keeps all multiplicities. -/
theorem multiplicity_collect (O : List (κ × ℕ)) (v : κ) :
    multiplicity (collect O) v = multiplicity O v := by
  have key : ∀ (l : List κ), l.Nodup →
      multiplicity (l.map fun w => (w, multiplicity O w)) v =
        if v ∈ l then multiplicity O v else 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons w l ih =>
      rw [List.map_cons, multiplicity_cons, ih (List.nodup_cons.1 hl).2]
      by_cases h : w = v
      · subst h
        simp [(List.nodup_cons.1 hl).1]
      · simp [h, Ne.symm h]
  rw [collect, key _ (List.nodup_dedup _)]
  split_ifs with h
  · rfl
  · symm
    by_contra h0
    obtain ⟨m, hm, hm'⟩ := multiplicity_pos_iff.1 (Nat.pos_of_ne_zero h0)
    exact h (List.mem_dedup.2 (List.mem_map.2 ⟨(v, m), by simp [hm, hm'], rfl⟩))

variable {M : Type*} [DecidableEq M]

/-- No type is listed twice. -/
theorem nodup_componentTypes (found : List (ℕ × M × Bool)) :
    ((componentTypes found).map Prod.fst).Nodup :=
  nodup_collect _

/-- Every listed type occurs. -/
theorem snd_pos_of_mem_componentTypes {found : List (ℕ × M × Bool)} {e : (M × Bool) × ℕ}
    (he : e ∈ componentTypes found) : 0 < e.2 :=
  snd_pos_of_mem_collect he

/-- **Each type is listed with the number of its orbits.** -/
theorem multiplicity_componentTypes (found : List (ℕ × M × Bool)) (χ : M) (o : Bool) :
    multiplicity (componentTypes found) (χ, o) =
      ((found.map fun e => Multiset.replicate e.1 e.2).sum).count (χ, !o) := by
  rw [componentTypes, multiplicity_collect]
  induction found with
  | nil => simp [multiplicity]
  | cons e found ih =>
    rw [List.map_cons, multiplicity_cons, ih, List.map_cons, List.sum_cons, Multiset.count_add,
      Multiset.count_replicate]
    obtain ⟨m, w, b⟩ := e
    cases b <;> cases o <;> simp

/-- The total of the finished orbits. -/
theorem sum_map_fst_eq_card {α : Type*} (found : List (ℕ × α)) :
    (found.map Prod.fst).sum = ((found.map fun e => Multiset.replicate e.1 e.2).sum).card := by
  induction found with
  | nil => simp
  | cons e found ih => simp [ih]

end NormalSurfaces.OrbitCount
