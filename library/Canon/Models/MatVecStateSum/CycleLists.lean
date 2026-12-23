import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.List.Rotate

namespace Canon.Models.MatVecStateSum

open Function

variable {α β : Type*}

/-- The first `n` iterates `[x, f x, …, f^[n-1] x]`. -/
def iterList (f : α → α) (x : α) (n : ℕ) : List α :=
  (List.range n).map fun j => f^[j] x

/-- The iterates of `x` up to its minimal period: the cycle of `x`, read from `x` (`[]` when `x`
is not periodic). -/
noncomputable def orbitList (f : α → α) (x : α) : List α :=
  iterList f x (minimalPeriod f x)

/-- `orbitList` unfolds to `iterList` at the minimal period. -/
theorem orbitList_def (f : α → α) (x : α) : orbitList f x = iterList f x (minimalPeriod f x) :=
  rfl

/-- The length of `iterList`. -/
@[simp] theorem length_iterList (f : α → α) (x : α) (n : ℕ) : (iterList f x n).length = n := by
  rw [iterList, List.length_map, List.length_range]

/-- The entries of `iterList` are the iterates. -/
@[simp] theorem getElem_iterList (f : α → α) (x : α) (n j : ℕ) (h : j < (iterList f x n).length) :
    (iterList f x n)[j] = f^[j] x := by
  simp only [iterList, List.getElem_map, List.getElem_range]

/-- No iterate: the empty list. -/
@[simp] theorem iterList_zero (f : α → α) (x : α) : iterList f x 0 = [] := rfl

/-- `iterList` read from the front. -/
theorem iterList_succ (f : α → α) (x : α) (n : ℕ) :
    iterList f x (n + 1) = x :: iterList f (f x) n := by
  rw [iterList, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg _ (List.map_congr_left fun j _ => ?_)
  rw [Function.comp_apply, Function.iterate_succ_apply]

/-- `iterList` read from the back. -/
theorem iterList_succ' (f : α → α) (x : α) (n : ℕ) :
    iterList f x (n + 1) = iterList f x n ++ [f^[n] x] := by
  rw [iterList, List.range_succ, List.map_append, List.map_singleton]
  rfl

/-- A walk of `m + n` steps is a walk of `m` steps followed by a walk of `n` steps. -/
theorem iterList_add (f : α → α) (x : α) (m n : ℕ) :
    iterList f x (m + n) = iterList f x m ++ iterList f (f^[m] x) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add, iterList_zero, List.nil_append, Function.iterate_zero_apply]
  | succ m ih =>
    rw [Nat.add_right_comm, iterList_succ, ih, iterList_succ, List.cons_append,
      Function.iterate_succ_apply]

/-- Dropping the last entry of `iterList`. -/
theorem dropLast_iterList (f : α → α) (x : α) (n : ℕ) :
    (iterList f x n).dropLast = iterList f x (n - 1) := by
  cases n with
  | zero => rfl
  | succ n => rw [iterList_succ', List.dropLast_concat, Nat.add_sub_cancel]

/-- Dropping the first entry of `iterList`. -/
theorem tail_iterList (f : α → α) (x : α) (n : ℕ) :
    (iterList f x n).tail = iterList f (f x) (n - 1) := by
  cases n with
  | zero => rfl
  | succ n => rw [iterList_succ, List.tail_cons, Nat.add_sub_cancel]

/-- Membership in `iterList`. -/
theorem mem_iterList {f : α → α} {x y : α} {n : ℕ} :
    y ∈ iterList f x n ↔ ∃ j < n, f^[j] x = y := by
  rw [iterList, List.mem_map]
  simp only [List.mem_range]

/-- The first `n ≤ minimalPeriod f x` iterates are distinct. -/
theorem nodup_iterList {f : α → α} {x : α} {n : ℕ} (hn : n ≤ minimalPeriod f x) :
    (iterList f x n).Nodup := by
  refine List.Nodup.map_on (fun j hj k hk e => ?_) List.nodup_range
  rw [List.mem_range] at hj hk
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (lt_of_lt_of_le hj hn)
    (lt_of_lt_of_le hk hn)).mp e

/-- Two maps that agree along the first `n` iterates of `f` have the same `n`-th iterate. -/
theorem iterate_eq_of_agree {g f : α → α} {x : α} {n : ℕ}
    (h : ∀ j < n, g (f^[j] x) = f (f^[j] x)) : g^[n] x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih fun j hj => h j (Nat.lt_succ_of_lt hj), h n (Nat.lt_succ_self n)]

/-- Two maps that agree along a walk (all but its last step) give the same walk. -/
theorem iterList_congr {g f : α → α} {x : α} {n : ℕ}
    (h : ∀ j, j + 1 < n → g (f^[j] x) = f (f^[j] x)) : iterList g x n = iterList f x n := by
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  exact iterate_eq_of_agree fun k hk => h k (by omega)

/-- The end of a walk of `g` along which `g` agrees with `f` except at the last step. -/
theorem iterate_eq_of_agree_last {g f : α → α} {x : α} {n : ℕ}
    (h : ∀ j, j + 1 < n + 1 → g (f^[j] x) = f (f^[j] x)) : g^[n + 1] x = g (f^[n] x) := by
  rw [Function.iterate_succ_apply', iterate_eq_of_agree fun j hj => h j (by omega)]

/-- A walk that returns to its start and has no repeated entry is the cycle list of its start. -/
theorem orbitList_eq_iterList {f : α → α} {x : α} {n : ℕ} (hn : 0 < n) (hx : f^[n] x = x)
    (hnd : (iterList f x n).Nodup) : orbitList f x = iterList f x n := by
  have hle : minimalPeriod f x ≤ n := IsPeriodicPt.minimalPeriod_le hn hx
  have hpos : 0 < minimalPeriod f x := IsPeriodicPt.minimalPeriod_pos hn hx
  have heq : minimalPeriod f x = n := by
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have h0 : (0 : ℕ) ∈ List.range n := List.mem_range.mpr hn
    have hm : minimalPeriod f x ∈ List.range n := List.mem_range.mpr hlt
    have e : f^[minimalPeriod f x] x = f^[0] x := by
      rw [iterate_minimalPeriod, Function.iterate_zero_apply]
    exact (Nat.pos_iff_ne_zero.mp hpos) (List.inj_on_of_nodup_map hnd hm h0 e)
  rw [orbitList_def, heq]

/-- Two walks spliced: if `g` walks `L₁` from `u` to `w` and `L₂` from `w` back to `u`, and
`L₁ ++ L₂` has no repeated entry, then `L₁ ++ L₂` is the cycle list of `u`. -/
theorem orbitList_splice {g : α → α} {u w : α} {m n : ℕ} {L₁ L₂ : List α}
    (h₁ : iterList g u m = L₁) (h₂ : g^[m] u = w) (h₃ : iterList g w n = L₂) (h₄ : g^[n] w = u)
    (hpos : 0 < m + n) (hnd : (L₁ ++ L₂).Nodup) : orbitList g u = L₁ ++ L₂ := by
  have hadd : iterList g u (m + n) = L₁ ++ L₂ := by rw [iterList_add, h₂, h₁, h₃]
  have hback : g^[m + n] u = u := by rw [Nat.add_comm, Function.iterate_add_apply, h₂, h₄]
  rw [orbitList_eq_iterList hpos hback (hadd ▸ hnd), hadd]

/-- The cycle list has no repeated entry. -/
theorem nodup_orbitList (f : α → α) (x : α) : (orbitList f x).Nodup :=
  nodup_iterList le_rfl

/-- The length of the cycle list is the minimal period. -/
@[simp] theorem length_orbitList (f : α → α) (x : α) :
    (orbitList f x).length = minimalPeriod f x :=
  length_iterList f x _

/-- Membership in the cycle list of a periodic point: some iterate. -/
theorem mem_orbitList {f : α → α} {x y : α} (hx : x ∈ periodicPts f) :
    y ∈ orbitList f x ↔ ∃ n : ℕ, f^[n] x = y := by
  rw [orbitList_def, mem_iterList]
  refine ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, fun ⟨n, hn⟩ => ⟨n % minimalPeriod f x, ?_, ?_⟩⟩
  · exact Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hx)
  · rw [iterate_mod_minimalPeriod_eq, hn]

/-- The cycle list of a periodic point starts at the point. -/
theorem orbitList_eq_cons {f : α → α} {x : α} (hx : x ∈ periodicPts f) :
    orbitList f x = x :: iterList f (f x) (minimalPeriod f x - 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (minimalPeriod_pos_of_mem_periodicPts hx)
  rw [orbitList_def, hk, Nat.zero_add, Nat.add_sub_cancel, iterList_succ]

/-- The cycle list of `f x` ends at `x`. -/
theorem orbitList_apply_eq_concat {f : α → α} {x : α} (hx : x ∈ periodicPts f) :
    orbitList f (f x) = iterList f (f x) (minimalPeriod f x - 1) ++ [x] := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (minimalPeriod_pos_of_mem_periodicPts hx)
  have hlast : f^[k] (f x) = x := by
    have e := iterate_minimalPeriod (f := f) (x := x)
    rw [hk, Nat.zero_add, Function.iterate_succ_apply] at e
    exact e
  rw [orbitList_def, minimalPeriod_apply hx, hk, Nat.zero_add, Nat.add_sub_cancel, iterList_succ',
    hlast]

/-- Starting one step later rotates the cycle list by one. -/
theorem orbitList_apply {f : α → α} {x : α} (hx : x ∈ periodicPts f) :
    orbitList f (f x) = (orbitList f x).rotate 1 := by
  rw [orbitList_apply_eq_concat hx, orbitList_eq_cons hx, List.rotate_cons_succ, List.rotate_zero]

/-- The cycle list without its first entry. -/
theorem tail_orbitList (f : α → α) (x : α) :
    (orbitList f x).tail = iterList f (f x) (minimalPeriod f x - 1) :=
  tail_iterList f x _

/-- The cycle list without its last entry. -/
theorem dropLast_orbitList (f : α → α) (x : α) :
    (orbitList f x).dropLast = iterList f x (minimalPeriod f x - 1) :=
  dropLast_iterList f x _

/-- Transport along an injective semiconjugacy `i ∘ g = f ∘ i`: the cycle list of `y` maps to the
cycle list of `i y`. -/
theorem map_orbitList {g : β → β} {f : α → α} {i : β → α} (hi : Injective i)
    (h : ∀ y, i (g y) = f (i y)) (y : β) : (orbitList g y).map i = orbitList f (i y) := by
  have hs : ∀ n y, i (g^[n] y) = f^[n] (i y) := fun n => Semiconj.iterate_right h n
  have hp : minimalPeriod g y = minimalPeriod f (i y) := by
    refine minimalPeriod_eq_minimalPeriod_iff.mpr fun n => ?_
    simp only [IsPeriodicPt, IsFixedPt]
    rw [← hs n y]
    exact hi.eq_iff.symm
  rw [orbitList_def, orbitList_def, ← hp, iterList, iterList, List.map_map]
  exact List.map_congr_left fun j _ => hs j y

/-- Two maps that agree on the cycle of a periodic point of `f` have the same cycle list there. -/
theorem orbitList_congr {g f : α → α} {x : α} (hx : x ∈ periodicPts f)
    (h : ∀ y ∈ orbitList f x, g y = f y) : orbitList g x = orbitList f x := by
  have hpos := minimalPeriod_pos_of_mem_periodicPts hx
  have hag : ∀ j < minimalPeriod f x, g (f^[j] x) = f (f^[j] x) := fun j hj =>
    h _ (mem_iterList.mpr ⟨j, hj, rfl⟩)
  have hl : iterList g x (minimalPeriod f x) = iterList f x (minimalPeriod f x) :=
    iterList_congr fun j hj => hag j (by omega)
  have hb : g^[minimalPeriod f x] x = x := by rw [iterate_eq_of_agree hag, iterate_minimalPeriod]
  rw [orbitList_eq_iterList hpos hb (hl ▸ nodup_iterList le_rfl), hl, orbitList_def]

/-- The cycle list of a permutation, written with powers. -/
theorem orbitList_perm (σ : Equiv.Perm α) (x : α) :
    orbitList σ x = (List.range (minimalPeriod σ x)).map fun n => (σ ^ n) x := by
  rw [orbitList_def, iterList]
  exact List.map_congr_left fun n _ => by rw [Equiv.Perm.iterate_eq_pow]

/-- The entries of a walk of `σ` lie in the cycle of its start. -/
theorem sameCycle_of_mem_iterList {σ : Equiv.Perm α} {x y : α} {n : ℕ}
    (hy : y ∈ iterList σ x n) : σ.SameCycle x y := by
  obtain ⟨j, -, hj⟩ := mem_iterList.mp hy
  exact ⟨j, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, hj]⟩

/-- Membership in the cycle list of a permutation of a finite type: the cycle. -/
theorem mem_orbitList_perm [Finite α] {σ : Equiv.Perm α} {x y : α} :
    y ∈ orbitList σ x ↔ σ.SameCycle x y := by
  rw [mem_orbitList (σ.injective.mem_periodicPts x)]
  refine ⟨fun ⟨n, hn⟩ => ⟨n, ?_⟩, fun h => ?_⟩
  · rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, hn]
  · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact ⟨n, by rw [Equiv.Perm.iterate_eq_pow, hn]⟩

end Canon.Models.MatVecStateSum
