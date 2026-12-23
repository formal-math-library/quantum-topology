/-
Boundary cycles of open-closed data as lists, and their behaviour under gluing.
-/
import Canon.Lemmas.OpenClosedTFT.Data.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.List.Iterate
import Mathlib.Data.List.Rotate
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Cycle lists of a permutation

A list `L` is a cycle list of a permutation `σ` when `σ` maps it to its rotation by one; so `[]`
is one, and a nonempty one without repetitions lists one cycle of `σ` from some point on.  This
file computes the cycle lists of the successor of glued intervals, and the product of a rotation
invariant function over the cycles in a set from any family of cycle lists filling the set.
-/

namespace OpenClosedTFT

universe v

variable {α : Type v}

/-- `σ` maps the list to its rotation by one. -/
def IsCycleList (σ : Equiv.Perm α) (L : List α) : Prop := L.map σ = L.rotate 1

namespace IsCycleList

variable {σ : Equiv.Perm α} {L : List α}

/-- The empty list is a cycle list. -/
theorem nil (σ : Equiv.Perm α) : IsCycleList σ [] := rfl

/-- Rotations of cycle lists are cycle lists. -/
theorem rotate (h : IsCycleList σ L) (n : ℕ) : IsCycleList σ (L.rotate n) := by
  rw [IsCycleList, List.map_rotate, h, List.rotate_rotate, List.rotate_rotate, Nat.add_comm]

/-- A cycle list from its head on. -/
theorem cons_iff {x : α} {L : List α} :
    IsCycleList σ (x :: L) ↔ (x :: L).map σ = L ++ [x] := by
  simp [IsCycleList, List.rotate_cons_succ]

/-- The successor of an entry. -/
theorem apply_getElem (h : IsCycleList σ L) (i : ℕ) (hi : i < L.length) :
    σ L[i] = L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
  have e : (L.map σ)[i]'(by simpa using hi) = (L.rotate 1)[i]'(by simpa using hi) :=
    List.getElem_of_eq h _
  simpa [List.getElem_rotate] using e

/-- A cycle list is closed under the permutation. -/
theorem apply_mem (h : IsCycleList σ L) {x : α} (hx : x ∈ L) : σ x ∈ L := by
  have : σ x ∈ L.map σ := List.mem_map_of_mem hx
  rwa [h, List.mem_rotate] at this

/-- Iterates along a cycle list. -/
theorem iterate_getElem (h : IsCycleList σ L) (i : ℕ) (hi : i < L.length) :
    ∀ k, σ^[k] L[i] = L[(i + k) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
  | 0 => by simp [Nat.mod_eq_of_lt hi]
  | k + 1 => by
    rw [Function.iterate_succ_apply', h.iterate_getElem i hi k, h.apply_getElem]
    simp [Nat.add_assoc]

/-- A cycle list from its head on is the orbit of the head. -/
theorem eq_iterate {x : α} (h : IsCycleList σ (x :: L)) :
    x :: L = List.iterate σ x (L.length + 1) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have := h.iterate_getElem 0 (by simp) i
  simp only [List.getElem_cons_zero, List.length_cons, Nat.zero_add] at this
  rw [List.getElem_iterate, this]
  simp [Nat.mod_eq_of_lt (show i < L.length + 1 by simpa using h₁)]

/-- A cycle list without repetitions is as long as the period of its entries. -/
theorem length_eq_minimalPeriod {x : α} (h : IsCycleList σ (x :: L)) (hn : (x :: L).Nodup) :
    L.length + 1 = Function.minimalPeriod σ x := by
  have hk := fun k => h.iterate_getElem 0 (by simp) k
  simp only [List.getElem_cons_zero, List.length_cons, Nat.zero_add] at hk
  have hper : Function.IsPeriodicPt σ (L.length + 1) x := by
    change σ^[L.length + 1] x = x
    simp [hk]
  refine le_antisymm ?_ (hper.minimalPeriod_le (Nat.succ_pos _))
  by_contra hlt
  rw [Nat.not_le] at hlt
  have hp : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨_, Nat.succ_pos _, hper⟩
  have e := (hk (Function.minimalPeriod σ x)).symm.trans
    (Function.isPeriodicPt_minimalPeriod σ x)
  simp only [Nat.mod_eq_of_lt hlt] at e
  have := (hn.getElem_inj_iff (i := Function.minimalPeriod σ x) (j := 0)
    (hi := by simpa using hlt) (hj := by simp)).1 (by simpa using e)
  omega

end IsCycleList

variable (σ : Equiv.Perm α)

/-- The cycle of a point, from the point on. -/
noncomputable def orbitList (x : α) : List α :=
  List.iterate σ x (Function.minimalPeriod σ x)

variable [Finite α]

/-- Every point is periodic. -/
theorem minimalPeriod_pos (x : α) : 0 < Function.minimalPeriod σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    (σ.injective.mem_periodicPts x)

/-- The cycle of a point starts at the point. -/
theorem exists_orbitList_eq_cons (x : α) : ∃ L, orbitList σ x = x :: L := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos σ x).ne'
  exact ⟨List.iterate σ (σ x) n, by simp [orbitList, hn, List.iterate]⟩

/-- The cycle of a point contains it. -/
theorem mem_orbitList (x : α) : x ∈ orbitList σ x := by
  obtain ⟨L, h⟩ := exists_orbitList_eq_cons σ x
  simp [h]

omit [Finite α] in
/-- The cycle of a point has no repetitions. -/
theorem nodup_orbitList (x : α) : (orbitList σ x).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi : i.1 < Function.minimalPeriod σ x := by simpa [orbitList] using i.2
  have hj : j.1 < Function.minimalPeriod σ x := by simpa [orbitList] using j.2
  exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod hi hj (by simpa [orbitList] using hij))

/-- The cycle of a point is a cycle list. -/
theorem isCycleList_orbitList (x : α) : IsCycleList σ (orbitList σ x) := by
  have hp := minimalPeriod_pos σ x
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [orbitList, List.getElem_map, List.getElem_iterate, List.getElem_rotate,
    List.length_iterate]
  rw [← Function.iterate_succ_apply' (f := σ), Function.iterate_mod_minimalPeriod_eq]

omit [Finite α] in
/-- A cycle list without repetitions, rotated to start at an entry, is the cycle of that entry. -/
theorem IsCycleList.exists_rotate_eq {L : List α} (h : IsCycleList σ L) (hn : L.Nodup) {x : α}
    (hx : x ∈ L) : ∃ n, L.rotate n = orbitList σ x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨i, ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, L.rotate i = L[i] :: M := by
    rw [List.rotate_eq_drop_append_take hi.le, List.drop_eq_getElem_cons hi]
    exact ⟨_, rfl⟩
  have h' := h.rotate i
  have hn' : (L.rotate i).Nodup := List.nodup_rotate.2 hn
  rw [hM] at h' hn' ⊢
  rw [h'.eq_iterate, h'.length_eq_minimalPeriod hn', orbitList]

/-- The entries of a cycle list without repetitions are the cycle of any one of them. -/
theorem IsCycleList.mem_iff_sameCycle {L : List α} (h : IsCycleList σ L) {x : α} (hx : x ∈ L)
    {y : α} : y ∈ L ↔ σ.SameCycle x y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  constructor
  · intro hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    refine ⟨((L.length - i + j : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, h.iterate_getElem i hi]
    congr 1
    rw [← Nat.add_assoc, Nat.add_sub_cancel' hi.le, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  · intro hs
    obtain ⟨k, rfl⟩ := hs.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow, h.iterate_getElem i hi]
    exact List.getElem_mem _

section Glue

variable [DecidableEq α] {σ} {a b : α}

open SurfaceDatum

omit [Finite α] in
/-- The successor after gluing, on the intervals which remain. -/
theorem gluedSucc_apply (hab : a ≠ b) {x : α} (hxa : x ≠ a) (hxb : x ≠ b) :
    gluedSucc σ a b x =
      if σ x = a then (if σ b = b then σ a else σ b)
      else if σ x = b then (if σ a = a then σ b else σ a) else σ x := by
  have hx : jump σ a b x = σ x := by
    simp [jump, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have ha : jump σ a b a = σ b := by simp [jump]
  have hb : jump σ a b b = σ a := by simp [jump]
  have hinj := σ.injective
  unfold gluedSucc
  by_cases h₁ : σ x = a
  · have e : bypass (jump σ a b) a x = σ b := by
      rw [bypass_of_apply_eq _ (hx.trans h₁), ha]
    have hne : σ a ≠ a := fun e' => hxa (hinj (h₁.trans e'.symm))
    rw [if_pos h₁]
    by_cases h₂ : σ b = b
    · rw [if_pos h₂, bypass_of_apply_eq _ (e.trans h₂),
        bypass_of_apply_ne _ (hb ▸ hne) hab.symm, hb]
    · rw [if_neg h₂, bypass_of_apply_ne _ (e ▸ h₂) hxb, e]
  · have e : bypass (jump σ a b) a x = σ x := by
      rw [bypass_of_apply_ne _ (hx ▸ h₁) hxa, hx]
    rw [if_neg h₁]
    by_cases h₂ : σ x = b
    · rw [if_pos h₂, bypass_of_apply_eq _ (e.trans h₂)]
      by_cases h₃ : σ a = a
      · rw [if_pos h₃, bypass_of_apply_eq _ (hb.trans h₃), ha]
      · rw [if_neg h₃, bypass_of_apply_ne _ (hb ▸ h₃) hab.symm, hb]
    · rw [if_neg h₂, bypass_of_apply_ne _ (e ▸ h₂) hxb, e]

omit [Finite α] in
/-- The successors, after gluing, of a stretch of a cycle that ends before `a`. -/
theorem map_gluedSucc_of_map_eq_left (hab : a ≠ b) {M : List α} (hM : a ∉ M ∧ b ∉ M)
    (h : M.map σ = M.tail ++ [a]) :
    M.map (gluedSucc σ a b) = M.tail ++ [if σ b = b then σ a else σ b] := by
  have e : M.map (gluedSucc σ a b) = (M.map σ).map fun y =>
      if y = a then (if σ b = b then σ a else σ b)
      else if y = b then (if σ a = a then σ b else σ a) else y := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx =>
      gluedSucc_apply hab (fun e => hM.1 (e ▸ hx)) (fun e => hM.2 (e ▸ hx))
  rw [e, h, List.map_append, List.map_singleton, if_pos rfl]
  congr 1
  conv_rhs => rw [← List.map_id M.tail]
  refine List.map_congr_left fun x hx => ?_
  rw [if_neg fun e : x = a => hM.1 (e ▸ List.mem_of_mem_tail hx),
    if_neg fun e : x = b => hM.2 (e ▸ List.mem_of_mem_tail hx), id]

omit [Finite α] in
/-- The successors, after gluing, of a stretch of a cycle that ends before `b`. -/
theorem map_gluedSucc_of_map_eq_right (hab : a ≠ b) {M : List α} (hM : a ∉ M ∧ b ∉ M)
    (h : M.map σ = M.tail ++ [b]) :
    M.map (gluedSucc σ a b) = M.tail ++ [if σ a = a then σ b else σ a] := by
  have e : M.map (gluedSucc σ a b) = (M.map σ).map fun y =>
      if y = a then (if σ b = b then σ a else σ b)
      else if y = b then (if σ a = a then σ b else σ a) else y := by
    rw [List.map_map]
    exact List.map_congr_left fun x hx =>
      gluedSucc_apply hab (fun e => hM.1 (e ▸ hx)) (fun e => hM.2 (e ▸ hx))
  rw [e, h, List.map_append, List.map_singleton, if_neg hab.symm, if_pos rfl]
  congr 1
  conv_rhs => rw [← List.map_id M.tail]
  refine List.map_congr_left fun x hx => ?_
  rw [if_neg fun e : x = a => hM.1 (e ▸ List.mem_of_mem_tail hx),
    if_neg fun e : x = b => hM.2 (e ▸ List.mem_of_mem_tail hx), id]

omit [Finite α] [DecidableEq α] in
/-- The successor of the head and of the tail of a cycle list. -/
theorem IsCycleList.split {x : α} {L : List α} (h : IsCycleList σ (x :: L)) :
    σ x = (L ++ [x]).head (by simp) ∧ L.map σ = L.tail ++ (if L = [] then [] else [x]) := by
  rw [IsCycleList.cons_iff] at h
  cases L with
  | nil => simpa using h
  | cons y t => simpa using h

omit [Finite α] in
/-- Gluing intervals of different cycles joins the cycles. -/
theorem IsCycleList.glue_append {L M : List α} (h : IsCycleList σ (a :: L))
    (h' : IsCycleList σ (b :: M)) (hn : ((a :: L) ++ (b :: M)).Nodup) :
    IsCycleList (gluedSucc σ a b) (L ++ M) := by
  simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons,
    List.nodup_append] at hn
  have hab : a ≠ b := fun e => hn.1 (Or.inr (Or.inl e))
  have hL : a ∉ L ∧ b ∉ L :=
    ⟨fun e => hn.1 (Or.inl e), fun e => hn.2.2.2 b e b (Or.inl rfl) rfl⟩
  have hM : a ∉ M ∧ b ∉ M := ⟨fun e => hn.1 (Or.inr (Or.inr e)), hn.2.2.1.1⟩
  rw [IsCycleList.cons_iff] at h h'
  cases L with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons.injEq] at h
    cases M with
    | nil => exact IsCycleList.nil _
    | cons y t =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h'
      have := map_gluedSucc_of_map_eq_right hab hM (M := y :: t)
        (by simpa using h'.2)
      rw [IsCycleList, List.nil_append, this, if_pos h.1, h'.1]
      simp [List.rotate_cons_succ]
  | cons x s =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    have hs := map_gluedSucc_of_map_eq_left hab hL (M := x :: s) (by simpa using h.2)
    cases M with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.nil_append, List.cons.injEq] at h'
      rw [IsCycleList, List.append_nil, hs, if_pos h'.1, h.1]
      simp [List.rotate_cons_succ]
    | cons y t =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h'
      have ht := map_gluedSucc_of_map_eq_right hab hM (M := y :: t) (by simpa using h'.2)
      have ne₁ : σ a ≠ a := fun e => hL.1 (List.mem_cons.2 (Or.inl (e.symm.trans h.1)))
      have ne₂ : σ b ≠ b := fun e => hM.2 (List.mem_cons.2 (Or.inl (e.symm.trans h'.1)))
      rw [IsCycleList, List.map_append, hs, ht, if_neg ne₂, if_neg ne₁, h.1, h'.1]
      simp [List.rotate_cons_succ]

omit [Finite α] in
/-- Gluing intervals of one cycle cuts it in two. -/
theorem IsCycleList.glue_split {L M : List α} (h : IsCycleList σ (a :: (L ++ b :: M)))
    (hn : (a :: (L ++ b :: M)).Nodup) :
    IsCycleList (gluedSucc σ a b) L ∧ IsCycleList (gluedSucc σ a b) M := by
  simp only [List.nodup_cons, List.mem_append, List.mem_cons, List.nodup_append] at hn
  have hab : a ≠ b := fun e => hn.1 (Or.inr (Or.inl e))
  have hL : a ∉ L ∧ b ∉ L :=
    ⟨fun e => hn.1 (Or.inl e), fun e => hn.2.2.2 b e b (Or.inl rfl) rfl⟩
  have hM : a ∉ M ∧ b ∉ M := ⟨fun e => hn.1 (Or.inr (Or.inr e)), hn.2.2.1.1⟩
  rw [IsCycleList.cons_iff] at h
  constructor
  · cases L with
    | nil => exact IsCycleList.nil _
    | cons x s =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, List.map_append,
        List.append_assoc] at h
      obtain ⟨hh, ht⟩ := h
      have hlen : (σ x :: s.map σ).length = (s ++ [b]).length := by simp
      have e := (List.append_inj (s₁ := σ x :: s.map σ) (s₂ := s ++ [b])
        (t₁ := σ b :: M.map σ) (t₂ := M ++ [a]) (by simpa using ht) hlen).1
      have := map_gluedSucc_of_map_eq_right hab hL (M := x :: s) (by simpa using e)
      have ne : σ a ≠ a := fun e' => hL.1 (List.mem_cons.2 (Or.inl (e'.symm.trans hh)))
      rw [IsCycleList, this, if_neg ne, hh]
      simp [List.rotate_cons_succ]
  · cases M with
    | nil => exact IsCycleList.nil _
    | cons y t =>
      have hlen : ((a :: L).map σ).length = (L ++ [b]).length := by simp
      have e := (List.append_inj (s₁ := (a :: L).map σ) (s₂ := L ++ [b])
        (t₁ := (b :: y :: t).map σ) (t₂ := y :: t ++ [a]) (by simpa using h) hlen).2
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at e
      have := map_gluedSucc_of_map_eq_left hab hM (M := y :: t) (by simpa using e.2)
      have ne : σ b ≠ b := fun e' => hM.2 (List.mem_cons.2 (Or.inl (e'.symm.trans e.1)))
      rw [IsCycleList, this, if_neg ne, e.1]
      simp [List.rotate_cons_succ]

omit [Finite α] in
/-- Gluing intervals on different cycles makes a window exactly when both were alone. -/
theorem newWindows_append {L M : List α} (h : IsCycleList σ (a :: L))
    (h' : IsCycleList σ (b :: M)) (hn : ((a :: L) ++ (b :: M)).Nodup) :
    newWindows σ a b = if L = [] ∧ M = [] then 1 else 0 := by
  simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons,
    List.nodup_append] at hn
  have hab : a ≠ b := fun e => hn.1 (Or.inr (Or.inl e))
  have hjb : jump σ a b b = σ a := by simp [jump]
  have hja : jump σ a b a = σ b := by simp [jump]
  have hb' : σ b ≠ a := fun e => by
    have := h'.apply_mem (List.mem_cons_self : b ∈ b :: M)
    rw [e] at this
    exact hn.1 (Or.inr (List.mem_cons.1 this))
  have hb'' : σ a ≠ b := fun e => by
    have := h.apply_mem (List.mem_cons_self : a ∈ a :: L)
    rw [e] at this
    rcases List.mem_cons.1 this with e' | e'
    · exact hab e'.symm
    · exact hn.2.2.2 b e' b (Or.inl rfl) rfl
  have hA : σ a = a ↔ L = [] := by
    obtain ⟨e, -⟩ := h.split
    rw [e]
    cases L with
    | nil => simp
    | cons x s =>
      simp only [List.cons_append, List.head_cons, reduceCtorEq, iff_false]
      exact fun e' => hn.1 (Or.inl (by simp [e']))
  have hB : σ b = b ↔ M = [] := by
    obtain ⟨e, -⟩ := h'.split
    rw [e]
    cases M with
    | nil => simp
    | cons x s =>
      simp only [List.cons_append, List.head_cons, reduceCtorEq, iff_false]
      exact fun e' => hn.2.2.1.1 (by simp [e'])
  rw [newWindows, hja, if_neg hb', Nat.zero_add]
  by_cases h₃ : σ a = a
  · rw [bypass_of_apply_eq _ (hjb.trans h₃), hja]
    simp [hA.1 h₃, ← hB]
  · rw [bypass_of_apply_ne _ (hjb ▸ h₃) hab.symm, hjb, if_neg hb'']
    simp [← hA, h₃]

omit [Finite α] in
/-- Gluing intervals on one cycle makes a window for each empty piece. -/
theorem newWindows_split {L M : List α} (h : IsCycleList σ (a :: (L ++ b :: M)))
    (hn : (a :: (L ++ b :: M)).Nodup) :
    newWindows σ a b = (if M = [] then 1 else 0) + if L = [] then 1 else 0 := by
  simp only [List.nodup_cons, List.mem_append, List.mem_cons, List.nodup_append] at hn
  have hab : a ≠ b := fun e => hn.1 (Or.inr (Or.inl e))
  have hjb : jump σ a b b = σ a := by simp [jump]
  have hja : jump σ a b a = σ b := by simp [jump]
  rw [IsCycleList.cons_iff] at h
  have hlen : ((a :: L).map σ).length = (L ++ [b]).length := by simp
  obtain ⟨e₁, e₂⟩ := List.append_inj (s₁ := (a :: L).map σ) (s₂ := L ++ [b])
    (t₁ := (b :: M).map σ) (t₂ := M ++ [a]) (by simpa using h) hlen
  have hA : σ a = b ↔ L = [] := by
    cases L with
    | nil => simpa using e₁
    | cons x s =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at e₁
      simp only [e₁.1, reduceCtorEq, iff_false]
      exact fun e' => hn.2.2.2 x (by simp) b (Or.inl rfl) e'
  have hA' : σ a ≠ a := by
    cases L with
    | nil => rw [hA.2 rfl]; exact hab.symm
    | cons x s =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at e₁
      rw [e₁.1]
      exact fun e' => hn.1 (Or.inl (by simp [e']))
  have hB : σ b = a ↔ M = [] := by
    cases M with
    | nil => simpa using e₂
    | cons x s =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at e₂
      simp only [e₂.1, reduceCtorEq, iff_false]
      exact fun e' => hn.1 (Or.inr (Or.inr (by simp [e'])))
  rw [newWindows, hja, bypass_of_apply_ne _ (hjb ▸ hA') hab.symm, hjb]
  simp only [hA, hB]

end Glue

section Products

open Finset

variable {β : Type*} [CommMonoid β] (f : List α → β)

open Classical in
/-- The product of `f` over the cycles of `σ` through the points of `s`. -/
noncomputable def cycleProd (s : Finset α) : β :=
  ∏ o ∈ s.image (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)), f (orbitList σ o.out)

variable {σ f}

/-- The product over the cycles in a set is the product over any family of nonempty cycle lists
which fills the set once. -/
theorem prod_map_eq_cycleProd (hf : ∀ L n, f (L.rotate n) = f L) :
    ∀ {Ls : List (List α)} {s : Finset α}, (∀ L ∈ Ls, IsCycleList σ L) → (∀ L ∈ Ls, L ≠ []) →
      Ls.flatten.Nodup → (∀ x, x ∈ Ls.flatten ↔ x ∈ s) → (Ls.map f).prod = cycleProd σ f s := by
  classical
  intro Ls
  induction Ls with
  | nil =>
    intro s _ _ _ hs
    have : s = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      simpa using (hs x).2 hx
    simp [cycleProd, this]
  | cons L Ls ih =>
    intro s hc hne hn hs
    rw [List.flatten_cons, List.nodup_append] at hn
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L (hne L List.mem_cons_self)
    have hL := hc L List.mem_cons_self
    have ih' := ih (s := s.filter fun y => y ∉ L) (fun M hM => hc M (List.mem_cons_of_mem L hM))
      (fun M hM => hne M (List.mem_cons_of_mem L hM)) hn.2.1 fun y => by
        have := hs y
        simp only [List.flatten_cons, List.mem_append] at this
        rw [Finset.mem_filter, ← this]
        exact ⟨fun h => ⟨Or.inr h, fun h' => hn.2.2 y h' y h rfl⟩,
          fun h => h.1.resolve_left h.2⟩
    let o : Quotient (Equiv.Perm.SameCycle.setoid σ) := Quotient.mk _ x
    have hmem : ∀ {y : α}, y ∈ L ↔ Quotient.mk _ y = o := fun {y} => by
      rw [hL.mem_iff_sameCycle σ hx, Quotient.eq]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    have hnot : o ∉ (s.filter fun y => y ∉ L).image (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) := by
      simp only [Finset.mem_image, Finset.mem_filter, not_exists, not_and, and_imp]
      exact fun y _ hy e => hy (hmem.2 e)
    have himage : s.image (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) =
        insert o ((s.filter fun y => y ∉ L).image (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))) := by
      ext q
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases hyL : y ∈ L
        · exact Or.inl (hmem.1 hyL)
        · exact Or.inr ⟨y, ⟨hy, hyL⟩, rfl⟩
      · rintro (rfl | ⟨y, ⟨hy, _⟩, rfl⟩)
        · exact ⟨x, (hs x).1 (by simp [hx]), rfl⟩
        · exact ⟨y, hy, rfl⟩
    have hout : o.out ∈ L := hmem.2 (Quotient.out_eq _)
    obtain ⟨n, e⟩ := hL.exists_rotate_eq σ hn.1 hout
    rw [List.map_cons, List.prod_cons, ih', cycleProd, cycleProd, himage,
      Finset.prod_insert hnot, ← e, hf]

end Products

end OpenClosedTFT
