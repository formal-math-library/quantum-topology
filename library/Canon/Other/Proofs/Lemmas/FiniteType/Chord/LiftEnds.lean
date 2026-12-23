import Canon.Other.Proofs.Lemmas.FiniteType.Chord.FourTermTravel

/-!
# Lifting chord ends along a map of components

For a map `f : ι' → ι` of index sets of strands and a list of chord ends tagged by elements of
`ι`, `liftEnds` lists all ways of giving each end a tag over its own, keeping the order. It
respects concatenation and turns a travelling end into travelling ends of the lifts.
-/

namespace Canon.FiniteType

variable {ι ι' α β : Type*} [DecidableEq ι] [DecidableEq ι'] [Fintype ι'] [DecidableEq α]
  [DecidableEq β] {M : Type*} [AddCommGroup M]

/-- All ways to replace the tag `s` of every end in the list by some `j` with `f j = s`: each
gives, for every `j`, the list of the ends now tagged `j`, in their old order. -/
def liftEnds (f : ι' → ι) : List (ι × α) → Multiset (ι' → List α)
  | [] => {fun _ => []}
  | (s, a) :: l => (liftEnds f l).bind fun w =>
      (Finset.univ.filter fun j => f j = s).val.map fun j => Function.update w j (a :: w j)

/-- The sum, over the ends named `a` in a list of tagged ends, of `g` of the list with an end
`m` of the same tag put just after it less `g` of that with `m` just before it. -/
def travelEnds (a m : α) : List (ι × α) → (List (ι × α) → M) → M
  | [], _ => 0
  | (s, x) :: l, g =>
    (if x = a then g ((s, x) :: (s, m) :: l) - g ((s, m) :: (s, x) :: l) else 0) +
      travelEnds a m l fun r => g ((s, x) :: r)

variable {f : ι' → ι}

theorem count_liftEnds {L : List (ι × α)} {w : ι' → List α} (hw : w ∈ liftEnds f L) (b : α) :
    ∑ j, (w j).count b = (L.map Prod.snd).count b := by
  induction L generalizing w with
  | nil => simp_all [liftEnds]
  | cons p L ih =>
    obtain ⟨s, a⟩ := p
    simp only [liftEnds, Multiset.mem_bind, Multiset.mem_map] at hw
    obtain ⟨v, hv, j, -, rfl⟩ := hw
    have key : ∀ i, (Function.update v j (a :: v j) i).count b =
        (v i).count b + if i = j then (if a == b then 1 else 0) else 0 := by
      intro i
      by_cases hi : i = j
      · subst hi; simp [List.count_cons]
      · simp [hi]
    simp [key, Finset.sum_add_distrib, ih hv, List.count_cons]

omit [DecidableEq α] in
theorem eq_nil_of_mem_liftEnds {L : List (ι × α)} {w : ι' → List α} (hw : w ∈ liftEnds f L)
    {j : ι'} (hj : f j ∉ L.map Prod.fst) : w j = [] := by
  induction L generalizing w with
  | nil => simp_all [liftEnds]
  | cons p L ih =>
    obtain ⟨s, a⟩ := p
    simp only [liftEnds, Multiset.mem_bind, Multiset.mem_map] at hw
    obtain ⟨v, hv, i, hi, rfl⟩ := hw
    simp only [List.map_cons, List.mem_cons, not_or] at hj
    have : j ≠ i := fun h => hj.1 (by simpa [h] using hi)
    rw [Function.update_of_ne this]
    exact ih hv hj.2

omit [DecidableEq α] [DecidableEq β] in
theorem liftEnds_map (e : α → β) (L : List (ι × α)) :
    liftEnds f (L.map fun p => (p.1, e p.2)) =
      (liftEnds f L).map fun w j => (w j).map e := by
  induction L with
  | nil => simp [liftEnds]
  | cons p L ih =>
    obtain ⟨s, a⟩ := p
    simp only [List.map_cons, liftEnds, ih, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
    refine Multiset.bind_congr fun w _ => Multiset.map_congr rfl fun j _ => funext fun i => ?_
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]

omit [DecidableEq α] in
theorem liftEnds_append (L L' : List (ι × α)) :
    liftEnds f (L ++ L') =
      (liftEnds f L').bind fun y => (liftEnds f L).map fun x j => x j ++ y j := by
  induction L with
  | nil => simp [liftEnds]
  | cons p L ih =>
    obtain ⟨s, a⟩ := p
    simp only [List.cons_append, liftEnds, ih, Multiset.bind_assoc, Multiset.bind_map,
      Multiset.map_bind, Multiset.map_map]
    refine Multiset.bind_congr fun y _ => Multiset.bind_congr fun x _ =>
      Multiset.map_congr rfl fun j _ => funext fun i => ?_
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]

omit [DecidableEq α] in
theorem liftEnds_append_comm {L L' : List (ι × α)}
    (h : ∀ s ∈ L.map Prod.fst, s ∉ L'.map Prod.fst) :
    liftEnds f (L ++ L') = liftEnds f (L' ++ L) := by
  rw [liftEnds_append, liftEnds_append, Multiset.bind_map_comm]
  refine Multiset.bind_congr fun x hx => Multiset.map_congr rfl fun y hy => funext fun j => ?_
  by_cases hj : f j ∈ L.map Prod.fst
  · simp [eq_nil_of_mem_liftEnds hy (h _ hj)]
  · simp [eq_nil_of_mem_liftEnds hx hj]

omit [DecidableEq α] in
theorem liftEnds_flatMap_append {S : List ι} (hS : S.Nodup) (u v : ι → List α) :
    liftEnds f (S.flatMap fun s => (u s ++ v s).map fun a => (s, a)) =
      liftEnds f ((S.flatMap fun s => (u s).map fun a => (s, a)) ++
        S.flatMap fun s => (v s).map fun a => (s, a)) := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    obtain ⟨hs, hS⟩ := List.nodup_cons.1 hS
    have ih := ih hS
    simp only [List.map_append] at ih
    simp only [List.flatMap_cons, List.map_append, List.append_assoc]
    have disj : ∀ t ∈ (List.map (fun a => (s, a)) (v s)).map Prod.fst,
        t ∉ (S.flatMap fun s => (u s).map fun a => (s, a)).map Prod.fst := by
      intro t ht ht'
      simp only [List.mem_map, List.mem_flatMap] at ht ht'
      obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := ht
      obtain ⟨_, ⟨s', hs', _, _, rfl⟩, hst⟩ := ht'
      obtain rfl : s' = s := hst
      exact hs hs'
    have e : liftEnds f ((List.map (fun a => (s, a)) (v s)) ++
        S.flatMap fun s => (u s).map (fun a => (s, a)) ++ (v s).map fun a => (s, a)) =
        liftEnds f ((S.flatMap fun s => (u s).map fun a => (s, a)) ++
          ((List.map (fun a => (s, a)) (v s)) ++
            S.flatMap fun s => (v s).map fun a => (s, a))) := by
      rw [liftEnds_append, ih, ← liftEnds_append, ← List.append_assoc, liftEnds_append,
        liftEnds_append_comm disj, ← liftEnds_append, List.append_assoc]
    rw [liftEnds_append, e, ← liftEnds_append]

omit [DecidableEq ι] in
theorem travelEnds_append (a m : α) (u v : List (ι × α)) (g : List (ι × α) → M) :
    travelEnds a m (u ++ v) g =
      travelEnds a m u (fun r => g (r ++ v)) + travelEnds a m v (fun r => g (u ++ r)) := by
  induction u generalizing g with
  | nil => simp [travelEnds]
  | cons p u ih => obtain ⟨s, x⟩ := p; simp [travelEnds, ih, add_assoc]

omit [DecidableEq ι] in
theorem travelEnds_map_mk (a m : α) (s : ι) (l : List α) (g : List (ι × α) → M) :
    travelEnds a m (l.map fun x => (s, x)) g =
      travel a m l fun r => g (r.map fun x => (s, x)) := by
  induction l generalizing g with
  | nil => simp [travelEnds, travel]
  | cons x l ih => simp [travelEnds, travel, ih]

theorem travelEnds_flatMap {S : List ι} (hS : S.Nodup) (a m : α) (u : ι → List α)
    (g : List (ι × α) → M) :
    travelEnds a m (S.flatMap fun s => (u s).map fun x => (s, x)) g =
      (S.map fun t => travel a m (u t) fun r =>
        g (S.flatMap fun s => (Function.update u t r s).map fun x => (s, x))).sum := by
  induction S generalizing g with
  | nil => simp [travelEnds]
  | cons s S ih =>
    obtain ⟨hs, hS⟩ := List.nodup_cons.1 hS
    rw [List.flatMap_cons, travelEnds_append, travelEnds_map_mk, ih hS, List.map_cons,
      List.sum_cons]
    refine congrArg₂ _ (congrArg _ (funext fun r => congrArg g ?_))
      (congrArg List.sum (List.map_congr_left fun t ht => congrArg _ (funext fun r => ?_)))
    · rw [List.flatMap_cons, Function.update_self]
      refine congrArg _ (List.flatMap_congr fun i hi => ?_)
      rw [Function.update_of_ne fun h : i = s => hs (h ▸ hi)]
    · rw [List.flatMap_cons, Function.update_of_ne fun h : s = t => hs (h ▸ ht)]

theorem travel_sum {κ : Type*} (S : Finset κ) (a m : α) (l : List α)
    (g : κ → List α → M) :
    travel a m l (fun r => ∑ k ∈ S, g k r) = ∑ k ∈ S, travel a m l (g k) := by
  induction l generalizing g with
  | nil => simp [travel]
  | cons x l ih =>
    simp only [travel, ih, Finset.sum_add_distrib]
    by_cases hx : x = a <;> simp [hx]

omit [DecidableEq β] in
/-- Putting an end with each allowed tag in front of a lift commutes with the travelling end. -/
theorem sum_travel_update (S : Finset ι') (a m x : α) (w : ι' → List α)
    (h : (ι' → List α) → M) :
    ∑ j ∈ S, ∑ i, travel a m (Function.update w j (x :: w j) i)
        (fun r => h (Function.update (Function.update w j (x :: w j)) i r)) =
      (if x = a then ∑ j ∈ S, (h (Function.update w j (a :: m :: w j)) -
        h (Function.update w j (m :: a :: w j))) else 0) +
      ∑ i, ∑ j ∈ S, travel a m (w i) (fun r =>
        h (Function.update (Function.update w i r) j (x :: Function.update w i r j))) := by
  rw [Finset.sum_comm (s := Finset.univ)]
  rw [show (if x = a then ∑ j ∈ S, (h (Function.update w j (a :: m :: w j)) -
      h (Function.update w j (m :: a :: w j))) else 0) =
      ∑ j ∈ S, if x = a then h (Function.update w j (a :: m :: w j)) -
      h (Function.update w j (m :: a :: w j)) else 0 by split_ifs <;> simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have key : ∀ i, travel a m (Function.update w j (x :: w j) i)
      (fun r => h (Function.update (Function.update w j (x :: w j)) i r)) =
      (if i = j then (if x = a then h (Function.update w j (a :: m :: w j)) -
        h (Function.update w j (m :: a :: w j)) else 0) else 0) +
      travel a m (w i) (fun r =>
        h (Function.update (Function.update w i r) j (x :: Function.update w i r j))) := by
    intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self, Function.update_idem, travel, if_true]
      split_ifs with hx
      · subst hx; rfl
      · rfl
    · simp only [Function.update_of_ne hi, if_neg hi, zero_add,
        Function.update_of_ne (Ne.symm hi), Function.update_comm (Ne.symm hi)]
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

omit [Fintype ι'] [DecidableEq α] in
/-- Two new ends with independent tags, in the two orders: only equal tags matter. -/
theorem sum_sum_update_sub (S : Finset ι') (a m : α) (w : ι' → List α)
    (h : (ι' → List α) → M) :
    ∑ k ∈ S, ∑ j ∈ S,
        (h (Function.update (Function.update w k (m :: w k)) j
            (a :: Function.update w k (m :: w k) j)) -
          h (Function.update (Function.update w k (a :: w k)) j
            (m :: Function.update w k (a :: w k) j))) =
      ∑ j ∈ S, (h (Function.update w j (a :: m :: w j)) -
        h (Function.update w j (m :: a :: w j))) := by
  let A : ι' → ι' → M := fun k j =>
    h (Function.update (Function.update w k (m :: w k)) j
      (a :: Function.update w k (m :: w k) j))
  let B : ι' → ι' → M := fun k j =>
    h (Function.update (Function.update w k (a :: w k)) j
      (m :: Function.update w k (a :: w k) j))
  show ∑ k ∈ S, ∑ j ∈ S, (A k j - B k j) = _
  calc ∑ k ∈ S, ∑ j ∈ S, (A k j - B k j) = ∑ k ∈ S, ∑ j ∈ S, (A k j - B j k) := by
        simp only [Finset.sum_sub_distrib]
        rw [Finset.sum_comm (f := B)]
    _ = ∑ k ∈ S, (A k k - B k k) := by
        refine Finset.sum_congr rfl fun k hk => Finset.sum_eq_single k (fun j _ hjk => ?_)
          (absurd hk)
        simp [A, B, Function.update_of_ne hjk, Function.update_of_ne (Ne.symm hjk),
          Function.update_comm hjk]
    _ = _ := by simp [A, B]

/-- A travelling end in a list of tagged ends turns into the travelling ends of its lifts. -/
theorem travelEnds_liftEnds (a m : α) (L : List (ι × α)) (h : (ι' → List α) → M) :
    travelEnds a m L (fun L' => ((liftEnds f L').map h).sum) =
      ((liftEnds f L).map fun v =>
        ∑ j, travel a m (v j) fun r => h (Function.update v j r)).sum := by
  induction L generalizing h with
  | nil => simp [travelEnds, liftEnds, travel]
  | cons p L ih =>
    obtain ⟨s, x⟩ := p
    simp only [travelEnds, liftEnds, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map,
      Function.comp_def, Multiset.bind_assoc, Multiset.bind_map, Finset.sum_map_val]
    rw [ih]
    simp only [sum_travel_update, travel_sum]
    split_ifs with hx
    · subst hx
      rw [← Multiset.sum_map_sub, ← Multiset.sum_map_add]
      refine congrArg _ (Multiset.map_congr rfl fun w _ => ?_)
      rw [← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib, sum_sum_update_sub]
    · simp

end Canon.FiniteType
