import Canon.Other.Proofs.Lemmas.FiniteType.Doubling.Strand
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

/-!
# Lifts to doubled strands are splittings of a word

Where a map of strands has two strands over each strand that a run passes, the lifts of the chord
ends, read along the two parallel runs, are the ways to split the word read along the run, as
often as they occur.

## Main results

* `Canon.FiniteType.sum_map_twoSplits`: the splittings are numbered by the functions to `Bool`.
* `Canon.FiniteType.Gluing.map_liftEnds_ends`: the lifts read along two parallel runs.
-/

namespace Canon.FiniteType

variable {α β : Type*}

/-- Splitting two words one after the other. -/
theorem twoSplits_append (l l' : List α) : twoSplits (l ++ l') =
    (twoSplits l').bind fun y => (twoSplits l).map fun x => (x.1 ++ y.1, x.2 ++ y.2) := by
  induction l with
  | nil =>
    simp only [List.nil_append, twoSplits, Multiset.map_singleton, Prod.mk.eta]
    rw [Multiset.bind_singleton, Multiset.map_id']
  | cons a l ih =>
    simp only [List.cons_append, twoSplits, ih, Multiset.bind_assoc, Multiset.bind_map,
      Multiset.map_bind]
    exact Multiset.bind_congr fun y _ => Multiset.bind_congr fun x _ => by simp

/-- Splitting a reversed word. -/
theorem twoSplits_reverse (l : List α) :
    twoSplits l.reverse = (twoSplits l).map fun x => (x.1.reverse, x.2.reverse) := by
  induction l with
  | nil => simp [twoSplits]
  | cons a l ih =>
    rw [List.reverse_cons, twoSplits_append, ih]
    simp only [twoSplits, Multiset.singleton_bind, Multiset.insert_eq_cons, Multiset.cons_bind,
      Multiset.map_bind, Multiset.map_map, Multiset.map_cons, Multiset.map_singleton]
    rw [Multiset.bind_cons]
    simp [Multiset.bind_singleton]

variable {M : Type*} [AddCommMonoid M]

/-- The splittings are numbered by the choices of a side for every place. -/
theorem sum_map_twoSplits (l : List α) (g : List α × List α → M) :
    ((twoSplits l).map g).sum = ∑ b : Fin l.length → Bool,
      g (((List.finRange _).filter fun i => b i).map l.get,
        ((List.finRange _).filter fun i => !b i).map l.get) := by
  induction l generalizing g with
  | nil => simp [twoSplits]
  | cons a l ih =>
    refine Eq.trans ?_ ((Fin.consEquiv fun _ : Fin (l.length + 1) => Bool).sum_comp _)
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    simp only [twoSplits, Multiset.map_bind, Multiset.sum_bind, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
    rw [ih fun x => g (a :: x.1, x.2) + g (x.1, a :: x.2)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [List.finRange_succ, List.filter_map, Function.comp_def, List.map_map]
    rfl

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] [Fintype ι'] {f : ι' → ι}
  {L : List (ι × α)} {w : ι' → List α}

/-- The strand over an undoubled strand takes all its ends. -/
theorem eq_of_mem_liftEnds (hw : w ∈ liftEnds f L) {j : ι'} (hj : ∀ i, f i = f j → i = j) :
    w j = (L.filter fun x => x.1 = f j).map Prod.snd := by
  induction L generalizing w with
  | nil => simp_all [liftEnds]
  | cons x L ih =>
    obtain ⟨s, a⟩ := x
    simp only [liftEnds, Multiset.mem_bind, Multiset.mem_map, Finset.mem_val,
      Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨v, hv, i, rfl, rfl⟩ := hw
    by_cases h : f i = f j
    · obtain rfl := hj i h
      simp [ih hv]
    · have hne : j ≠ i := fun e => h (congrArg f e.symm)
      simp [h, Function.update_of_ne hne, ih hv]

/-- The ends over a strand are as many as those on it. -/
theorem sum_length_of_mem_liftEnds (hw : w ∈ liftEnds f L) (s : ι) :
    ∑ j with f j = s, (w j).length = (L.filter fun x => x.1 = s).length := by
  induction L generalizing w with
  | nil => simp_all [liftEnds]
  | cons x L ih =>
    obtain ⟨t, a⟩ := x
    simp only [liftEnds, Multiset.mem_bind, Multiset.mem_map, Finset.mem_val,
      Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨v, hv, i, rfl, rfl⟩ := hw
    have key : ∀ j, (Function.update v i (a :: v i) j).length =
        (v j).length + if j = i then 1 else 0 := fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    simp only [key, Finset.sum_add_distrib, ih hv, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and, List.filter_cons]
    split_ifs <;> simp_all

/-- If no tag is doubled there is one lift. -/
theorem card_liftEnds_eq_one (h : ∀ s ∈ L.map Prod.fst,
    (Finset.univ.filter fun j => f j = s).card = 1) : (liftEnds f L).card = 1 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨s, a⟩ := x
    simp only [List.map_cons, List.forall_mem_cons] at h
    simpa [liftEnds, Multiset.card_bind, ih h.2, Finset.card_def] using h.1

/-- Only the ends of each tag and their order matter. -/
theorem liftEnds_flatMap_perm {S S' : List ι} (h : S.Perm S') (hS : S.Nodup) (u : ι → List α) :
    liftEnds f (S.flatMap fun s => (u s).map fun a => (s, a)) =
      liftEnds f (S'.flatMap fun s => (u s).map fun a => (s, a)) := by
  induction h with
  | nil => rfl
  | cons s _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons, liftEnds_append, ih (List.nodup_cons.1 hS).2,
      ← liftEnds_append]
  | swap s t l =>
    simp only [List.flatMap_cons]
    rw [← List.append_assoc, ← List.append_assoc, liftEnds_append,
      liftEnds_append_comm ?_, ← liftEnds_append]
    intro r hr hr'
    simp only [List.mem_map] at hr hr'
    obtain ⟨⟨_, _⟩, ⟨_, _, h⟩, rfl⟩ := hr
    obtain ⟨⟨_, _⟩, ⟨_, _, h'⟩, e⟩ := hr'
    simp only [List.nodup_cons, List.mem_cons, not_or] at hS
    simp only [Prod.mk.injEq] at h h' e
    exact hS.1.1 (h.1.trans (e.symm.trans h'.1.symm))
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ hS).trans (ih₂ (h₁.nodup_iff.1 hS))

/-- The lifts of the ends on one doubled strand are the splittings of its word. -/
theorem liftEnds_doubled {s : ι} {i j : ι'} (hij : i ≠ j)
    (hf : ∀ x, f x = s ↔ x = i ∨ x = j) (l : List α) :
    liftEnds f (l.map fun a => (s, a)) =
      (twoSplits l).map fun x => Function.update (Function.update (fun _ => []) i x.1) j x.2 := by
  induction l with
  | nil => simp [liftEnds, twoSplits]
  | cons a l ih =>
    have hfib : (Finset.univ.filter fun x => f x = s) = {i, j} := by ext x; simp [hf]
    simp only [List.map_cons, liftEnds, ih, twoSplits, Multiset.bind_map, Multiset.map_bind, hfib]
    refine Multiset.bind_congr fun x _ => ?_
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem (by simpa using hij), Finset.singleton_val]
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.insert_eq_cons]
    refine congrArg₂ (fun y z => y ::ₘ ({z} : Multiset _)) (funext fun y => ?_) (funext fun y => ?_)
    · by_cases hi : y = i <;> by_cases hj : y = j <;> simp_all
    · by_cases hi : y = i <;> by_cases hj : y = j <;> simp_all

namespace Gluing

variable {m m' : ℕ}

/-- The ends on one strand. -/
theorem filter_ends (v : (Skeleton.strands m).Component → List α) (s : Fin m) :
    (ChordWord.ends v).filter (fun x => x.1 = s) = (v (.inr s)).map fun a => (s, a) := by
  suffices ∀ S : List (Fin m), S.Nodup →
      (S.flatMap fun r => (v (.inr r)).map fun a => (r, a)).filter (fun x => x.1 = s) =
        if s ∈ S then (v (.inr s)).map fun a => (s, a) else [] by
    simpa [ChordWord.ends] using this _ (List.nodup_finRange m)
  intro S hS
  induction S with
  | nil => simp
  | cons r S ih =>
    obtain ⟨hr, hS⟩ := List.nodup_cons.1 hS
    rw [List.flatMap_cons, List.filter_append, ih hS, List.filter_map]
    by_cases h : r = s
    · subst h; simp [hr, Function.comp_def]
    · simp [h, Ne.symm h, Function.comp_def]

/-- The words read along a run through strands of a lift, on the side that `κ` selects. -/
def readLift (P : List (Fin m × Bool)) (κ : Fin m → Fin m') (w : Fin m' → List α) : List α :=
  P.flatMap fun z => piece (Sum.elim (fun c => c.elim0) w) (κ z.1, z.2)

/-- A read word sees only the strands that it passes. -/
theorem readLift_congr {P : List (Fin m × Bool)} {κ : Fin m → Fin m'} {w w' : Fin m' → List α}
    (h : ∀ z ∈ P, w (κ z.1) = w' (κ z.1)) : readLift P κ w = readLift P κ w' :=
  List.flatMap_congr fun z hz => by simp [piece, h z hz]

variable {f : Fin m' → Fin m} {κ μ : Fin m → Fin m'}

/-- Lifts of the strands of a run, read along both parallels. -/
theorem map_liftEnds_run (v : (Skeleton.strands m).Component → List α)
    (P : List (Fin m × Bool)) (hP : (P.map Prod.fst).Nodup)
    (hf : ∀ z ∈ P, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1) :
    (liftEnds f ((P.map Prod.fst).flatMap fun s => (v (.inr s)).map fun a => (s, a))).map
      (fun w => (readLift P κ w, readLift P μ w)) = twoSplits (P.flatMap (piece v)) := by
  induction P with
  | nil => simp [liftEnds, twoSplits, readLift]
  | cons z P ih =>
    simp only [List.map_cons, List.nodup_cons] at hP
    simp only [List.forall_mem_cons] at hf
    obtain ⟨⟨hne, hfz⟩, hf⟩ := hf
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, liftEnds_append, twoSplits_append,
      ← ih hP.2 hf, Multiset.bind_map, Multiset.map_bind, liftEnds_doubled hne hfz]
    refine Multiset.bind_congr fun y hy => ?_
    rw [Multiset.map_map, Multiset.map_map]
    have hsplit : twoSplits (piece v z) = (twoSplits (v (.inr z.1))).map
        fun x => if z.2 then x else (x.1.reverse, x.2.reverse) := by
      unfold piece
      split_ifs <;> simp [twoSplits_reverse]
    rw [hsplit, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    have hy0 : ∀ u, f u = z.1 → y u = [] := fun u hu => eq_nil_of_mem_liftEnds hy fun h => hP.1 (by
      simp only [List.mem_map, List.mem_flatMap] at h
      obtain ⟨⟨_, _⟩, ⟨r, hr, _, _, e⟩, hu'⟩ := h
      simp only [Prod.mk.injEq] at e
      obtain rfl := (hu.symm.trans hu'.symm).trans e.1.symm
      exact List.mem_map.2 hr)
    have hx0 : ∀ t ∈ P, ∀ u, f u = t.1 →
        Function.update (Function.update (fun _ => []) (κ z.1) x.1) (μ z.1) x.2 u = [] :=
      fun t ht u hu => by
        have hu' : f u ≠ z.1 := fun e => hP.1 (List.mem_map.2 ⟨t, ht, hu.symm.trans e⟩)
        rw [Function.update_of_ne fun e => hu' ((hfz u).2 (.inr e)),
          Function.update_of_ne fun e => hu' ((hfz u).2 (.inl e))]
    simp only [Function.comp_apply, readLift, List.flatMap_cons, Prod.mk.injEq]
    refine ⟨congrArg₂ _ ?_ ?_, congrArg₂ _ ?_ ?_⟩
    · simp [piece, hy0 (κ z.1) ((hfz _).2 (.inl rfl)), Function.update_of_ne hne]
      split_ifs <;> simp
    · exact readLift_congr fun t ht => by simp [hx0 t ht _ (((hf t ht).2 _).2 (.inl rfl))]
    · simp [piece, hy0 (μ z.1) ((hfz _).2 (.inr rfl))]
      split_ifs <;> simp
    · exact readLift_congr fun t ht => by simp [hx0 t ht _ (((hf t ht).2 _).2 (.inr rfl))]

/-- The lifts of all ends, when exactly the strands of a run are doubled, read along the two
parallels of the run. -/
theorem map_liftEnds_ends (v : (Skeleton.strands m).Component → List α)
    (P : List (Fin m × Bool)) (hP : (P.map Prod.fst).Nodup)
    (hf : ∀ z ∈ P, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1)
    (hκ : ∀ s, s ∉ P.map Prod.fst → ∀ x, f x = s ↔ x = κ s) :
    (liftEnds f (ChordWord.ends v)).map (fun w => (readLift P κ w, readLift P μ w)) =
      twoSplits (P.flatMap (piece v)) := by
  set R := (List.finRange m).filter fun s => s ∉ P.map Prod.fst
  have hperm : (List.finRange m).Perm (P.map Prod.fst ++ R) :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange m)
      (List.nodup_append'.2 ⟨hP, (List.nodup_finRange m).filter _, fun s hs hs' =>
        absurd hs (by simpa using (List.mem_filter.1 hs').2)⟩)).2 fun s => by simp; tauto
  rw [ChordWord.ends, liftEnds_flatMap_perm hperm (List.nodup_finRange m), List.flatMap_append,
    liftEnds_append]
  have hR : ∀ s ∈ (R.flatMap fun s => (v (.inr s)).map fun a => (s, a)).map Prod.fst,
      s ∉ P.map Prod.fst := fun s hs => by
    simp only [List.mem_map, List.mem_flatMap] at hs
    obtain ⟨_, ⟨r, hr, _, _, rfl⟩, rfl⟩ := hs
    simpa [R] using hr
  obtain ⟨y, hy⟩ := Multiset.card_eq_one.1 (card_liftEnds_eq_one (f := f) fun s hs =>
    Finset.card_eq_one.2 ⟨κ s, Finset.ext fun x => by simp [hκ s (hR s hs) x]⟩)
  have hy0 : ∀ t ∈ P, ∀ u, f u = t.1 → y u = [] := fun t ht u hu =>
    eq_nil_of_mem_liftEnds (hy ▸ Multiset.mem_singleton_self y) fun h =>
      hR _ h (List.mem_map.2 ⟨t, ht, hu.symm⟩)
  rw [hy, Multiset.singleton_bind, Multiset.map_map, ← map_liftEnds_run v P hP hf]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq]
  exact ⟨readLift_congr fun t ht => by simp [hy0 t ht _ (((hf t ht).2 _).2 (.inl rfl))],
    readLift_congr fun t ht => by simp [hy0 t ht _ (((hf t ht).2 _).2 (.inr rfl))]⟩

end Gluing

end Canon.FiniteType
