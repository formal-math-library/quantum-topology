import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.JunctionForm
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingCircle

/-!
# The components beside the axis

The component `0` is the axis.  The pieces of each other component are listed among the pieces
off the axis; an axis of two pieces is the pair in one rotation or the other; and when the bundle
winds zero times on every component, so do the halves of the pieces.

## Main definitions

* `SkeinStructure.LoopExpansion.offAxisList comp o i`: the pieces of the component `i.succ`.

## Main statements

* `SkeinStructure.LoopExpansion.map_offAxisList`: they are those of the component.
* `SkeinStructure.LoopExpansion.isRotated_of_two_pieces`: an axis of two pieces.
* `SkeinStructure.LoopExpansion.sum_halfWinding_eq_zero`: the windings at the halves.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Beads

variable {ι : Type} {m : ℕ} {comp : ι → Fin (m + 1)} {o : Fin (m + 1) → List ι}

/-- The pieces of the component `i.succ`, as pieces off the axis. -/
def offAxisList (comp : ι → Fin (m + 1)) (o : Fin (m + 1) → List ι) (i : Fin m) :
    List {s // comp s ≠ 0} :=
  (o i.succ).filterMap fun s => if h : comp s ≠ 0 then some ⟨s, h⟩ else none

/-- A piece of the component `i.succ` is off the axis. -/
theorem comp_ne_zero_of_mem (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    {i : Fin m} {s : ι} (hs : s ∈ o i.succ) : comp s ≠ 0 :=
  comp_eq_of_mem hc ho hs ▸ Fin.succ_ne_zero i

/-- The pieces off the axis are those of the component. -/
theorem map_offAxisList [DecidableEq ι] (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s)) (i : Fin m) :
    (o i.succ).map (fun s => if h : comp s ≠ 0 then some ⟨s, h⟩ else none) =
      (offAxisList comp o i).map some := by
  unfold offAxisList
  have h : ∀ l : List ι, (∀ s ∈ l, comp s ≠ 0) →
      l.map (fun s => if h : comp s ≠ 0 then some (⟨s, h⟩ : {s // comp s ≠ 0}) else none) =
        (l.filterMap fun s => if h : comp s ≠ 0 then some ⟨s, h⟩ else none).map some := by
    intro l hl
    induction l with
    | nil => rfl
    | cons s l ih =>
      have hs := hl s List.mem_cons_self
      rw [List.map_cons, List.filterMap_cons, dif_pos hs, ih fun t ht =>
        hl t (List.mem_cons_of_mem _ ht)]
      rfl
  exact h _ fun s hs => comp_ne_zero_of_mem hc ho hs

/-- Their underlying pieces. -/
theorem map_val_offAxisList [DecidableEq ι] (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    (i : Fin m) : (offAxisList comp o i).map Subtype.val = o i.succ := by
  have h : ∀ l : List ι, (∀ s ∈ l, comp s ≠ 0) →
      (l.filterMap fun s => if h : comp s ≠ 0 then some (⟨s, h⟩ : {s // comp s ≠ 0}) else none).map
        Subtype.val = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons s l ih =>
      rw [List.filterMap_cons, dif_pos (hl s List.mem_cons_self)]
      exact congrArg (s :: ·) (ih fun t ht => hl t (List.mem_cons_of_mem _ ht))
  exact h _ fun s hs => comp_ne_zero_of_mem hc ho hs

/-- The pieces off the axis cut the other components. -/
theorem isCutting_offAxisList [DecidableEq ι] (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s)) :
    IsCutting (offAxisList comp o) := by
  have hmem : ∀ i (t : {s // comp s ≠ 0}), t ∈ offAxisList comp o i → t.1 ∈ o i.succ :=
    fun i t ht => map_val_offAxisList hc ho i ▸ List.mem_map_of_mem ht
  refine ⟨fun i => ?_, fun i j hij t ht ht' => ?_, fun t => ?_⟩
  · exact List.Nodup.of_map Subtype.val ((map_val_offAxisList hc ho i).symm ▸ hc.nodup i.succ)
  · exact hc.disjoint _ _ (fun e => hij (Fin.succ_injective m e)) (hmem i t ht) (hmem j t ht')
  · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 t.2
    refine ⟨i, ?_⟩
    have h : t.1 ∈ (offAxisList comp o i).map Subtype.val := by
      rw [map_val_offAxisList hc ho i, hi]
      exact ho t.1
    obtain ⟨t', ht', e⟩ := List.mem_map.1 h
    exact Subtype.ext e ▸ ht'

/-- **An axis of two pieces.** -/
theorem isRotated_of_two_pieces (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    {x : Fin (m + 1)} {a b : ι} (hab : a ≠ b) (hx : ∀ s, comp s = x ↔ s = a ∨ s = b) :
    (o x).IsRotated [b, a] := by
  have hmem : ∀ s, s ∈ o x ↔ s ∈ [b, a] := fun s => by
    rw [mem_ring_iff hc ho s, hx, List.mem_cons, List.mem_singleton, or_comm]
  have hp : (o x).Perm [b, a] := (List.perm_ext_iff_of_nodup (hc.nodup x)
    (by simp [hab.symm])).2 hmem
  rcases hox : o x with _ | ⟨u, _ | ⟨v, _ | ⟨y, r⟩⟩⟩
  · exact absurd (hox ▸ hp.length_eq) (by simp)
  · exact absurd (hox ▸ hp.length_eq) (by simp)
  · rw [hox] at hp hmem
    have hu : u ∈ [b, a] := (hmem u).1 List.mem_cons_self
    have hv : v ∈ [b, a] := (hmem v).1 (by simp)
    have huv : u ≠ v := by
      have := hox ▸ hc.nodup x
      simpa using this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact List.IsRotated.refl _
    · exact ⟨1, rfl⟩
    · exact absurd rfl huv
  · exact absurd (hox ▸ hp.length_eq) (by simp)

variable {k : Type*} [Field k]

/-- The windings at the two halves of a piece sum to its signed winding. -/
theorem sum_halfWinding_componentHalves {T R : Type} (r : T → Bool) (w : T → k) (c : R → List T)
    (i : R) : ((componentHalves r c i).map (halfWinding r w)).sum =
      ((c i).map fun t => if r t then -w t else w t).sum := by
  unfold componentHalves
  induction c i with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    by_cases h : r t = true <;> simp [halfWinding, h]

/-- **The windings at the halves.** When the pieces of `S` wind zero times on every component, so
do the halves. -/
theorem sum_halfWinding_eq_zero [DecidableEq ι] (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    (u : ι → Bool) {S : Finset ι}
    (hsum : ∀ i : Fin m, ∑ s ∈ S with comp s = i.succ, (if u s then (-1 : ℤ) else 1) = 0)
    (i : Fin m) :
    ((componentHalves (fun t : {s // comp s ≠ 0} => u t.1) (offAxisList comp o) i).map
      (halfWinding (fun t : {s // comp s ≠ 0} => u t.1)
        fun t => if t.1 ∈ S then (1 : k) else 0)).sum = 0 := by
  rw [sum_halfWinding_componentHalves]
  have key : ((o i.succ).map fun s =>
      if s ∈ S then (if u s then (-1 : k) else 1) else 0).sum = 0 := by
    rw [← List.sum_toFinset _ (hc.nodup i.succ), ← Finset.sum_filter]
    have hset : (o i.succ).toFinset.filter (· ∈ S) = S.filter fun s => comp s = i.succ := by
      ext s
      simp only [Finset.mem_filter, List.mem_toFinset, mem_ring_iff hc ho s]
      exact and_comm
    rw [hset]
    have h := congrArg (Int.cast : ℤ → k) (hsum i)
    rw [Int.cast_sum, Int.cast_zero] at h
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h
    split_ifs <;> simp
  refine Eq.trans ?_ key
  conv_rhs => rw [← map_val_offAxisList hc ho i, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply]
  split_ifs <;> simp

end SkeinStructure.LoopExpansion

end
