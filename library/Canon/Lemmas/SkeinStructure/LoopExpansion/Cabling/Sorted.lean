import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.OrderDual

/-!
# Lists of labels sorted by their heights on strands

Labels are sent to points of strands by a map `pos`. A list holds the labels of one strand from
the top when its members are the labels there and their heights decrease along it. Such a list is
unique, and it is carried along by maps that keep the strand and the order.

## Main results

* `SkeinStructure.LoopExpansion.IsStrandList.unique`: uniqueness.
* `SkeinStructure.LoopExpansion.IsStrandList.map`: naturality.
* `SkeinStructure.LoopExpansion.IsStrandList.exists_eq_append`: two labels with no height between
  them are neighbours.
-/

namespace SkeinStructure.LoopExpansion

variable {L L' ι : Type*} {pos : L → ι × ℕ} {pos' : L' → ι × ℕ} {i : ι}

/-- `l` lists the labels sent to the strand `i`, from the top. -/
structure IsStrandList (pos : L → ι × ℕ) (i : ι) (l : List L) : Prop where
  /-- The members are the labels on the strand. -/
  mem_iff : ∀ a, a ∈ l ↔ (pos a).1 = i
  /-- The heights decrease. -/
  sorted : l.Pairwise fun a b => (pos b).2 < (pos a).2

namespace IsStrandList

/-- Such a list has no repetition. -/
theorem nodup {l : List L} (h : IsStrandList pos i l) : l.Nodup :=
  h.sorted.imp fun {a b} (hab : (pos b).2 < (pos a).2) (e : a = b) =>
    lt_irrefl (pos b).2 (by rw [e] at hab; exact hab)

/-- A strand has one such list. -/
theorem unique {l l' : List L} (h : IsStrandList pos i l) (h' : IsStrandList pos i l') :
    l = l' := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab hba.asymm) h.sorted
    h'.sorted ?_
  exact (List.perm_ext_iff_of_nodup h.nodup h'.nodup).2 fun a => by rw [h.mem_iff, h'.mem_iff]

/-- A bijection of labels that keeps strands and the orders on them carries the lists along. -/
theorem map {l : List L} (h : IsStrandList pos i l) (g : L ≃ L')
    (hfst : ∀ a, (pos' (g a)).1 = (pos a).1)
    (hmono : ∀ a b, (pos a).1 = (pos b).1 → (pos b).2 < (pos a).2 →
      (pos' (g b)).2 < (pos' (g a)).2) :
    IsStrandList pos' i (l.map g) where
  mem_iff a := by
    constructor
    · intro ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      rw [hfst, ← h.mem_iff]
      exact hb
    · intro ha
      refine List.mem_map.2 ⟨g.symm a, ?_, g.apply_symm_apply a⟩
      rw [h.mem_iff, ← hfst, g.apply_symm_apply]
      exact ha
  sorted := List.pairwise_map.2 <| h.sorted.imp_of_mem fun {a b} ha hb hab =>
    hmono a b (((h.mem_iff a).1 ha).trans ((h.mem_iff b).1 hb).symm) hab

/-- Two labels on the strand with no height strictly between theirs are neighbours. -/
theorem exists_eq_append {l : List L} (h : IsStrandList pos i l) {p q : L} (hp : (pos p).1 = i)
    (hq : (pos q).1 = i) (hlt : (pos q).2 < (pos p).2)
    (hgap : ∀ a, (pos a).1 = i → a ≠ q → (pos a).2 < (pos p).2 → (pos a).2 < (pos q).2) :
    ∃ l₁ l₂, l = l₁ ++ p :: q :: l₂ := by
  obtain ⟨l₁, t, rfl⟩ := List.append_of_mem ((h.mem_iff p).2 hp)
  have hs := List.pairwise_append.1 h.sorted
  have hq' : q ∈ t := by
    rcases List.mem_append.1 ((h.mem_iff q).2 hq) with h1 | h1
    · exact absurd (hs.2.2 q h1 p List.mem_cons_self) hlt.asymm
    · rcases List.mem_cons.1 h1 with rfl | h1
      · exact absurd hlt (lt_irrefl _)
      · exact h1
  cases t with
  | nil => exact absurd hq' List.not_mem_nil
  | cons a t =>
    have h2 := List.pairwise_cons.1 hs.2.1
    by_cases ha : a = q
    · exact ⟨l₁, t, by rw [ha]⟩
    · exfalso
      have hai : (pos a).1 = i :=
        (h.mem_iff a).1 (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have h3 := hgap a hai ha (h2.1 a List.mem_cons_self)
      rcases List.mem_cons.1 hq' with rfl | h4
      · exact ha rfl
      · exact lt_asymm h3 ((List.pairwise_cons.1 h2.2).1 q h4)

/-- Every strand has a list. -/
theorem exists_isStrandList [Fintype L] [DecidableEq ι] (hpos : Function.Injective pos) (i : ι) :
    ∃ l, IsStrandList pos i l := by
  let _ : LinearOrder {a : L // (pos a).1 = i} := LinearOrder.lift'
    (fun a => OrderDual.toDual (pos a.1).2) fun a b hab =>
      Subtype.ext (hpos (Prod.ext (a.2.trans b.2.symm) (OrderDual.toDual.injective hab)))
  refine ⟨((Finset.univ : Finset {a : L // (pos a).1 = i}).sort (· ≤ ·)).map Subtype.val, ?_, ?_⟩
  · intro a
    constructor
    · intro ha
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact b.2
    · exact fun ha => List.mem_map.2 ⟨⟨a, ha⟩, (Finset.mem_sort _).2 (Finset.mem_univ _), rfl⟩
  · exact List.pairwise_map.2 ((Finset.sortedLT_sort _).pairwise.imp fun h => h)

end IsStrandList

end SkeinStructure.LoopExpansion
