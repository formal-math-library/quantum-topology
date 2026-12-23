import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Gluing
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The loop of a closed braid whose strands form one circle

A braid on `n` strands with permutation `π` is closed by `n` return strands `n, …, 2n - 1`: the
bottom of the braid strand at place `j` goes up the return strand of that bottom place to the top
at the same place. The loop runs down the braid strands, each named by its top place, and up the
return strands.
-/

namespace Canon.FiniteType.StrandLoop

variable {n : ℕ}

/-- The braid strands among the strands of a closed braid. -/
abbrev braidStrand (j : Fin n) : Fin (n + n) := Fin.castAdd n j

/-- The return strands among the strands of a closed braid. -/
abbrev returnStrand (j : Fin n) : Fin (n + n) := Fin.natAdd n j

/-- The place of the `k`-th braid strand met from the top place `j`. -/
def visit (π : Equiv.Perm (Fin n)) (j : Fin n) (k : ℕ) : Fin n := (π⁻¹ ^ k) j

/-- Where the inverse of a permutation has one orbit, the first `n` visits meet every place
once. -/
theorem visit_bijective {π : Equiv.Perm (Fin n)} (hπ : ∀ i j, π.SameCycle i j) (j : Fin n) :
    Function.Bijective fun k : Fin n => visit π j k := by
  have hc : π⁻¹.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    Equiv.Perm.IsCycleOn.inv ⟨by simp, fun i _ k _ => hπ i k⟩
  refine Finite.injective_iff_bijective.1 fun a b h => Fin.ext ?_
  have := (hc.pow_apply_eq_pow_apply (Finset.mem_univ j)).1 h
  rwa [Finset.card_univ, Fintype.card_fin, Nat.ModEq, Nat.mod_eq_of_lt a.2,
    Nat.mod_eq_of_lt b.2] at this

/-- The loop of a closed braid whose permutation has one orbit, started at the top place `j`. -/
def ofClosure (π : Equiv.Perm (Fin n)) (hπ : ∀ i j, π.SameCycle i j) (j : Fin n) :
    StrandLoop (n + n) where
  strands := (List.finRange n).flatMap fun k : Fin n =>
    [braidStrand (visit π j k), returnStrand (visit π j (k + 1))]
  nodup := by
    have h := (visit_bijective hπ j).1
    have h' : Function.Injective fun k : Fin n => visit π j (k + 1) := fun a b e => h <| by
      simpa [visit, pow_succ'] using e
    have hne : ∀ a b : Fin n, braidStrand a ≠ returnStrand b := fun a b e => by
      have := congrArg Fin.val e
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => by simpa using hne _ _, (List.nodup_finRange n).imp fun {a b} hab => ?_⟩
    intro x ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with e | e
    · exact hab (h (Fin.castAdd_injective n n e))
    · exact hne _ _ e
    · exact hne _ _ e.symm
    · exact hab (h' (Fin.natAdd_injective n n e))
  mem x := by
    have h := (visit_bijective hπ j).2
    refine Fin.addCases (fun a => ?_) (fun a => ?_) x
    · obtain ⟨k, rfl⟩ := h a
      exact List.mem_flatMap.2 ⟨k, List.mem_finRange k, by simp⟩
    · obtain ⟨k, hk⟩ := h (π a)
      refine List.mem_flatMap.2 ⟨k, List.mem_finRange k, ?_⟩
      have : visit π j (k + 1) = a := by
        have e : visit π j (k + 1) = π⁻¹ (visit π j k) := by simp [visit, pow_succ']
        rw [e, show visit π j k = π a from hk]
        simp
      simp [this]
  isUp := Fin.addCases (fun _ => false) fun _ => true

/-- The loop of a closed braid written over the natural numbers. -/
theorem strands_ofClosure (π : Equiv.Perm (Fin n)) (hπ : ∀ i j, π.SameCycle i j) (j : Fin n) :
    (ofClosure π hπ j).strands = (List.range n).flatMap fun k =>
      [braidStrand (visit π j k), returnStrand (visit π j (k + 1))] := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  rfl

end Canon.FiniteType.StrandLoop
