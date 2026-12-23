import Canon.Other.Proofs.FiniteType.BraidInvariant
import Canon.Other.Proofs.FiniteType.ChordDiagram
import Mathlib.Data.List.Iterate
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Closing up lists of horizontal chords

A list of horizontal chords on strands numbered by their bottom ends, with a permutation that
takes bottom ends to top ends, closes up to a chord diagram on one circle when the permutation is
one cycle: one goes down each strand and continues at the top of the strand below.

## Main definitions

* `Canon.FiniteType.IsClosedUpDiagram`: the diagram of a closed-up list of chords.
* `Canon.SingularWord.chordList`: the chords of a singular braid word, from the top.
* `Canon.SingularWord.switched`: a word with crossings in place of the double points.
-/

namespace Canon

namespace FiniteType

variable {m n : ℕ} (π : Equiv.Perm (Fin m))

/-- The strands met in going down the closure, from the strand with bottom end `i₀`. -/
def closureStrands (i₀ : Fin m) : List (Fin m) :=
  List.iterate π.symm i₀ m

/-- The ends of the chords in the order in which they are met going down the closure. -/
def closureEnds (i₀ : Fin m) (l : Fin n → Fin m × Fin m) : List (Fin n) :=
  (closureStrands π i₀).flatMap fun i =>
    (List.finRange n).filter fun j => decide (i = (l j).1 ∨ i = (l j).2)

/-- `D` is the diagram got by closing up the chords `l`, listed from the top, along `π`. -/
def IsClosedUpDiagram (l : Fin n → Fin m × Fin m) (D : ChordDiagram Skeleton.circle n) : Prop :=
  ∃ (i₀ : Fin m) (w : ChordWord Skeleton.circle (Fin n)),
    w.word (Sum.inl 0) = closureEnds π i₀ l ∧ ChordDiagram.mk w = D

variable {π}

/-- Every strand is a power of the inverse permutation away, less than the number of strands. -/
theorem exists_iterate_symm_eq (hπ : ∀ i j, π.SameCycle i j) (i₀ i : Fin m) :
    ∃ k < m, π.symm^[k] i₀ = i := by
  classical
  obtain ⟨k, hk, h⟩ : ∃ k < m, (π⁻¹ ^ k) i₀ = i := by
    have hon : (π⁻¹).IsCycleOn ((Finset.univ : Finset (Fin m)) : Set (Fin m)) :=
      ⟨by simp [Set.bijOn_univ], fun x _ y _ => (hπ x y).inv⟩
    obtain ⟨k, hk, h⟩ := hon.exists_pow_eq (Finset.mem_univ i₀) (Finset.mem_univ i)
    exact ⟨k, by simpa using hk, h⟩
  exact ⟨k, hk, by rwa [Equiv.Perm.coe_pow] at h⟩

/-- Going down the closure of one cycle meets every strand. -/
theorem mem_closureStrands (hπ : ∀ i j, π.SameCycle i j) (i₀ i : Fin m) :
    i ∈ closureStrands π i₀ :=
  List.mem_iterate.2 <| (exists_iterate_symm_eq hπ i₀ i).imp fun _ h => ⟨h.1, h.2.symm⟩

/-- Going down the closure of one cycle meets every strand once. -/
theorem perm_closureStrands (hπ : ∀ i j, π.SameCycle i j) (i₀ : Fin m) :
    (closureStrands π i₀).Perm (List.finRange m) :=
  (((List.nodup_finRange m).subperm fun i _ => mem_closureStrands hπ i₀ i).perm_of_length_le
    (by simp [closureStrands])).symm

/-- Each chord between two strands has two ends on the closure of one cycle. -/
theorem count_closureEnds (hπ : ∀ i j, π.SameCycle i j) (i₀ : Fin m) {l : Fin n → Fin m × Fin m}
    {j : Fin n} (hj : (l j).1 ≠ (l j).2) : (closureEnds π i₀ l).count j = 2 := by
  classical
  rw [closureEnds, ((perm_closureStrands hπ i₀).flatMap_right _).count_eq, List.count_flatMap]
  have h : ∀ i, ((List.finRange n).filter fun k => decide (i = (l k).1 ∨ i = (l k).2)).count j =
      if i ∈ ({(l j).1, (l j).2} : Finset (Fin m)) then 1 else 0 := fun i => by
    rw [List.Nodup.count ((List.nodup_finRange n).filter _)]
    simp
  simp only [Function.comp_def, h]
  rw [← Fin.sum_univ_def, Finset.sum_boole]
  rw [Nat.cast_id, Finset.filter_univ_mem, Finset.card_pair hj]

/-- Starting one strand lower rotates the ends met going down the closure. -/
theorem closureEnds_isRotated_symm (hπ : ∀ i j, π.SameCycle i j) (i₀ : Fin m)
    (l : Fin n → Fin m × Fin m) : closureEnds π (π.symm i₀) l ~r closureEnds π i₀ l := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i₀.2; omega⟩
  have hlast : π.symm^[k + 1] i₀ = i₀ := by
    obtain ⟨j, hj, e⟩ := exists_iterate_symm_eq hπ i₀ (π.symm^[k + 1] i₀)
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact e.symm
    · have hinj : (closureStrands π (π.symm i₀)).Nodup :=
        (perm_closureStrands hπ _).nodup_iff.2 (List.nodup_finRange _)
      have := (hinj.getElem_inj_iff (i := j - 1) (j := k) (hi := by simp [closureStrands]; omega)
        (hj := by simp [closureStrands])).1 (by
          simp only [closureStrands, List.getElem_iterate, ← Function.iterate_succ_apply]
          rw [show (j - 1).succ = j by omega]
          exact e)
      omega
  have h₁ : closureStrands π (π.symm i₀) = List.iterate π.symm (π.symm i₀) k ++ [i₀] := by
    rw [closureStrands, List.iterate_add, ← Function.iterate_succ_apply, hlast]
    rfl
  have h₂ : closureStrands π i₀ = [i₀] ++ List.iterate π.symm (π.symm i₀) k := rfl
  simp only [closureEnds, h₁, h₂, List.flatMap_append]
  exact List.isRotated_append

/-- Where the descent starts does not matter up to rotation. -/
theorem closureEnds_isRotated (hπ : ∀ i j, π.SameCycle i j) (i₀ i : Fin m)
    (l : Fin n → Fin m × Fin m) : closureEnds π i l ~r closureEnds π i₀ l := by
  obtain ⟨k, -, rfl⟩ := exists_iterate_symm_eq hπ i₀ i
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (closureEnds_isRotated_symm hπ _ l).trans ih

/-- The closed-up diagram is unique. -/
theorem IsClosedUpDiagram.unique (hπ : ∀ i j, π.SameCycle i j) {l : Fin n → Fin m × Fin m}
    {D D' : ChordDiagram Skeleton.circle n} (h : IsClosedUpDiagram π l D)
    (h' : IsClosedUpDiagram π l D') : D = D' := by
  obtain ⟨i, w, hw, rfl⟩ := h
  obtain ⟨i', w', hw', rfl⟩ := h'
  refine ChordDiagram.mk_eq_mk.2 ⟨Equiv.refl _, fun c => ?_⟩
  rcases c with c | c
  · obtain rfl : c = 0 := Subsingleton.elim _ _
    simpa [hw, hw', Skeleton.SameOrder] using closureEnds_isRotated hπ i' i l
  · exact c.elim0

end FiniteType

namespace SingularWord

open BraidGroup

variable {m : ℕ}

/-- The strands through the double points, from the top, numbered by their bottom ends. -/
def chordList : SingularWord m → List (Fin m × Fin m)
  | [] => []
  | (i, none) :: u =>
    ((permutation u).symm (left i), (permutation u).symm (right i)) :: chordList u
  | (_, some _) :: u => chordList u

/-- The braid word with a crossing of sign `s k` for the `k`-th double point from the top. -/
def switched : SingularWord m → (ℕ → Bool) → BraidWord m
  | [], _ => []
  | (i, none) :: u, s => (i, s 0) :: switched u fun k => s (k + 1)
  | (i, some b) :: u, s => (i, b) :: switched u s

/-- There is one chord for each double point. -/
theorem length_chordList : ∀ u : SingularWord m, u.chordList.length = u.doublePoints
  | [] => rfl
  | (i, none) :: u => by simp [chordList, doublePoints, length_chordList u]
  | (i, some b) :: u => by simp [chordList, doublePoints, length_chordList u]

/-- The horizontal chord diagram is the product of the listed chords. -/
theorem chordDiagram_eq_prod (R : Type*) [CommRing R] : ∀ u : SingularWord m,
    u.chordDiagram R = (u.chordList.map fun p => chord p.1 p.2).prod
  | [] => rfl
  | (i, none) :: u => by
    rw [chordDiagram, chordList, List.map_cons, List.prod_cons, chordDiagram_eq_prod R u]
  | (i, some b) :: u => chordDiagram_eq_prod R u

/-- The strands through a double point differ. -/
theorem ne_of_mem_chordList : ∀ (u : SingularWord m), ∀ p ∈ u.chordList, p.1 ≠ p.2
  | [], _, hp => absurd hp List.not_mem_nil
  | (i, none) :: u, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · intro h
      simpa [left, right, Fin.ext_iff] using (permutation u).symm.injective h
    · exact ne_of_mem_chordList u p hp
  | (i, some b) :: u, p, hp => ne_of_mem_chordList u p hp

end SingularWord

end Canon
