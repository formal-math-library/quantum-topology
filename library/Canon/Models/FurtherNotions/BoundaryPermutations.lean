/-
Permutations of the factors of unions of boundary types.
-/
import Canon.Lemmas.ChainFactorization.CellularUnion.Identifications
import Canon.Lemmas.ChainFactorization.CellularUnion.Reindex
import Canon.StatementNotions.OpenModuli.OpenBoundary

/-!
# Permutations of factors

The factors of a union of `n` boundary types of open–closed surfaces can be put in another order.

## Main definitions

* `FurtherNotions.BoundaryPermutations.union`: the union of `n` boundary types.
* `FurtherNotions.BoundaryPermutations.reorder`: the identification of boundaries when the factors are
  put in another order.
-/

open ChainFactorization Equiv

universe u

namespace FurtherNotions.BoundaryPermutations

variable {L : Type u} {n : ℕ}

section Swap

variable (α β γ : OpenClosedBoundary L)

/-- The circles when the first two of three boundary types are exchanged. -/
theorem swap_union_closed_val (k : Fin ((α.union β).union γ).numClosed) :
    ((((BoundaryIso.swap α β).union (.refl γ)).trans (.assoc β α γ)).closed k).val =
      if k.val < α.numClosed then β.numClosed + k.val
      else if k.val < α.numClosed + β.numClosed then k.val - α.numClosed else k.val := by
  have : k.val < α.numClosed + β.numClosed + γ.numClosed := k.isLt
  simp only [BoundaryIso.trans, Equiv.trans_apply, BoundaryIso.union_closed_val, BoundaryIso.refl,
    BoundaryIso.swap_closed_val, BoundaryIso.assoc_closed_val, Equiv.refl_apply]
  simp only [OpenClosedBoundary.union]
  split_ifs <;> omega

/-- The intervals when the first two of three boundary types are exchanged. -/
theorem swap_union_intervals_val (k : Fin ((α.union β).union γ).numOpen) :
    ((((BoundaryIso.swap α β).union (.refl γ)).trans (.assoc β α γ)).intervals k).val =
      if k.val < α.numOpen then β.numOpen + k.val
      else if k.val < α.numOpen + β.numOpen then k.val - α.numOpen else k.val := by
  have : k.val < α.numOpen + β.numOpen + γ.numOpen := k.isLt
  simp only [BoundaryIso.trans, Equiv.trans_apply, BoundaryIso.union_intervals_val,
    BoundaryIso.refl, BoundaryIso.swap_intervals_val, BoundaryIso.assoc_intervals_val,
    Equiv.refl_apply]
  simp only [OpenClosedBoundary.union]
  split_ifs <;> omega

end Swap

/-- The union of `n` boundary types, numbered one after the other. -/
def union : ∀ {n : ℕ}, (Fin n → OpenClosedBoundary L) → OpenClosedBoundary L
  | 0, _ => ⟨0, 0, Fin.elim0, Fin.elim0⟩
  | _ + 1, a => (a 0).union (union fun i => a i.succ)

/-- The number of circles, if `s` is true, or of intervals of a boundary type. -/
abbrev count (s : Bool) (α : OpenClosedBoundary L) : ℕ := cond s α.numClosed α.numOpen

section Places

variable (s : Bool)

theorem count_union (a : Fin n → OpenClosedBoundary L) :
    count s (union a) = ∑ i, count s (a i) := by
  induction n with
  | zero => cases s <;> rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih]
    cases s <;> rfl

/-- The boundaries of a union are those of its factors, in their order. -/
def places (a : Fin n → OpenClosedBoundary L) :
    (Σ i, Fin (count s (a i))) ≃ Fin (count s (union a)) :=
  finSigmaFinEquiv.trans (finCongr (count_union s a).symm)

theorem places_zero (a : Fin (n + 1) → OpenClosedBoundary L) (k) :
    (places s a ⟨0, k⟩).val = k.val := by
  simp [places]

theorem places_succ (a : Fin (n + 1) → OpenClosedBoundary L) (i : Fin n) (k) :
    (places s a ⟨i.succ, k⟩).val =
      count s (a 0) + (places s (fun i => a i.succ) ⟨i, k⟩).val := by
  simp [places, finSigmaFinEquiv_apply, Fin.sum_univ_succ, add_assoc]

theorem places_congr {a b : Fin n → OpenClosedBoundary L} (h : ∀ i, b i = a i) {i : Fin n}
    {k : Fin (count s (b i))} {l : Fin (count s (a i))} (hl : k.val = l.val) :
    (places s b ⟨i, k⟩).val = (places s a ⟨i, l⟩).val := by
  obtain rfl : b = a := funext h
  rw [Fin.ext hl]

end Places

theorem branes_places (a : Fin n → OpenClosedBoundary L) (i : Fin n) (k : Fin (a i).numOpen) :
    (union a).src (places false a ⟨i, k⟩) = (a i).src k ∧
      (union a).tgt (places false a ⟨i, k⟩) = (a i).tgt k := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      have h : places false a ⟨0, k⟩ = Fin.castAdd _ k := Fin.ext (places_zero false a k)
      rw [h]
      exact ⟨Fin.append_left _ _ k, Fin.append_left _ _ k⟩
    | succ i =>
      have h : places false a ⟨i.succ, k⟩ =
        Fin.natAdd _ (places false (fun i => a i.succ) ⟨i, k⟩) := Fin.ext (places_succ false a i k)
      rw [h]
      exact ⟨(Fin.append_right _ _ _).trans (ih (fun i => a i.succ) i k).1,
        (Fin.append_right _ _ _).trans (ih (fun i => a i.succ) i k).2⟩

variable {a b c : Fin n → OpenClosedBoundary L} {σ τ : Perm (Fin n)}

/-- The places of the boundaries when the factors are put in another order. -/
def renumber (s : Bool) (h : ∀ i, b i = a (σ i)) :
    Fin (count s (union b)) ≃ Fin (count s (union a)) :=
  (places s b).symm.trans
    ((σ.sigmaCongr fun i => finCongr (congrArg (count s) (h i))).trans (places s a))

theorem renumber_places (s : Bool) (h : ∀ i, b i = a (σ i)) (i : Fin n) (k : Fin (count s (b i))) :
    renumber s h (places s b ⟨i, k⟩) = places s a ⟨σ i, k.cast (congrArg (count s) (h i))⟩ := by
  rw [renumber, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem renumber_eq (s : Bool) (h : ∀ i, b i = a (σ i)) {i j : Fin n} (hj : σ i = j)
    {k : Fin (count s (b i))} {l : Fin (count s (a j))} (hl : k.val = l.val) :
    renumber s h (places s b ⟨i, k⟩) = places s a ⟨j, l⟩ := by
  subst hj
  exact (renumber_places s h i k).trans (congrArg (fun l => places s a ⟨σ i, l⟩) (Fin.ext hl))

theorem renumber_renumber (s : Bool) (h : ∀ i, b i = a (σ i)) (h' : ∀ i, c i = b (τ i))
    (h'' : ∀ i, c i = a ((σ * τ) i)) (k) : renumber s h (renumber s h' k) = renumber s h'' k := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (places s c).surjective k
  rw [renumber_places, renumber_places, renumber_places]
  rfl

/-- The identification of boundaries when the factors are put in another order. -/
def reorder (h : ∀ i, b i = a (σ i)) : BoundaryIso (union b) (union a) where
  closed := renumber true h
  intervals := renumber false h
  src_eq o := by
    obtain ⟨⟨i, k⟩, rfl⟩ := (places false b).surjective o
    obtain rfl : b = fun i => a (σ i) := funext h
    rw [renumber_places, (branes_places _ _ _).1, (branes_places _ _ _).1]
    rfl
  tgt_eq o := by
    obtain ⟨⟨i, k⟩, rfl⟩ := (places false b).surjective o
    obtain rfl : b = fun i => a (σ i) := funext h
    rw [renumber_places, (branes_places _ _ _).2, (branes_places _ _ _).2]
    rfl

theorem reorder_trans (h : ∀ i, b i = a (σ i)) (h' : ∀ i, c i = b (τ i))
    (h'' : ∀ i, c i = a ((σ * τ) i)) : (reorder h').trans (reorder h) = reorder h'' :=
  BoundaryIso.ext_apply (fun k => congrArg Fin.val (renumber_renumber true h h' h'' k))
    fun k => congrArg Fin.val (renumber_renumber false h h' h'' k)

theorem renumber_cons_left (s : Bool) {a b : Fin (n + 1) → OpenClosedBoundary L}
    {σ : Perm (Fin (n + 1))} (hσ : σ 0 = 0) (h : ∀ i, b i = a (σ i)) (k : Fin (count s (b 0)))
    (l : Fin (count s (union b))) (hl : l.val = k.val) : (renumber s h l).val = k.val := by
  obtain rfl : l = places s b ⟨0, k⟩ := Fin.ext (hl.trans (places_zero s b k).symm)
  rw [renumber_eq s h hσ (l := k.cast (congrArg (count s) ((h 0).trans (congrArg a hσ)))) rfl,
    places_zero]
  rfl

theorem renumber_cons_right (s : Bool) {a b : Fin (n + 1) → OpenClosedBoundary L}
    {τ : Perm (Fin (n + 1))} (hτ : ∀ i : Fin n, τ i.succ = (σ i).succ)
    (h : ∀ i, b (Fin.succ i) = a (σ i).succ) (h' : ∀ i, b i = a (τ i))
    (k : Fin (count s (union fun i => b i.succ))) (l : Fin (count s (union b)))
    (hl : l.val = count s (b 0) + k.val) : (renumber s h' l).val =
      count s (a 0) + (renumber (b := fun i => b i.succ) (a := fun i => a i.succ) s h k).val := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (places s _).surjective k
  obtain rfl : l = places s b ⟨i.succ, k⟩ := Fin.ext (hl.trans (places_succ s b i k).symm)
  rw [renumber_eq s h' (hτ i) (l := k.cast (congrArg (count s) (h i))) rfl, places_succ,
    renumber_places]

/-- An order that keeps the first factor. -/
theorem reorder_eq_union {a b : Fin (n + 1) → OpenClosedBoundary L} {τ : Perm (Fin (n + 1))}
    (hτ : ∀ i : Fin n, τ i.succ = (σ i).succ) (h0 : τ 0 = 0)
    (h : ∀ i, b (Fin.succ i) = a (σ i).succ) (h' : ∀ i, b i = a (τ i))
    (e : BoundaryIso (b 0) (a 0)) (hc : ∀ k, (e.closed k).val = k.val)
    (hi : ∀ k, (e.intervals k).val = k.val) : reorder h' =
      e.union (reorder (b := fun i => b i.succ) (a := fun i => a i.succ) h) := by
  refine BoundaryIso.ext_apply (fun k => ?_) fun k => ?_
  · induction k using Fin.addCases with
    | left k =>
      exact (renumber_cons_left true h0 h' k _ rfl).trans ((hc k).symm.trans
        (congrArg Fin.val (BoundaryIso.union_closed_castAdd e (reorder h) k).symm))
    | right k =>
      exact (renumber_cons_right true hτ h h' k _ rfl).trans
        (congrArg Fin.val (BoundaryIso.union_closed_natAdd e (reorder h) k).symm)
  · induction k using Fin.addCases with
    | left k =>
      exact (renumber_cons_left false h0 h' k _ rfl).trans ((hi k).symm.trans
        (congrArg Fin.val (BoundaryIso.union_intervals_castAdd e (reorder h) k).symm))
    | right k =>
      exact (renumber_cons_right false hτ h h' k _ rfl).trans
        (congrArg Fin.val (BoundaryIso.union_intervals_natAdd e (reorder h) k).symm)

theorem renumber_swap (s : Bool) {a b : Fin (n + 2) → OpenClosedBoundary L}
    (h : ∀ i, b i = a (swap 0 1 i)) (l : Fin (count s (union b))) : (renumber s h l).val =
      if l.val < count s (b 0) then count s (b 1) + l.val
      else if l.val < count s (b 0) + count s (b 1) then l.val - count s (b 0) else l.val := by
  have h0 : b 0 = a 1 := (h 0).trans (congrArg a (swap_apply_left 0 1))
  have h1 : b 1 = a 0 := (h 1).trans (congrArg a (swap_apply_right 0 1))
  have hs : ∀ i : Fin n, swap 0 1 i.succ.succ = i.succ.succ := fun i => swap_apply_of_ne_of_ne
    (Fin.succ_ne_zero _) fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
  obtain ⟨⟨i, k⟩, rfl⟩ := (places s b).surjective l
  induction i using Fin.cases with
  | zero =>
    rw [renumber_eq s h (swap_apply_left 0 1) (l := k.cast (congrArg (count s) h0)) rfl,
      places_zero, if_pos k.2, h1]
    exact (places_succ s a 0 _).trans (congrArg _ (places_zero s (fun i => a i.succ) _))
  | succ i =>
    rw [places_succ, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _))]
    induction i using Fin.cases with
    | zero =>
      have hk := places_zero s (fun i => b i.succ) k
      have hk' : k.val < count s (b 1) := k.2
      rw [hk, if_pos (by omega), Nat.add_sub_cancel_left]
      exact (congrArg Fin.val (renumber_eq s h (i := Fin.succ 0) (swap_apply_right 0 1)
        (l := k.cast (congrArg (count s) h1)) rfl)).trans (places_zero s a _)
    | succ i =>
      have h2 : ∀ i : Fin n, b i.succ.succ = a i.succ.succ := fun i =>
        (h _).trans (congrArg a (hs i))
      have hk : (places s (fun i => b i.succ) ⟨i.succ, k⟩).val = count s (b 1) + _ :=
        places_succ s (fun i => b i.succ) i k
      rw [hk, if_neg (by omega), renumber_eq s h (hs i) (l := k.cast (congrArg _ (h2 i))) rfl]
      refine (places_succ s a _ _).trans ?_
      have hl : (places s (fun i => a i.succ) ⟨i.succ, k.cast (congrArg _ (h2 i))⟩).val =
        count s (a 1) + _ := places_succ s (fun i => a i.succ) i (k.cast (congrArg _ (h2 i)))
      rw [hl, places_congr s h2 (i := i) (l := k.cast (congrArg _ (h2 i))) rfl, h0, h1]
      exact Nat.add_left_comm _ _ _

end FurtherNotions.BoundaryPermutations
