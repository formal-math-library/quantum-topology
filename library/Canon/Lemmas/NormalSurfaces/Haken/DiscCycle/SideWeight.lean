/-
Finite weights on the cells of a flag surface, given by the sides.
-/
import Canon.Lemmas.Combinatorics.FlagSurface
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Cover

/-!
# Weights with given sides

A weight of the cells of a flag surface gives every side the sum modulo two of the weights of the
two cells other than the one it turns with.  A weight that is zero nearly everywhere is told by
the sides when all components are infinite, and on a simply connected surface every finite
symmetric function of the sides with an even sum at each flag comes from one.

## Main definitions

* `NormalSurfaces.Haken.IsSideWeight`: finite weights with given sides.

## Main results

* `NormalSurfaces.Haken.exists_isSideWeight`: existence.
* `NormalSurfaces.Haken.IsSideWeight.unique`: uniqueness.
-/

open Equiv FlagSurface

namespace NormalSurfaces.Haken

variable {X : Type}

/-- A weight `w` of the cells, zero nearly everywhere, whose sides are `c`. -/
structure IsSideWeight (L : Fin 3 → Perm X) (c w : Fin 3 → X → ZMod 2) : Prop where
  /-- The weight is constant round each cell. -/
  inv : ∀ m k, k ≠ m → ∀ y, w m (L k y) = w m y
  /-- It is zero nearly everywhere. -/
  finite : ∀ m, (Function.support (w m)).Finite
  /-- The two cells at a side give it its value. -/
  sides : ∀ k y, ∑ m ∈ Finset.univ.erase k, w m y = c k y

namespace IsSideWeight

variable {L : Fin 3 → Perm X} {c c' w w' : Fin 3 → X → ZMod 2}

/-- Weights add. -/
theorem add (h : IsSideWeight L c w) (h' : IsSideWeight L c' w') :
    IsSideWeight L (c + c') (w + w') where
  inv m k hk y := by simp only [Pi.add_apply, h.inv m k hk y, h'.inv m k hk y]
  finite m := ((h.finite m).union (h'.finite m)).subset (Function.support_add (w m) (w' m))
  sides k y := by simp only [Pi.add_apply, Finset.sum_add_distrib, h.sides k y, h'.sides k y]

/-- Finitely many weights add. -/
theorem sum {ι : Type*} (s : Finset ι) {c w : ι → Fin 3 → X → ZMod 2}
    (h : ∀ i ∈ s, IsSideWeight L (c i) (w i)) :
    IsSideWeight L (∑ i ∈ s, c i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **A finite weight is told by its sides**, when all components are infinite. -/
theorem unique (hinf : ∀ y, {z | flagSetoid (L 0) (L 1) (L 2) y z}.Infinite)
    (h : IsSideWeight L c w) (h' : IsSideWeight L c w') : w = w' := by
  have hd := h.add h'
  set d := w + w'
  have hzero : ∀ k y, ∑ m ∈ Finset.univ.erase k, d m y = 0 := fun k y => by
    rw [hd.sides]
    exact CharTwo.add_self_eq_zero _
  have key : ∀ y, d 1 y = d 0 y ∧ d 2 y = d 0 y := fun y => by
    have h₁ := hzero 1 y
    have h₂ := hzero 2 y
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
      Finset.sum_pair (by decide)] at h₁
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
      Finset.sum_pair (by decide)] at h₂
    exact ⟨(CharTwo.add_eq_zero.1 h₂).symm, (CharTwo.add_eq_zero.1 h₁).symm⟩
  have hle : flagSetoid (L 0) (L 1) (L 2) ≤ Setoid.ker (d 0) := by
    refine flagSetoid_le (fun y => ?_) (fun y => ?_) fun y => ?_ <;> rw [Setoid.ker_def]
    · rw [← (key y).1, ← hd.inv 1 0 (by decide) y, (key (L 0 y)).1]
    · rw [hd.inv 0 1 (by decide) y]
    · rw [hd.inv 0 2 (by decide) y]
  funext m y
  by_contra hne
  have hy : d 0 y ≠ 0 := by
    have e : d m y = d 0 y := by
      fin_cases m
      exacts [rfl, (key y).1, (key y).2]
    rw [← e]
    exact fun h0 => hne (CharTwo.add_eq_zero.1 h0)
  refine hinf y ((hd.finite 0).subset fun z hz => ?_)
  rw [Function.mem_support, ← show d 0 y = d 0 z from hle hz]
  exact hy

end IsSideWeight

/-- **An even finite function of the sides comes from a finite weight.** -/
theorem exists_isSideWeight {L : Fin 3 → Perm X} (hL : ∀ k, Function.Involutive (L k))
    (hne : ∀ k y, L k y ≠ y) (hsc : IsFlipSimplyConnected L) (c : Fin 3 → X → ZMod 2)
    (hfin : {i : Fin 3 × X | c i.1 i.2 ≠ 0}.Finite) (hflip : ∀ k y, c k (L k y) = c k y)
    (heven : ∀ y, ∑ k, c k y = 0) : ∃ w, IsSideWeight L c w := by
  classical
  have hmem : ∀ i : Fin 3 × X, i ∈ hfin.toFinset ↔ c i.1 i.2 ≠ 0 := fun i => by simp
  have hval : ∀ k y, (∑ i ∈ hfin.toFinset, Finsupp.single (i.1, i.2) (1 : ZMod 2)) (k, y) =
      c k y := fun k y => by
    rw [Finsupp.finsetSum_apply]
    simp only [Prod.mk.eta, Finsupp.single_apply, Finset.sum_ite_eq', hmem]
    generalize c k y = a
    revert a
    decide
  obtain ⟨w, hw, hws⟩ := exists_cellWeight_of_even L hL hsc hfin.toFinset Prod.fst Prod.snd
    (fun i => (i.1, L i.1 i.2))
    (fun i hi => (hmem _).2 (by rw [hflip]; exact (hmem i).1 hi))
    (fun i _ => Prod.ext rfl (hL i.1 i.2))
    (fun i _ e => hne i.1 i.2 (congrArg Prod.snd e))
    (fun _ _ => rfl) (fun _ _ => rfl) (by
      ext y
      rw [Finsupp.finsetSum_apply, Finsupp.zero_apply]
      refine Eq.trans ?_ (heven y)
      rw [Finset.sum_congr rfl fun k _ => (hval k y).symm.trans (Finsupp.finsetSum_apply ..)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨j, z⟩ := i
      rw [Finset.sum_eq_single j (fun k _ hk =>
        Finsupp.single_eq_of_ne fun e => hk (congrArg Prod.fst e)) (by simp)]
      simp [Finsupp.single_apply])
  exact ⟨fun m y => w m y, ⟨hw, fun m => (w m).hasFiniteSupport, fun k y =>
    (hws k y).symm.trans (hval k y)⟩⟩

end NormalSurfaces.Haken
