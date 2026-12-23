import Canon.Lemmas.Perm.CycleCount
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Even

/-!
# Taking a point out of a cycle

`Equiv.Perm.deletePoint f x` fixes `x` and sends the point before `x` to the point after it; on
the other points it has the same cycles as `f`.  A sum over a cycle does not change if the value
at the deleted point is given to the point before it, and a function that changes by given factors
along a cycle is computed by deleting points.

## Main definitions

* `Equiv.Perm.deletePoint`, `Equiv.Perm.cycleFinset`.

## Main results

* `Equiv.Perm.sameCycle_deletePoint_iff`, `Equiv.Perm.card_cycles_deletePoint`.
* `Equiv.Perm.sum_cycleFinset_deletePoint`: the sum over a cycle.
* `Equiv.Perm.apply_eq_prod_mul_of_step`: going once around a cycle.
-/

open Finset

namespace Equiv.Perm

variable {α : Type*} [DecidableEq α]

/-- The permutation `f` with the point `x` taken out of its cycle: `x` becomes a fixed point. -/
def deletePoint (f : Perm α) (x : α) : Perm α := swap x (f x) * f

/-- The deleted point is fixed. -/
@[simp]
theorem deletePoint_apply_self (f : Perm α) (x : α) : f.deletePoint x x = x := by
  simp [deletePoint]

/-- The point before the deleted one goes to the point after it. -/
theorem deletePoint_apply_of_ne (f : Perm α) {x y : α} (h : y ≠ x) :
    f.deletePoint x y = if f y = x then f x else f y := by
  rw [deletePoint, mul_apply]
  split_ifs with h1
  · rw [h1, swap_apply_left]
  · exact swap_apply_of_ne_of_ne h1 fun e => h (f.injective e)

/-- Deleting a fixed point changes nothing. -/
theorem deletePoint_of_apply_eq (f : Perm α) {x : α} (h : f x = x) : f.deletePoint x = f := by
  simp [deletePoint, h, swap_self, ← Perm.one_def]

variable [Fintype α]

/-- The points on the cycle of `x`. -/
def cycleFinset (f : Perm α) (x : α) : Finset α := univ.filter (f.SameCycle x)

/-- A point is in the cycle of `x` iff it is in the same cycle. -/
@[simp]
theorem mem_cycleFinset {f : Perm α} {x y : α} : y ∈ f.cycleFinset x ↔ f.SameCycle x y := by
  simp [cycleFinset]

/-- A point lies in its own cycle. -/
theorem mem_cycleFinset_self (f : Perm α) (x : α) : x ∈ f.cycleFinset x :=
  mem_cycleFinset.2 (SameCycle.refl f x)

/-- Points of one cycle have the same cycle. -/
theorem cycleFinset_congr {f : Perm α} {x y : α} (h : f.SameCycle x y) :
    f.cycleFinset x = f.cycleFinset y :=
  Finset.ext fun _ => by
    simp only [mem_cycleFinset]
    exact ⟨h.symm.trans, h.trans⟩

/-- A fixed point is alone on its cycle. -/
theorem cycleFinset_of_apply_eq {f : Perm α} {x : α} (h : f x = x) : f.cycleFinset x = {x} :=
  Finset.ext fun y => by
    simp only [mem_cycleFinset, mem_singleton]
    exact ⟨fun hy => (hy.eq_of_left h).symm, fun hy => hy ▸ SameCycle.refl f x⟩

/-- Away from the deleted point the cycles are those of `f`. -/
theorem sameCycle_deletePoint_iff (f : Perm α) {x y z : α} (hy : y ≠ x) (hz : z ≠ x) :
    (f.deletePoint x).SameCycle y z ↔ f.SameCycle y z := by
  constructor
  · intro h
    refine sameCycle_setoid_le_of_step (f.deletePoint x) (SameCycle.setoid f) (fun u => ?_) h
    change f.SameCycle u _
    by_cases hu : u = x
    · rw [hu, deletePoint_apply_self]
    · rw [deletePoint_apply_of_ne f hu]
      split_ifs with h1
      · rw [← h1, sameCycle_apply_right, sameCycle_apply_right]
      · rw [sameCycle_apply_right]
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    clear h
    induction n using Nat.strong_induction_on generalizing y with
    | _ n ih =>
      match n with
      | 0 => simp only [pow_zero, one_apply] at hn; exact hn ▸ SameCycle.refl _ _
      | n + 1 =>
        rw [pow_succ, mul_apply] at hn
        have hstep : (f.deletePoint x).SameCycle y (f.deletePoint x y) :=
          sameCycle_apply_right.2 (SameCycle.refl _ _)
        rw [deletePoint_apply_of_ne f hy] at hstep
        split_ifs at hstep with h1
        · rw [h1] at hn
          match n with
          | 0 => simp only [pow_zero, one_apply] at hn; exact absurd hn.symm hz
          | n + 1 =>
            have hfx : f x ≠ x := fun e => hy (f.injective (h1.trans e.symm))
            rw [pow_succ, mul_apply] at hn
            exact hstep.trans (ih n (by omega) hfx hn)
        · exact hstep.trans (ih n (by omega) h1 hn)

/-- Deleting a point removes it from the cycle of every other point. -/
theorem cycleFinset_deletePoint (f : Perm α) {x y : α} (hy : y ≠ x) :
    (f.deletePoint x).cycleFinset y = (f.cycleFinset y).erase x := by
  ext z
  simp only [mem_cycleFinset, mem_erase]
  rcases eq_or_ne z x with rfl | hz
  · simp only [ne_eq, not_true, false_and, iff_false]
    intro h
    exact hy (h.eq_of_right (deletePoint_apply_self f z))
  · rw [sameCycle_deletePoint_iff f hy hz]
    exact ⟨fun h => ⟨hz, h⟩, And.right⟩

/-- Deleting a point that is not fixed adds one cycle. -/
theorem card_cycles_deletePoint (f : Perm α) {x : α} (h : f x ≠ x) :
    Nat.card (Quotient (SameCycle.setoid (f.deletePoint x))) =
      Nat.card (Quotient (SameCycle.setoid f)) + 1 :=
  card_cycles_swap_mul_of_sameCycle f (sameCycle_apply_right.2 (SameCycle.refl f x)) (Ne.symm h)

/-- A sum over a cycle, with the value at a deleted point given to the point before it. -/
theorem sum_cycleFinset_deletePoint {M : Type*} [AddCommMonoid M] (f : Perm α) (w : α → M)
    {x y : α} (hy : y ≠ x) :
    ∑ z ∈ (f.deletePoint x).cycleFinset y, (w z + if f z = x then w x else 0) =
      ∑ z ∈ f.cycleFinset y, w z := by
  rw [cycleFinset_deletePoint f hy, sum_add_distrib]
  by_cases hx : x ∈ f.cycleFinset y
  · have hfx : f x ≠ x := fun e => hy ((mem_cycleFinset.1 hx).eq_of_right e)
    have hp : f⁻¹ x ∈ (f.cycleFinset y).erase x := by
      refine mem_erase.2 ⟨fun e => hfx ?_, ?_⟩
      · conv_lhs => rw [← e]
        exact f.apply_symm_apply x
      · rw [mem_cycleFinset, ← sameCycle_apply_right]
        simp only [Perm.coe_inv, Equiv.apply_symm_apply]
        exact mem_cycleFinset.1 hx
    rw [sum_eq_single (f⁻¹ x)
        (fun z _ hz => if_neg fun (e : f z = x) => hz (by simp [← e]))
        (fun h => absurd hp h), if_pos (by simp), sum_erase_add _ _ hx]
  · rw [erase_eq_of_notMem hx, sum_eq_zero (s := f.cycleFinset y)
      (f := fun z => if f z = x then w x else 0), add_zero]
    intro z hz
    refine if_neg fun e => hx ?_
    rw [mem_cycleFinset, ← e, sameCycle_apply_right]
    exact mem_cycleFinset.1 hz

variable {R : Type*} [CommMonoid R] {M : Type*} [MulAction R M]

/-- If `c` changes by the factor `ρ z` from `z` to `f z` along a cycle, except perhaps at `x`,
then `c x` is `c (f x)` times the product of the other factors. -/
theorem apply_eq_prod_mul_of_step (f : Perm α) (ρ : α → R) (c : α → M) (x : α)
    (h : ∀ z, f.SameCycle x z → z ≠ x → c (f z) = ρ z • c z) :
    c x = (∏ z ∈ (f.cycleFinset x).erase x, ρ z) • c (f x) := by
  induction hn : (f.cycleFinset x).card using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hfx : f x = x
    · rw [cycleFinset_of_apply_eq hfx, erase_singleton, prod_empty, one_smul, hfx]
    · have hx : x ≠ f x := fun e => hfx e.symm
      have hcyc : (f.deletePoint (f x)).cycleFinset x = (f.cycleFinset x).erase (f x) :=
        cycleFinset_deletePoint f hx
      have hmem : f x ∈ f.cycleFinset x :=
        mem_cycleFinset.2 (sameCycle_apply_right.2 (SameCycle.refl f x))
      have hlt : ((f.deletePoint (f x)).cycleFinset x).card < n := by
        rw [hcyc, ← hn]
        exact card_erase_lt_of_mem hmem
      have key := ih _ hlt (f.deletePoint (f x)) (fun z hz hzx => ?_) rfl
      · rw [deletePoint_apply_of_ne f hx, if_pos rfl, h (f x) (mem_cycleFinset.1 hmem) hfx,
          smul_smul, hcyc, erase_right_comm] at key
        rw [key, prod_erase_mul _ _ (mem_erase.2 ⟨hfx, hmem⟩)]
      · have hzy : z ≠ f x := fun e =>
          hx (hz.eq_of_right (by rw [e]; exact deletePoint_apply_self f _) |>.trans e)
        rw [deletePoint_apply_of_ne f hzy, if_neg fun e => hzx (f.injective e)]
        exact h z ((sameCycle_deletePoint_iff f hx hzy).1 hz) hzx

/-- If the factors around a cycle have product `1`, a function that follows them at all points
but one follows them at that point too. -/
theorem step_of_prod_eq_one (f : Perm α) (ρ : α → R) (c : α → M) (x : α)
    (h : ∀ z, f.SameCycle x z → z ≠ x → c (f z) = ρ z • c z)
    (hprod : ∏ z ∈ f.cycleFinset x, ρ z = 1) : c (f x) = ρ x • c x := by
  conv_rhs => rw [apply_eq_prod_mul_of_step f ρ c x h, smul_smul,
    mul_prod_erase _ _ (mem_cycleFinset_self f x), hprod, one_smul]

omit [Fintype α] in
/-- A set that is closed under an involution without fixed points in it has an even number of
elements. -/
theorem even_card_of_involutive {f : α → α} {s : Finset α} (hf : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) (hs : ∀ x ∈ s, f x ∈ s) : Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [← hn]
    · have hy : f x ∈ s.erase x := mem_erase.2 ⟨hne x hx, hs x hx⟩
      have hcard : ((s.erase x).erase (f x)).card + 2 = n := by
        rw [← hn, ← card_erase_add_one hx, ← card_erase_add_one hy]
      have key := ih _ (by omega) (s := (s.erase x).erase (f x))
        (fun z hz => hf z (mem_of_mem_erase (mem_of_mem_erase hz)))
        (fun z hz => hne z (mem_of_mem_erase (mem_of_mem_erase hz)))
        (fun z hz => ?_) rfl
      · rw [← hcard]
        exact key.add even_two
      · simp only [mem_erase] at hz ⊢
        refine ⟨fun e => hz.2.1 ?_, fun e => hz.1 ?_, hs z hz.2.2⟩
        · rw [← hf z hz.2.2, e, hf x hx]
        · rw [← hf z hz.2.2, e]

end Equiv.Perm
