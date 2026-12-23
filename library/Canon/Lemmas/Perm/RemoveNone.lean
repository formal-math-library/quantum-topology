import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Logic.Equiv.Option
import Canon.Lemmas.Perm.SwapCycles

/-!
# Removing a point from a permutation

A permutation `f` of `Option α` that does not fix `none` induces the permutation
`Equiv.removeNone f` of `α`: the point `a₀` with `f (some a₀) = none` is sent to `f none`, so that
`none` is cut out of its cycle.  This file compares the two permutations: their powers, their
minimal periods and their cycles.
-/

namespace Equiv.Perm

variable {α : Type*} {f : Perm (Option α)} {a₀ : α}

/-- Away from the point that `f` sends to `none`, the permutation `f` is `removeNone f`. -/
theorem apply_some_of_ne (h : f (some a₀) = none) {a : α} (ha : a ≠ a₀) :
    f (some a) = some (removeNone f a) := by
  have hex : ∃ x', f (some a) = some x' := by
    rcases hfa : f (some a) with _ | x'
    · exact absurd (Option.some_injective _ (f.injective (hfa.trans h.symm))) ha
    · exact ⟨x', rfl⟩
  exact (removeNone_some f hex).symm

/-- The permutation `f` sends `none` to the image under `removeNone f` of the point that `f`
sends to `none`. -/
theorem apply_none_of_apply_some (h : f (some a₀) = none) : f none = some (removeNone f a₀) :=
  (removeNone_none f h).symm

/-- The inverse of `f` at a point whose preimage under `removeNone f` is not the point sent to
`none`. -/
theorem inv_apply_some_of_ne (h : f (some a₀) = none) {a : α}
    (ha : (removeNone f)⁻¹ a ≠ a₀) : f⁻¹ (some a) = some ((removeNone f)⁻¹ a) := by
  rw [inv_eq_iff_eq, apply_some_of_ne h ha]
  exact congrArg some ((removeNone f).apply_symm_apply a).symm

/-- On a cycle of `removeNone f` that misses the point sent to `none`, the powers of `f` are
those of `removeNone f`. -/
theorem zpow_apply_some_of_forall_ne (h : f (some a₀) = none) {x : α}
    (hx : ∀ j : ℤ, (removeNone f ^ j) x ≠ a₀) (j : ℤ) :
    (f ^ j) (some x) = some ((removeNone f ^ j) x) := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, mul_apply, ih, apply_some_of_ne h (hx i), zpow_add, zpow_one,
      mul_apply]
  | pred i ih =>
    have h1 : (removeNone f)⁻¹ ((removeNone f ^ (-(i : ℤ))) x) ≠ a₀ := by
      have := hx (-1 + -(i : ℤ))
      rwa [zpow_add, zpow_neg_one, mul_apply] at this
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, mul_apply, ih,
      inv_apply_some_of_ne h h1, zpow_add, zpow_neg_one, mul_apply]

/-- Going backwards from the point sent to `none`, the powers of `f` are those of `removeNone f`
as long as that point is not met again. -/
theorem zpow_neg_apply_some (h : f (some a₀) = none) (i : ℕ)
    (hi : ∀ l : ℕ, 0 < l → l ≤ i → (removeNone f ^ (-(l : ℤ))) a₀ ≠ a₀) :
    (f ^ (-(i : ℤ))) (some a₀) = some ((removeNone f ^ (-(i : ℤ))) a₀) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : (removeNone f)⁻¹ ((removeNone f ^ (-(i : ℤ))) a₀) ≠ a₀ := by
      have := hi (i + 1) (Nat.succ_pos i) le_rfl
      rwa [Nat.cast_succ, neg_add, add_comm, zpow_add, zpow_neg_one, mul_apply] at this
    rw [Nat.cast_succ, neg_add, add_comm, zpow_add, zpow_neg_one, mul_apply,
      ih fun l hl hli => hi l hl (hli.trans (Nat.le_succ i)), inv_apply_some_of_ne h h1,
      zpow_add, zpow_neg_one, mul_apply]

/-- Going forwards from the point sent to `none`, the powers of `f` are those of `removeNone f`
with one step more, as long as that point is not met again. -/
theorem pow_succ_apply_some (h : f (some a₀) = none) (i : ℕ) (hi0 : 0 < i)
    (hi : ∀ l : ℕ, 0 < l → l < i → (removeNone f ^ l) a₀ ≠ a₀) :
    (f ^ (i + 1)) (some a₀) = some ((removeNone f ^ i) a₀) := by
  induction i with
  | zero => exact absurd hi0 (lt_irrefl 0)
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [pow_succ', mul_apply, zero_add, pow_one, pow_one, h, apply_none_of_apply_some h]
    · rw [pow_succ', mul_apply, ih hpos fun l hl hli => hi l hl (hli.trans (Nat.lt_succ_self i)),
        apply_some_of_ne h (hi i hpos (Nat.lt_succ_self i)), pow_succ', mul_apply]

/-- A power of a permutation fixes a point exactly when the exponent is a multiple of the minimal
period of the point. -/
theorem zpow_apply_eq_self_iff_minimalPeriod_dvd (g : Perm α) (x : α) (n : ℤ) :
    (g ^ n) x = x ↔ (Function.minimalPeriod g x : ℤ) ∣ n :=
  MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := g) (b := x)

/-- A power of a permutation fixes a point exactly when the exponent is a multiple of the minimal
period of the point. -/
theorem pow_apply_eq_self_iff_minimalPeriod_dvd (g : Perm α) (x : α) (n : ℕ) :
    (g ^ n) x = x ↔ Function.minimalPeriod g x ∣ n :=
  MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := g) (b := x)

/-- As long as the point sent to `none` is not met, the powers of `f` are those of
`removeNone f`. -/
theorem pow_apply_some_of_forall_lt_ne (h : f (some a₀) = none) {x : α} (q : ℕ)
    (hq : ∀ i < q, (removeNone f ^ i) x ≠ a₀) :
    (f ^ q) (some x) = some ((removeNone f ^ q) x) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', mul_apply, ih fun i hi => hq i (hi.trans (Nat.lt_succ_self q)),
      apply_some_of_ne h (hq q (Nat.lt_succ_self q)), pow_succ', mul_apply]

/-- On a cycle of `removeNone f` that misses the point sent to `none`, the minimal periods for
`f` and for `removeNone f` agree. -/
theorem minimalPeriod_some_of_forall_ne (h : f (some a₀) = none) {x : α}
    (hx : ∀ j : ℤ, (removeNone f ^ j) x ≠ a₀) :
    Function.minimalPeriod f (some x) = Function.minimalPeriod (removeNone f) x := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have hn := zpow_apply_some_of_forall_ne h hx n
  rw [zpow_natCast, zpow_natCast] at hn
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, iterate_eq_pow]
  rw [hn, Option.some_inj]

/-- The minimal period for `f` of the point sent to `none` is one more than its minimal period
for `removeNone f`. -/
theorem minimalPeriod_some_of_apply_eq_none (h : f (some a₀) = none)
    (hper : a₀ ∈ Function.periodicPts (removeNone f)) :
    Function.minimalPeriod f (some a₀) = Function.minimalPeriod (removeNone f) a₀ + 1 := by
  set d := Function.minimalPeriod (removeNone f) a₀ with hd
  have hdpos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hmin : ∀ l : ℕ, 0 < l → l < d → (removeNone f ^ l) a₀ ≠ a₀ := fun l hl hld =>
    Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hl.ne' hld
  have hdd : (removeNone f ^ d) a₀ = a₀ := Function.isPeriodicPt_minimalPeriod (removeNone f) a₀
  have hperf : Function.IsPeriodicPt f (d + 1) (some a₀) := by
    change f^[d + 1] (some a₀) = some a₀
    rw [iterate_eq_pow, pow_succ_apply_some h d hdpos hmin, hdd]
  have hle := hperf.minimalPeriod_le (Nat.succ_pos d)
  have hpos : 0 < Function.minimalPeriod f (some a₀) :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      (Function.mk_mem_periodicPts (Nat.succ_pos d) hperf)
  refine le_antisymm hle ?_
  by_contra hlt
  rw [not_le] at hlt
  have hfix : (f ^ Function.minimalPeriod f (some a₀)) (some a₀) = some a₀ :=
    Function.isPeriodicPt_minimalPeriod f (some a₀)
  obtain ⟨i, hi⟩ : ∃ i, Function.minimalPeriod f (some a₀) = i + 1 :=
    Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hi] at hfix hlt
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [zero_add, pow_one, h] at hfix
    exact Option.some_ne_none a₀ hfix.symm
  · have hid : i < d := by omega
    rw [pow_succ_apply_some h i hipos fun l hl hli => hmin l hl (hli.trans hid)] at hfix
    exact hmin i hipos hid (Option.some_injective _ hfix)

/-- The minimal period for `f` of a point whose cycle for `removeNone f` passes through the point
sent to `none` is one more than its minimal period for `removeNone f`. -/
theorem minimalPeriod_some_of_pow_eq [Finite α] (h : f (some a₀) = none) {x : α} {q : ℕ}
    (hq : (removeNone f ^ q) x = a₀) (hlt : q < Function.minimalPeriod (removeNone f) x) :
    (f ^ q) (some x) = some a₀ ∧
      Function.minimalPeriod (removeNone f) a₀ = Function.minimalPeriod (removeNone f) x ∧
      Function.minimalPeriod f (some x) = Function.minimalPeriod (removeNone f) x + 1 := by
  have hxper : x ∈ Function.periodicPts (removeNone f) :=
    Function.Injective.mem_periodicPts (removeNone f).injective x
  have hfper : some x ∈ Function.periodicPts f := Function.Injective.mem_periodicPts f.injective _
  have hne : ∀ i < q, (removeNone f ^ i) x ≠ a₀ := by
    intro i hi hcon
    have h1 : (removeNone f ^ (q - i)) x = x := by
      apply (removeNone f ^ i).injective
      rw [← mul_apply, ← pow_add, Nat.add_sub_cancel' hi.le, hq, hcon]
    have h2 := (pow_apply_eq_self_iff_minimalPeriod_dvd (removeNone f) x (q - i)).1 h1
    have h3 := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) h2
    omega
  have h1 : (f ^ q) (some x) = some a₀ := by
    rw [pow_apply_some_of_forall_lt_ne h q hne, hq]
  have h2 : Function.minimalPeriod (removeNone f) a₀ = Function.minimalPeriod (removeNone f) x := by
    rw [← hq, ← iterate_eq_pow, Function.minimalPeriod_apply_iterate hxper]
  refine ⟨h1, h2, ?_⟩
  have ha₀per : a₀ ∈ Function.periodicPts (removeNone f) :=
    Function.Injective.mem_periodicPts (removeNone f).injective a₀
  rw [← h2, ← minimalPeriod_some_of_apply_eq_none h ha₀per, ← h1, ← iterate_eq_pow,
    Function.minimalPeriod_apply_iterate hfper]

/-- Two points of `α` lie on one cycle of `f` exactly when they lie on one cycle of
`removeNone f`. -/
theorem sameCycle_some_some_iff (h : f (some a₀) = none) {a b : α} :
    f.SameCycle (some a) (some b) ↔ SameCycle (removeNone f) a b := by
  constructor
  · intro hab
    have key := SameCycle.rel_of_forall_rel_apply (f := f)
      (r := fun x y : Option α => SameCycle (removeNone f) (x.getD a₀) (y.getD a₀))
      ⟨fun x => SameCycle.refl _ _, fun hxy => hxy.symm, fun hxy hyz => hxy.trans hyz⟩ ?_ hab
    · simpa using key
    · intro x
      rcases x with _ | x
      · rw [apply_none_of_apply_some h]
        exact sameCycle_apply_right.2 (SameCycle.refl _ _)
      · by_cases hx : x = a₀
        · rw [hx, h]
          exact SameCycle.refl _ _
        · rw [apply_some_of_ne h hx]
          exact sameCycle_apply_right.2 (SameCycle.refl _ _)
  · intro hab
    refine SameCycle.rel_of_forall_rel_apply (f := removeNone f)
      (r := fun x y : α => f.SameCycle (some x) (some y))
      ⟨fun x => SameCycle.refl _ _, fun hxy => hxy.symm, fun hxy hyz => hxy.trans hyz⟩ ?_ hab
    intro x
    by_cases hx : x = a₀
    · rw [hx, ← apply_none_of_apply_some h, ← h]
      exact sameCycle_apply_right.2 (sameCycle_apply_right.2 (SameCycle.refl _ _))
    · rw [← apply_some_of_ne h hx]
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)

/-- A point of `α` lies on the cycle of `none` for `f` exactly when it lies on the cycle, for
`removeNone f`, of the point sent to `none`. -/
theorem sameCycle_some_none_iff (h : f (some a₀) = none) {a : α} :
    f.SameCycle (some a) none ↔ SameCycle (removeNone f) a a₀ := by
  rw [← h, sameCycle_apply_right, sameCycle_some_some_iff h]

/-- Points that represent the cycles of `removeNone f` represent the cycles of `f`. -/
theorem existsUnique_sameCycle_some (h : f (some a₀) = none) {ι : Type*} {g : ι → α}
    (hg : ∀ a, ∃! c, SameCycle (removeNone f) (g c) a) (x : Option α) :
    ∃! c, f.SameCycle (some (g c)) x := by
  rcases x with _ | x
  · simpa only [sameCycle_some_none_iff h] using hg a₀
  · simpa only [sameCycle_some_some_iff h] using hg x

end Equiv.Perm
