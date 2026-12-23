/-
The first return of a permutation of a finite set to a subset.
-/
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# First returns

The first return of a permutation of a finite set to a subset is a permutation of the subset, with
the same cycles there.  A permutation that joins a finite set into one cycle returns after as many
steps as the set has members.

## Main definitions

* `LowDimensionalTopology.Matching.returnPerm`: the first return.

## Main results

* `LowDimensionalTopology.Matching.returnPerm_eq`: its characterisation.
* `LowDimensionalTopology.Matching.exists_iterate_returnPerm`: it keeps the cycles.
* `LowDimensionalTopology.Matching.iterate_card_eq_self`: the length of a single cycle.
-/

namespace LowDimensionalTopology.Matching

open Equiv

variable {α : Type*} [Finite α] (g : Perm α) (p : α → Prop)

omit p in
/-- Some positive power of a permutation of a finite set fixes a given element. -/
theorem exists_pos_iterate_eq (x : α) : ∃ m, 0 < m ∧ g^[m] x = x := by
  cases nonempty_fintype α
  exact ⟨orderOf g, orderOf_pos g, by rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl⟩

/-- The element at which the orbit of a member of the subset is there again. -/
noncomputable def returnTo (x : {x // p x}) : {x // p x} :=
  open Classical in
  have h : ∃ m, 0 < m ∧ p (g^[m] x) :=
    (exists_pos_iterate_eq g x.1).elim fun m hm => ⟨m, hm.1, hm.2.symm ▸ x.2⟩
  ⟨g^[Nat.find h] x, (Nat.find_spec h).2⟩

/-- The first return, seen at a first time. -/
theorem returnTo_eq (x : {x // p x}) {m : ℕ} (hm : 0 < m) (h : p (g^[m] x))
    (hlt : ∀ j, 0 < j → j < m → ¬ p (g^[j] x)) : (returnTo g p x : α) = g^[m] x := by
  classical
  unfold returnTo
  simp only
  congr 1
  exact (Nat.find_eq_iff _).2 ⟨⟨hm, h⟩, fun j hj hjp => hlt j hjp.1 hj hjp.2⟩

/-- There is a first time of return. -/
theorem exists_returnTo (x : {x // p x}) : ∃ m, 0 < m ∧ (returnTo g p x : α) = g^[m] x ∧
    ∀ j, 0 < j → j < m → ¬ p (g^[j] x) := by
  classical
  have h : ∃ m, 0 < m ∧ p (g^[m] x) :=
    (exists_pos_iterate_eq g x.1).elim fun m hm => ⟨m, hm.1, hm.2.symm ▸ x.2⟩
  exact ⟨Nat.find h, (Nat.find_spec h).1, rfl, fun j hj hlt hp => Nat.find_min h hlt ⟨hj, hp⟩⟩

/-- The first return is injective. -/
theorem returnTo_injective : Function.Injective (returnTo g p) := by
  suffices key : ∀ x y : {x // p x}, ∀ a b : ℕ, 0 < a → a ≤ b →
      (∀ j, 0 < j → j < b → ¬ p (g^[j] y)) → g^[a] x = g^[b] y → x = y by
    intro x y hxy
    obtain ⟨a, ha, hx, hxl⟩ := exists_returnTo g p x
    obtain ⟨b, hb, hy, hyl⟩ := exists_returnTo g p y
    have e : g^[a] x = g^[b] y := by rw [← hx, ← hy, hxy]
    rcases le_total a b with h | h
    · exact key x y a b ha h hyl e
    · exact (key y x b a hb h hxl e.symm).symm
  intro x y a b ha hab hmin e
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Function.iterate_add_apply] at e
  have hxy := g.injective.iterate a e
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact Subtype.ext (by simpa using hxy)
  · exact absurd (hxy ▸ x.2) (hmin c hc (by omega))

/-- The first return of `g` to `p`, as a permutation. -/
noncomputable def returnPerm : Perm {x // p x} :=
  Equiv.ofBijective (returnTo g p) (Finite.injective_iff_bijective.1 (returnTo_injective g p))

/-- The first return, evaluated. -/
theorem returnPerm_apply (x : {x // p x}) : returnPerm g p x = returnTo g p x :=
  rfl

/-- **The first return is where the orbit is in the subset again for the first time.** -/
theorem returnPerm_eq (x : {x // p x}) {m : ℕ} (hm : 0 < m) (h : p (g^[m] x))
    (hlt : ∀ j, 0 < j → j < m → ¬ p (g^[j] x)) : (returnPerm g p x : α) = g^[m] x :=
  returnTo_eq g p x hm h hlt

/-- **The first return reaches every later member of the orbit.** -/
theorem exists_iterate_returnPerm {x y : {x // p x}} {j : ℕ} (h : g^[j] x = y) :
    ∃ i, (returnPerm g p)^[i] x = y := by
  induction j using Nat.strong_induction_on generalizing x with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨0, Subtype.ext h⟩
    · obtain ⟨m, hm, hx, hlt⟩ := exists_returnTo g p x
      have hmj : m ≤ j := not_lt.1 fun hlt' => hlt j hj hlt' (h ▸ y.2)
      obtain ⟨i, hi⟩ := ih (j - m) (by omega) (x := returnPerm g p x) (by
        rw [returnPerm_apply, hx, ← Function.iterate_add_apply, Nat.sub_add_cancel hmj, h])
      exact ⟨i + 1, by rw [Function.iterate_succ_apply, hi]⟩

omit p in
/-- **The length of a cycle.**  If the iterates of `x` are exactly a set of `d` elements, then the
`d`-th one is `x`. -/
theorem iterate_card_eq_self {P : α → Prop} {x : α} (hP : ∀ i, P (g^[i] x))
    (hcov : ∀ y, P y → ∃ i, g^[i] x = y) : g^[Nat.card {y // P y}] x = x := by
  obtain ⟨m, hm, hmx⟩ := exists_pos_iterate_eq g x
  have hper : 0 < Function.minimalPeriod g x :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨m, hm, hmx⟩
  have hcard : Nat.card (Fin (Function.minimalPeriod g x)) = Nat.card {y // P y} := by
    refine Nat.card_eq_of_bijective (fun i => ⟨g^[i.1] x, hP i.1⟩) ⟨?_, ?_⟩
    · intro i j e
      exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 (congrArg Subtype.val e))
    · rintro ⟨y, hy⟩
      obtain ⟨i, rfl⟩ := hcov y hy
      exact ⟨⟨i % _, Nat.mod_lt _ hper⟩, Subtype.ext (Function.iterate_mod_minimalPeriod_eq)⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  rw [← hcard]
  exact Function.iterate_minimalPeriod

end LowDimensionalTopology.Matching
