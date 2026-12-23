/-
A quantity that survives small changes of time and changes of single parameters is constant.
-/
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Exchange of parameters

A family of objects depends on a time `t` in a connected space and on finitely many parameters
`s i`.  Some members of the family are good, and these have a value.  A good member stays good, with
the same value, when the time changes a little; and when one parameter is replaced by almost any
other, again with the same value.  If there is a good member at every time, then all good members
have the same value.

In the application the members are positions of the representations of two handlebodies in those of
their common boundary, the parameters are those of finitely many twists, a position is good if the
two sets meet cleanly, and the value is a corrected number of irreducible classes.

## Main result

* `ComparisonTheorems.Walker.eq_of_exchange`
-/

open Function Filter Set
open scoped Topology

namespace ComparisonTheorems.Walker

variable {T ι R α : Type*} {C : Set (T × (ι → R))} {Q : T × (ι → R) → α}

/-- Two good members at one time have the same value: both are changed, one parameter after the
other, into a common third one. -/
theorem eq_of_exchange_of_fst_eq [Finite ι] [DecidableEq ι] [Infinite R]
    (hfin : ∀ p ∈ C, ∀ i, {r | (p.1, update p.2 i r) ∉ C}.Finite)
    (hQ : ∀ p ∈ C, ∀ i r, (p.1, update p.2 i r) ∈ C → Q (p.1, update p.2 i r) = Q p)
    {t : T} {s s' : ι → R} (hs : (t, s) ∈ C) (hs' : (t, s') ∈ C) : Q (t, s) = Q (t, s') := by
  have := Fintype.ofFinite ι
  suffices h : ∀ A : Finset ι, ∃ u u' : ι → R, (t, u) ∈ C ∧ (t, u') ∈ C ∧ (∀ i ∈ A, u i = u' i) ∧
      Q (t, u) = Q (t, s) ∧ Q (t, u') = Q (t, s') by
    obtain ⟨u, u', -, -, h, h₁, h₂⟩ := h Finset.univ
    rw [← h₁, ← h₂, funext fun i => h i (Finset.mem_univ i)]
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨s, s', hs, hs', by simp, rfl, rfl⟩
  | insert j A hj IH =>
    obtain ⟨u, u', hu, hu', h, h₁, h₂⟩ := IH
    obtain ⟨r, hr⟩ := ((hfin _ hu j).union (hfin _ hu' j)).exists_notMem
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hr
    refine ⟨update u j r, update u' j r, hr.1, hr.2, fun i hi => ?_, (hQ _ hu j r hr.1).trans h₁,
      (hQ _ hu' j r hr.2).trans h₂⟩
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simpa [hij] using h i (Finset.mem_of_mem_insert_of_ne hi hij)

/-- **Exchange of parameters**: if good members stay good, with the same value, under small changes
of time and under almost all changes of one parameter, and exist at every time, then all good
members have the same value. -/
theorem eq_of_exchange [TopologicalSpace T] [PreconnectedSpace T] [Finite ι] [DecidableEq ι]
    [Infinite R] (htime : ∀ p ∈ C, ∀ᶠ t in 𝓝 p.1, (t, p.2) ∈ C ∧ Q (t, p.2) = Q p)
    (hfin : ∀ p ∈ C, ∀ i, {r | (p.1, update p.2 i r) ∉ C}.Finite)
    (hQ : ∀ p ∈ C, ∀ i r, (p.1, update p.2 i r) ∈ C → Q (p.1, update p.2 i r) = Q p)
    (hex : ∀ t, ∃ s, (t, s) ∈ C) {p q : T × (ι → R)} (hp : p ∈ C) (hq : q ∈ C) : Q p = Q q := by
  choose s hs using hex
  have hconst : IsLocallyConstant fun t => Q (t, s t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    filter_upwards [htime _ (hs t)] with t' ht'
    rw [← ht'.2]
    exact eq_of_exchange_of_fst_eq hfin hQ (hs t') ht'.1
  have h := hconst.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ p.1) (mem_univ q.1)
  exact (eq_of_exchange_of_fst_eq hfin hQ hp (hs p.1)).trans
    (h.trans (eq_of_exchange_of_fst_eq hfin hQ (hs q.1) hq))

end ComparisonTheorems.Walker
