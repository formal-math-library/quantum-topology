/-
Pigeonhole principles for relations with boundedly many classes.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

/-!
# Representatives and a two-level pigeonhole principle

* `TensorCat.exists_fin_forall_exists_rel`: if among any `B + 1` elements two at distinct places
  are related by `r`, then finitely many elements suffice for every element to be related to
  one of them, in one of the two orders.
* `TensorCat.exists_bound_of_forall_exists_bound`: let `r₁` be symmetric with this property, and
  suppose that for every `x` there is a bound `K` such that among `K + 1` elements to which `x`
  is `r₁`-related two at distinct places are `r₂`-related.  Then one bound `N` serves for all
  elements: among any `N + 1` elements two at distinct places are `r₂`-related.  The bounds `K`
  need not be uniform in `x`.
-/

namespace TensorCat

/-- **Representatives.**  If among any `B + 1` elements two at distinct places are related by
`r`, then there are finitely many elements such that every element is related to one of them,
in one of the two orders: a longest list of pairwise unrelated elements. -/
theorem exists_fin_forall_exists_rel {ι : Type*} (r : ι → ι → Prop) (B : ℕ)
    (hB : ∀ f : Fin (B + 1) → ι, ∃ i j, i ≠ j ∧ r (f i) (f j)) :
    ∃ (m : ℕ) (y : Fin m → ι), ∀ x, ∃ p, r x (y p) ∨ r (y p) x := by
  classical
  let P : ℕ → Prop := fun n => ∃ l : List ι, l.length = n ∧ l.Pairwise fun a b => ¬ r a b ∧ ¬ r b a
  have hP0 : P 0 := ⟨[], rfl, List.Pairwise.nil⟩
  have hle : ∀ n, P n → n ≤ B := by
    rintro n ⟨l, rfl, hl⟩
    by_contra hn
    have hlt : B + 1 ≤ l.length := by omega
    obtain ⟨i, j, hij, hr⟩ := hB fun i => l.get ⟨i, lt_of_lt_of_le i.2 hlt⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact (List.pairwise_iff_get.1 hl ⟨i, _⟩ ⟨j, _⟩ h).1 hr
    · exact (List.pairwise_iff_get.1 hl ⟨j, _⟩ ⟨i, _⟩ h).2 hr
  obtain ⟨l, hlen, hl⟩ : P (Nat.findGreatest P B) := Nat.findGreatest_spec (Nat.zero_le B) hP0
  refine ⟨l.length, l.get, fun x => ?_⟩
  by_contra hx
  push Not at hx
  have hP : P (Nat.findGreatest P B + 1) := by
    refine ⟨x :: l, by rw [List.length_cons, hlen], List.pairwise_cons.2 ⟨fun a ha => ?_, hl⟩⟩
    obtain ⟨p, rfl⟩ := List.mem_iff_get.1 ha
    exact hx p
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hle _ hP) hP

/-- **A two-level pigeonhole principle.**  Let `r₁` be a symmetric relation such that among any
`B + 1` elements two at distinct places are `r₁`-related, and suppose that every `x` has a bound
`K` such that among any `K + 1` elements to which `x` is `r₁`-related two at distinct places are
`r₂`-related.  Then some `N` is such that among any `N + 1` elements two at distinct places are
`r₂`-related. -/
theorem exists_bound_of_forall_exists_bound {ι : Type*} (r₁ r₂ : ι → ι → Prop)
    (hsymm : ∀ a b, r₁ a b → r₁ b a) (B : ℕ)
    (hB : ∀ f : Fin (B + 1) → ι, ∃ i j, i ≠ j ∧ r₁ (f i) (f j))
    (hK : ∀ x : ι, ∃ K : ℕ, ∀ f : Fin (K + 1) → ι, (∀ i, r₁ x (f i)) →
      ∃ i j, i ≠ j ∧ r₂ (f i) (f j)) :
    ∃ N : ℕ, ∀ f : Fin (N + 1) → ι, ∃ i j, i ≠ j ∧ r₂ (f i) (f j) := by
  classical
  obtain ⟨m, y, hy⟩ := exists_fin_forall_exists_rel r₁ B hB
  choose K hK using hK
  refine ⟨∑ p, K (y p), fun f => ?_⟩
  have hy' : ∀ i, ∃ p, r₁ (y p) (f i) := fun i => by
    obtain ⟨p, hp | hp⟩ := hy (f i)
    · exact ⟨p, hsymm _ _ hp⟩
    · exact ⟨p, hp⟩
  choose q hq using hy'
  -- some representative gets more than its bound
  obtain ⟨p, hp⟩ : ∃ p, K (y p) < (Finset.univ.filter fun i => q i = p).card := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (Fin (∑ p, K (y p) + 1))).card =
        ∑ p, (Finset.univ.filter fun i => q i = p).card :=
      Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_univ (q i)
    have h2 : ∑ p, (Finset.univ.filter fun i => q i = p).card ≤ ∑ p, K (y p) :=
      Finset.sum_le_sum fun p _ => hcon p
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  let g := (Finset.univ.filter fun i => q i = p).orderEmbOfCardLe (Nat.succ_le_of_lt hp)
  have hg : ∀ t, q (g t) = p := fun t =>
    (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ (Nat.succ_le_of_lt hp) t)).2
  obtain ⟨i, j, hij, h⟩ := hK (y p) (fun t => f (g t)) fun t => by
    have := hq (g t)
    rwa [hg t] at this
  exact ⟨g i, g j, fun h' => hij (g.injective h'), h⟩

end TensorCat
