import Canon.Lemmas.SatakeTheory.Tori.Characters.Representatives

/-!
# Families on the classes of an equivalence relation

Let `J` be a finite linearly ordered set and `l₀` an element of `L`.  Families in `L` that are `l₀`
at all elements of `J` but the least of every class of an equivalence relation are the families on
the set of classes.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.leastFamilies l₀ r`: the families, with
  `SatakeTheory.CoarseFunctor.leastFamilies_anti`.
* `SatakeTheory.CoarseFunctor.exists_equiv_leastFamilies`: the families on the classes.
-/

namespace SatakeTheory.CoarseFunctor

variable {J L : Type*} [LinearOrder J] (l₀ : L)

/-- The families that are `l₀` at all elements but the least of every class. -/
def leastFamilies (r : Setoid J) : Set (J → L) := {l | ∀ i j, r i j → i < j → l j = l₀}

/-- A larger relation has fewer families. -/
theorem leastFamilies_anti {r s : Setoid J} (h : r ≤ s) : leastFamilies l₀ s ⊆ leastFamilies l₀ r :=
  fun _ hl i j hij => hl i j (h hij)

/-- **These families are the families on the classes.**  Products of values over the classes are the
values there, if `l₀` has value one. -/
theorem exists_equiv_leastFamilies [Fintype J] (r : Setoid J) [DecidableEq (Quotient r)] {M : Type*}
    [CommMonoid M] {c : L → M} (h₀ : c l₀ = 1) :
    ∃ e : leastFamilies l₀ r ≃ (Quotient r → L), ∀ l,
      (fun q => ∏ i with Quotient.mk r i = q, c (l.1 i)) = c ∘ e l := by
  classical
  choose m hm hm' using Tori.exists_least r
  have hj (j) : r (m (Quotient.mk r j)) j := Quotient.exact (hm _)
  let f (l : leastFamilies l₀ r) (q : Quotient r) : L := l.1 (m q)
  have hf : Function.Bijective f := by
    refine ⟨fun l l' h => Subtype.ext (funext fun j => ?_), fun g => ⟨⟨fun j =>
      if j = m (Quotient.mk r j) then g (Quotient.mk r j) else l₀, fun i j hij hlt => if_neg ?_⟩,
        funext fun q => by simp [f, hm]⟩⟩
    · rcases (hm' _ j (hj j)).eq_or_lt with e | hlt
      · rw [← e]
        exact congrFun h _
      · rw [l.2 _ _ (hj j) hlt, l'.2 _ _ (hj j) hlt]
    · intro e
      exact absurd (hm' _ i (Quotient.exact ((hm _).trans (Quotient.sound hij).symm)))
        (not_le.2 (e ▸ hlt))
  refine ⟨.ofBijective f hf, fun l => funext fun q => ?_⟩
  refine Finset.prod_eq_single_of_mem (m q) (by simp [hm]) fun j hj hne => ?_
  have hj' : r (m q) j := Quotient.exact ((hm q).trans (Finset.mem_filter.1 hj).2.symm)
  rw [l.2 _ _ hj' ((hm' q j hj').lt_of_ne hne.symm), h₀]

end SatakeTheory.CoarseFunctor
