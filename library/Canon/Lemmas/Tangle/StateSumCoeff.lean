/-
The coefficient of a crossingless pairing in a weighted sum of crossingless pairings.
-/
import Canon.Lemmas.Tangle.BracketCrossing

/-!
# Coefficients of a sum of crossingless pairings

A sum over a finite index set in which each index enters with a pairing of the end points times a
weight, and not at all when its pairing is not crossingless, has at a given crossingless pairing
the sum of the weights of the indices with that pairing.  For the resolutions of a code of a
tangle diagram, with any rule that gives the pairing and the weight of a resolution, this computes
the brackets of small codes.

## Main result

* `TemperleyLiebB.sum_single_apply`: the coefficient of a crossingless pairing in a weighted sum
  of pairings.
-/

namespace TemperleyLiebB

/-- The coefficient of a crossingless pairing `τ` in a sum over a finite index set in which the
index `s` enters with the crossingless pairing `d s`, whose underlying pairing is `p s`, times the
weight `w s`, and not at all when `p s` is not crossingless: the sum of `w s` over the indices `s`
with `p s = τ`. -/
theorem sum_single_apply {a b : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → Fin a ⊕ Fin b → Fin a ⊕ Fin b) (d : ∀ s, IsDiagram (p s) → Diagram a b)
    (hd : ∀ s h, (d s h).1 = p s) (w : ι → LaurentPolynomial ℤ) (τ : Diagram a b) :
    (∑ s : ι, if h : IsDiagram (p s) then Finsupp.single (d s h) (w s) else 0) τ =
      ∑ s ∈ Finset.univ.filter (fun s : ι => p s = τ.1), w s := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : IsDiagram (p s)
  · rw [dif_pos h, Finsupp.single_apply]
    have e : d s h = τ ↔ p s = τ.1 :=
      ⟨fun e => by rw [← e, hd], fun e => Subtype.ext ((hd s h).trans e)⟩
    by_cases h' : p s = τ.1
    · rw [if_pos (e.mpr h'), if_pos h']
    · rw [if_neg (fun x => h' (e.mp x)), if_neg h']
  · rw [dif_neg h, Finsupp.zero_apply, if_neg]
    intro e
    exact h (e ▸ τ.2)

end TemperleyLiebB
