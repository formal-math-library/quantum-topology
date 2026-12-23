import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Commute.Basic

/-!
# A product of products in a monoid

In a commutative monoid this is `List.prod_map_mul`; in any monoid it holds when each second
factor commutes with the later first ones.

## Main results

* `List.prod_map_mul_of_pairwise`
-/

namespace List

variable {ι M : Type*} [Monoid M]

/-- A product of products, the second factors moved behind the first ones they commute with. -/
theorem prod_map_mul_of_pairwise (f g : ι → M) :
    ∀ l : List ι, l.Pairwise (fun i j => Commute (g i) (f j)) →
      (l.map fun i => f i * g i).prod = (l.map f).prod * (l.map g).prod
  | [], _ => (one_mul _).symm
  | i :: l, h => by
    obtain ⟨hi, hl⟩ := pairwise_cons.1 h
    have hc : Commute (g i) (l.map f).prod := Commute.list_prod_right _ _ fun a ha => by
      obtain ⟨j, hj, rfl⟩ := mem_map.1 ha
      exact hi j hj
    simp only [map_cons, prod_cons, prod_map_mul_of_pairwise f g l hl]
    rw [mul_assoc, ← mul_assoc (g i), hc.eq, mul_assoc, mul_assoc]

end List
