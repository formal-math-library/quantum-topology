import Canon.Lemmas.MarkedSurface.Basis.BraceletProducts

/-!
# The bracelet of one weighted curve

The factor of a weighted curve in a bracelet is the bracelet of the collection that has only this
curve. For the weight `0` the curve is absent from the collection, whose bracelet is `1`, while the
factor of a loop is `T₀ = 2`.

## Main results

* `Published3.Links.MarkedSurface.braceletFactor_eq_bracelet`
-/

open MarkedSurface

namespace Published3.Links.MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- **The factor of a weighted curve is its bracelet.**  This holds for all weights but `0`, and the
bracelet of any collection is the product of the factors of its curves. -/
theorem braceletFactor_eq_bracelet :
    (∀ (C : Set S) {a : ℕ}, a ≠ 0 → braceletFactor M C a = bracelet M (Finsupp.single C a)) ∧
      ∀ μ : Set S →₀ ℕ, bracelet M μ = μ.prod (braceletFactor M) := by
  refine ⟨fun C a ha => ?_, bracelet_eq_prod_braceletFactor M⟩
  rw [bracelet_eq_prod_braceletFactor, Finsupp.prod, Finsupp.support_single _ ha,
    Finset.prod_singleton, Finsupp.single_eq_same]

/-- For the weight `0` the factor of a loop is `2`, and the bracelet is `1`. -/
theorem braceletFactor_zero {C : Set S} (hC : C ∩ M = ∅) :
    braceletFactor M C 0 = 2 ∧ bracelet M (Finsupp.single C 0) = 1 := by
  constructor
  · rw [braceletFactor, if_pos hC, Nat.cast_zero, Polynomial.Chebyshev.C_zero, map_ofNat]
  · rw [Finsupp.single_zero, bracelet_eq_prod_braceletFactor, Finsupp.prod_zero_index]

end Published3.Links.MarkedSurface
