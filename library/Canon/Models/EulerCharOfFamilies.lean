import Canon.Models.EulerCharContractible

universe u

open AlgebraicTopology

namespace EulerCharModels

/-- If `H_k(X; ℚ)` has rank `0` for every `k ≥ n`, then
`χ(X) = ∑_{k < n} (-1)^k dim H_k(X; ℚ)`. -/
theorem eulerChar_eq_sum_range (X : Type u) [TopologicalSpace X] (n : ℕ)
    (h : ∀ k, n ≤ k → Module.finrank ℚ (HQ k X) = 0) :
    eulerChar X = ∑ k ∈ Finset.range n, (-1) ^ k * (Module.finrank ℚ (HQ k X) : ℤ) :=
  eulerChar_eq_sum X (Finset.range n) fun k hk => h k (Nat.le_of_not_lt (Finset.mem_range.not.1 hk))

end EulerCharModels
