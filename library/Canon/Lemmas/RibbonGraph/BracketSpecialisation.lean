import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exponent bookkeeping for the Kauffman bracket as a ribbon-graph polynomial

At `x = -A ^ 4`, `y = A ^ (-2) δ`, `z = δ⁻¹`, where `δ = -A ^ 2 - A ^ (-2)`, the term of a spanning
subgraph with `f` edges, `c` boundary circles and `j` components in the Bollobás–Riordan polynomial
of a graph with `E` edges, `V` vertices and `k` components becomes, after multiplication by
`A ^ (E - 2 V + 2 k) δ ^ (k - 1)`, the state term `A ^ (E - 2 f) δ ^ (c - 1)`.

* `Combinatorics.RibbonGraph.neg_pow_four_sub_one`: `-A ^ 4 - 1 = A ^ 2 δ`.
* `Combinatorics.RibbonGraph.bracketTerm_eq`: the identity of the two terms.
-/

namespace Combinatorics.RibbonGraph

variable {K : Type*} [Field K]

/-- With `δ = -A ^ 2 - A ^ (-2)` the value `x - 1` at `x = -A ^ 4` is `A ^ 2 δ`. -/
theorem neg_pow_four_sub_one {A : K} (hA : A ≠ 0) :
    -A ^ 4 - 1 = A ^ 2 * (-A ^ 2 - (A ^ 2)⁻¹) := by
  rw [mul_sub, mul_inv_cancel₀ (pow_ne_zero 2 hA)]
  ring

/-- The term of a spanning subgraph, specialised and multiplied by the prefactor, is the term of
the corresponding state. -/
theorem bracketTerm_eq {A δ : K} (hA : A ≠ 0) (hd : δ ≠ 0) (hx : -A ^ 4 - 1 = A ^ 2 * δ)
    {E V k f c j p n g : ℤ} (hp : p = j - k) (hn : n = f - V + j) (hg : g = j - c + n) :
    A ^ (E - 2 * V + 2 * k) * δ ^ (k - 1) *
        ((-A ^ 4 - 1) ^ p * (A ^ (-2 : ℤ) * δ) ^ n * δ⁻¹ ^ g) =
      A ^ (E - 2 * f) * δ ^ (c - 1) := by
  have h2 : A ^ (2 : ℕ) = A ^ (2 : ℤ) := (zpow_natCast A 2).symm
  rw [hx, h2, mul_zpow, mul_zpow, inv_zpow', ← zpow_mul, ← zpow_mul]
  have e1 : A ^ (E - 2 * f) = A ^ (E - 2 * V + 2 * k) * A ^ (2 * p) * A ^ (-2 * n) := by
    rw [← zpow_add₀ hA, ← zpow_add₀ hA]
    congr 1
    omega
  have e2 : δ ^ (c - 1) = δ ^ (k - 1) * δ ^ p * δ ^ n * δ ^ (-g) := by
    rw [← zpow_add₀ hd, ← zpow_add₀ hd, ← zpow_add₀ hd]
    congr 1
    omega
  rw [e1, e2]
  ring

end Combinatorics.RibbonGraph
