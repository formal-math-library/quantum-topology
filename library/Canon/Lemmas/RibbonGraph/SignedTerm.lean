import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exponent bookkeeping for the signed Bollobás–Riordan polynomial at the bracket point

Let `u` and `w` be square roots of `x = B d / A` and `y = A d / B` with `u * w = d`.  For a spanning
subgraph `F` of a signed ribbon graph with rank `r`, nullity `n`, `j` components, `b` boundary
circles, `e₊` and `e₋` positive and negative edges in it, and `f₊`, `f₋` outside it, the term
`x ^ (r(G) - r + s) y ^ (n - s) z ^ (j - b + n)`, `s = (e₋ - f₋) / 2`, multiplied by
`A ^ r(G) B ^ n(G) d ^ (k(G) - 1)`, is the term `A ^ (e₊ + f₋) B ^ (e₋ + f₊) d ^ (b - 1)` of a
state.

* `Combinatorics.RibbonGraph.signedTerm_eq`: the identity of the two terms.
-/

namespace Combinatorics.RibbonGraph

variable {K : Type*} [Field K]

/-- The term of a spanning subgraph at `x = B d / A`, `y = A d / B`, `z = 1 / d`, with square
roots `u` of `x` and `w` of `y` whose product is `d`, times the prefactor, is the state term. -/
theorem signedTerm_eq {A B d u w : K} (hA : A ≠ 0) (hB : B ≠ 0) (hd : d ≠ 0)
    (hu : u ^ 2 = B * d / A) (huw : u * w = d)
    {V rG nG kG r n j b ep em fp fm : ℤ} (hrG : rG = V - kG) (hr : r = V - j)
    (hn : n = ep + em - r) (hnG : nG = ep + em + fp + fm - rG) :
    A ^ rG * B ^ nG * d ^ (kG - 1) *
        (u ^ (2 * (rG - r) + (em - fm)) * w ^ (2 * n - (em - fm)) * d⁻¹ ^ (j - b + n)) =
      A ^ (ep + fm) * B ^ (em + fp) * d ^ (b - 1) := by
  have hu0 : u ≠ 0 := fun h => hd (by rw [← huw, h, zero_mul])
  obtain rfl : w = d / u := by rw [← huw, mul_div_cancel_left₀ w hu0]
  have hsq : ∀ q : ℤ, u ^ (2 * q) = B ^ q * d ^ q * A ^ (-q) := fun q => by
    rw [zpow_mul, show u ^ (2 : ℤ) = u ^ (2 : ℕ) from zpow_natCast u 2, hu, div_zpow, mul_zpow,
      div_eq_mul_inv, zpow_neg]
  set e : ℤ := rG - r - n + (em - fm) with he
  have h1 : u ^ (2 * (rG - r) + (em - fm)) * (d / u) ^ (2 * n - (em - fm)) =
      u ^ (2 * e) * d ^ (2 * n - (em - fm)) := by
    rw [div_zpow, div_eq_mul_inv, ← zpow_neg, mul_comm (d ^ _) (u ^ _), ← mul_assoc,
      ← zpow_add₀ hu0]
    congr 2
    omega
  rw [h1, hsq, inv_zpow']
  have eA : A ^ (ep + fm) = A ^ rG * A ^ (-e) := by
    rw [← zpow_add₀ hA]; congr 1; omega
  have eB : B ^ (em + fp) = B ^ nG * B ^ e := by
    rw [← zpow_add₀ hB]; congr 1; omega
  have eD : d ^ (b - 1) =
      d ^ (kG - 1) * d ^ e * d ^ (2 * n - (em - fm)) * d ^ (-(j - b + n)) := by
    rw [← zpow_add₀ hd, ← zpow_add₀ hd, ← zpow_add₀ hd]; congr 1; omega
  rw [eA, eB, eD]
  ring

end Combinatorics.RibbonGraph
