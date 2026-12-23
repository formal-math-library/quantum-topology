import Canon.Bridge.Proofs.TuraevViro.InvariantOddStateSum

/-!
# The factor of a side of a tetrahedron

The proof that compares the two normalisations of the Turaev–Viro invariant at an odd level gives
every side of a tetrahedron a factor `√-1 ^ s Δ`, with `s` the half sum of its three colours. The
number `Δ` is the official triangle coefficient of the halves of the colours.

## Main results

* `Published3.Links.SideFactor.sideFactor_eq`: the factor of a side with any three colours.
-/

namespace Published3.Links.SideFactor

open QuantumGroup TuraevViro.GluedTetrahedra

/-- The product that defines the quantum factorials of the triangle coefficient. -/
private theorem prod_eq_qFactorial (v : ℂˣ) (n : ℕ) :
    ∏ i ∈ Finset.range n, ∑ k ∈ Finset.range (i + 1), (v : ℂ) ^ ((i : ℤ) - 2 * (k : ℤ)) =
      QuantumGroup.qFactorial v n := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [QuantumGroup.qInt, Int.sign_eq_one_of_pos (by omega), Int.cast_one, one_mul,
    show ((i : ℤ) + 1).natAbs = i + 1 by omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Units.val_zpow_eq_zpow_val, Nat.cast_succ, add_sub_cancel_right]

/-- **The factor of a side.** For all natural numbers `i`, `j`, `k` the factor of a side with these
colours is `√-1 ^ s` times the triangle coefficient of `i / 2`, `j / 2`, `k / 2` at `A²`, where `s`
is the half of `i + j + k`, rounded down. -/
theorem sideFactor_eq (A : ℂˣ) (i j k : ℕ) :
    sideFactor A {i, j, k} =
      Complex.I ^ ((i + j + k) / 2) * triangleCoefficient (A ^ 2) (i / 2) (j / 2) (k / 2) := by
  have hs : ⌊(i / 2 + j / 2 + k / 2 : ℚ)⌋₊ = (i + j + k) / 2 := by
    rw [show (i / 2 + j / 2 + k / 2 : ℚ) = ((i + j + k : ℕ) : ℚ) / (2 : ℕ) by push_cast; ring]
    exact Nat.floor_div_eq_div _ _
  simp only [triangleCoefficient, prod_eq_qFactorial, floor_half_add_sub, hs, sideFactor,
    TuraevViro.triX, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, Multiset.sum_cons, Multiset.sum_singleton,
    ← add_assoc]
  rw [show (i + j - k) / 2 = (i + j + k) / 2 - k by omega,
    show (i + k - j) / 2 = (i + j + k) / 2 - j by omega,
    show (j + k - i) / 2 = (i + j + k) / 2 - i by omega]
  congr 3
  ring

end Published3.Links.SideFactor
