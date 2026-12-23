import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic for the inequivalence of twisted doubles of groups of order `pq`

* `pow_eq_or_eq_inv_of_add_inv_eq`: `x + x⁻¹ = y + y⁻¹` only for `x = y` and `x = y⁻¹`;
* `modEq_one_or_modEq_neg_one`: if `n ^ c + n ^ (-c) = n + n⁻¹` for an element of order `p`
  then `c` is `1` or `-1` modulo `p`;
* `exists_polynomial_eval_pow`: prescribed values at the powers of a primitive root of unity;
* `rackMap_iterate`: on a field where `N` has odd order `p ≠ 1`, the map
  `(i, y) ↦ (y, y + N * (i - y))` has period `2 * p`.
-/

namespace TensorCat.MignardSchauenburg

/-- A sum `x + x⁻¹` determines `x` up to inversion. -/
theorem pow_eq_or_eq_inv_of_add_inv_eq {K : Type*} [Field K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x + x⁻¹ = y + y⁻¹) : x = y ∨ x = y⁻¹ := by
  have h1 : (x - y) * (x * y - 1) = 0 := by
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.mp h1 with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h1))

/-- The exponents `c` with `n ^ c + n ^ (-c) = n + n⁻¹`, for `n` of order `p`. -/
theorem modEq_one_or_modEq_neg_one {K : Type*} [Field K] {n : Kˣ} {p : ℕ} (hn : orderOf n = p)
    {c : ℤ} (h : ((n ^ c : Kˣ) : K) + ((n ^ (-c) : Kˣ) : K) = (n : K) + ((n⁻¹ : Kˣ) : K)) :
    (c : ZMod p) = 1 ∨ (c : ZMod p) = -1 := by
  have key : ∀ d : ℤ, n ^ c = n ^ d → (c : ZMod p) = d := fun d hd => by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← hn, orderOf_dvd_iff_zpow_eq_one, zpow_sub, hd]
    exact mul_inv_cancel _
  rw [zpow_neg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val] at h
  rcases pow_eq_or_eq_inv_of_add_inv_eq (Units.ne_zero _) (Units.ne_zero _) h with h | h
  · refine Or.inl ?_
    simpa using key 1 (by rw [zpow_one]; exact Units.ext h)
  · refine Or.inr ?_
    simpa using key (-1) (by
      rw [zpow_neg_one]
      exact Units.ext (h.trans (Units.val_inv_eq_inv_val n).symm))

/-- A polynomial with prescribed values at the powers of a primitive root of unity. -/
theorem exists_polynomial_eval_pow {K : Type*} [Field K] {p : ℕ} [NeZero p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (g : ZMod p → K) :
    ∃ P : Polynomial K, ∀ d : ZMod p, P.eval (ζ ^ d.val) = g d := by
  classical
  refine ⟨Lagrange.interpolate Finset.univ (fun d : ZMod p => ζ ^ d.val) g, fun d => ?_⟩
  refine Lagrange.eval_interpolate_at_node (v := fun d : ZMod p => ζ ^ d.val) g
    (fun a _ b _ hab => ?_) (Finset.mem_univ d)
  exact ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) hab)

/-- The map of pairs given by the self-braiding of a class of translates: `(i, y)` goes to
`(y, y + N * (i - y))`. -/
def rackMap {K : Type*} [Ring K] (N : K) (x : K × K) : K × K :=
  (x.2, x.2 + N * (x.1 - x.2))

/-- The iterates of `TensorCat.MignardSchauenburg.rackMap`. -/
theorem rackMap_iterate_eq {K : Type*} [CommRing K] (N : K) (x : K × K) (t : ℕ) :
    (rackMap N)^[t] x =
      (x.1 - (x.1 - x.2) * ∑ s ∈ Finset.range t, (-N) ^ s,
        x.1 - (x.1 - x.2) * ∑ s ∈ Finset.range (t + 1), (-N) ^ s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    refine Prod.ext rfl ?_
    simp only [rackMap]
    rw [Finset.sum_range_succ _ (t + 1), Finset.sum_range_succ _ t]
    ring

/-- The period of `TensorCat.MignardSchauenburg.rackMap`. -/
theorem rackMap_iterate {K : Type*} [Field K] {N : K} {p : ℕ} (hN : N ^ p = 1)
    (hN' : -N ≠ 1) (x : K × K) : (rackMap N)^[2 * p] x = x := by
  have h0 : (-N) ^ (2 * p) = 1 := by rw [pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul, hN, one_pow]
  have hs : ∑ s ∈ Finset.range (2 * p), (-N) ^ s = 0 := by
    rw [geom_sum_eq hN', h0, sub_self, zero_div]
  rw [rackMap_iterate_eq, Finset.sum_range_succ, hs, h0]
  refine Prod.ext ?_ ?_ <;> simp

end TensorCat.MignardSchauenburg
