/-
The factor of an edge as a product of two disc factors.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Edge factors and disc factors

Along a rigid curve with tangent weight `d u` a normal weight `x` of a summand of degree `k`
gives `g (d k)`, where `g n` is the Euler class of the obstructions by that of the deformations:
`g (-1) = 1` and `g (n - 1) = g n * (x - n u)` for every integer `n`.  For a Calabi–Yau normal
bundle, of degrees `k` and `-2 - k` with weights `x` and `-x - d u`, the product is a product of
the two disc factors at the ends, up to the sign `(-1) ^ (d k + 1)`.

## Main results

* `TopologicalVertex.discProduct`: the numerator of a disc factor.
* `TopologicalVertex.normalFactor_mul_normalFactor`: the product for a Calabi–Yau normal bundle.
* `TopologicalVertex.discProduct_complement`: the other normal weight.
-/

noncomputable section

namespace TopologicalVertex

variable {K : Type*} [Field K]

/-- The product `(x + u) (x + 2 u) ⋯ (x + (d - 1) u)`. -/
def discProduct (d : ℕ) (x u : K) : K :=
  ∏ i ∈ Finset.range (d - 1), (x + ((i + 1 : ℕ) : K) * u)

/-- The other normal weight of a disc, `-x - d u`, changes the product by `(-1) ^ (d - 1)`. -/
theorem discProduct_complement (d : ℕ) (x u : K) :
    discProduct d (-x - d * u) u = (-1) ^ (d - 1) * discProduct d x u := by
  rw [discProduct, discProduct, ← Finset.prod_range_reflect,
    show ((-1 : K)) ^ (d - 1) = ∏ _i ∈ Finset.range (d - 1), (-1 : K) by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h : ((d - 1 - 1 - i + 1 : ℕ) : K) = d - ((i + 1 : ℕ) : K) := by
    rw [show d - 1 - 1 - i + 1 = d - (i + 1) by omega, Nat.cast_sub (by omega)]
  rw [h]
  ring

/-- **The normal factor of a Calabi–Yau edge**: for `g (-1) = 1`, `g (n - 1) = g n (x - n u)` and
the same for `h` at the weight `-x - d u`, the product `g n h (-2 d - n)` is, up to
`(-1) ^ (n + 1)`, that of the disc products at the two ends, the far one at the weight `x - n u`
and the tangent `-u`. -/
theorem normalFactor_mul_normalFactor {d : ℕ} (hd : 0 < d) {x u : K}
    (hne : ∀ j : ℤ, x + j * u ≠ 0) {g h : ℤ → K} (hg1 : g (-1) = 1) (hh1 : h (-1) = 1)
    (hg : ∀ n, g (n - 1) = g n * (x - n * u))
    (hh : ∀ n, h (n - 1) = h n * (-x - d * u - n * u)) (n : ℤ) :
    g n * h (-2 * d - n) =
      (-1) ^ (n + 1) * discProduct d x u * discProduct d (x - n * u) (-u) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  set R : ℤ → K := fun m => (-1) ^ (m + 1) * discProduct (e + 1) x u *
    discProduct (e + 1) (x - m * u) (-u)
  set G : ℤ → K := fun m => g m * h (-2 * ((e + 1 : ℕ) : ℤ) - m)
  have hG : ∀ m : ℤ, G m * (x - m * u) = -(x - (m + e) * u) * G (m - 1) := fun m => by
    simp only [G]
    rw [hg m, show -2 * ((e + 1 : ℕ) : ℤ) - m = -2 * ((e + 1 : ℕ) : ℤ) - (m - 1) - 1 by ring, hh]
    push_cast
    ring
  have hR : ∀ m : ℤ, R m * (x - m * u) = -(x - (m + e) * u) * R (m - 1) := fun m => by
    simp only [R, discProduct, Nat.add_sub_cancel]
    have h1 : (∏ i ∈ Finset.range e, (x - m * u + ((i + 1 : ℕ) : K) * -u)) * (x - m * u) =
        (x - (m + e) * u) *
          ∏ i ∈ Finset.range e, (x - ((m - 1 : ℤ) : K) * u + ((i + 1 : ℕ) : K) * -u) := by
      have hs := Finset.prod_range_succ' (fun i => x - m * u - (i : K) * u) e
      rw [Finset.prod_range_succ] at hs
      convert hs.symm using 1
      · rw [Nat.cast_zero, zero_mul, sub_zero]
        congr 1
        exact Finset.prod_congr rfl fun i _ => by ring
      · rw [mul_comm]
        congr 1
        · exact Finset.prod_congr rfl fun i _ => by push_cast; ring
        · ring
    rw [show m - 1 + 1 = m by ring, zpow_add₀ (by norm_num), zpow_one]
    linear_combination (-((-1 : K) ^ m) * ∏ i ∈ Finset.range e, (x + ((i + 1 : ℕ) : K) * u)) * h1
  have hbase : ∀ k : ℕ, h (-(k : ℤ) - 1) = ∏ j ∈ Finset.range k,
      (-x - ((e + 1 : ℕ) : K) * u + ((j + 1 : ℕ) : K) * u) := fun k => by
    induction k with
    | zero => simpa using hh1
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih,
        show -((k + 1 : ℕ) : ℤ) - 1 = (-(k : ℤ) - 1) - 1 by push_cast; ring, hh]
      push_cast
      ring
  have h0 : G (-1) = R (-1) := by
    simp only [G, R, hg1, one_mul, discProduct, Nat.add_sub_cancel]
    rw [show -2 * ((e + 1 : ℕ) : ℤ) - -1 = -((e + e : ℕ) : ℤ) - 1 by push_cast; ring, hbase,
      Finset.prod_range_add, ← Finset.prod_range_reflect (n := e)]
    calc _ = (∏ i ∈ Finset.range e, -(x + ((i + 1 : ℕ) : K) * u)) *
          ∏ i ∈ Finset.range e, -(x + u + ((i + 1 : ℕ) : K) * -u) := by
            refine congrArg₂ _ (Finset.prod_congr rfl fun i hi => ?_)
              (Finset.prod_congr rfl fun i _ => by push_cast; ring)
            rw [Finset.mem_range] at hi
            rw [show e - 1 - i + 1 = e - i by omega, Nat.cast_sub hi.le]
            push_cast
            ring
      _ = _ := by
            rw [show ((-1 : ℤ) + 1) = 0 by ring, zpow_zero, one_mul, ← Finset.prod_mul_distrib,
              ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ => by push_cast; ring
  have hnz : ∀ (a : ℤ), x - (a : K) * u ≠ 0 := fun a => by
    simpa [sub_eq_add_neg] using hne (-a)
  change G n = R n
  induction n using Int.induction_on with
  | zero =>
    refine mul_right_cancel₀ (hnz 0) ?_
    rw [hG, hR, show (0 : ℤ) - 1 = -1 by ring, h0]
  | succ k ih =>
    refine mul_right_cancel₀ (hnz (k + 1)) ?_
    rw [hG, hR, add_sub_cancel_right, ih]
  | pred k ih =>
    have hc : x - (((-(k : ℤ) : ℤ) : K) + e) * u ≠ 0 := by
      simpa [sub_eq_add_neg, add_mul] using hnz (-(k : ℤ) + e)
    refine mul_left_cancel₀ (neg_ne_zero.2 hc) ?_
    rw [← hG, ← hR, ih]

end TopologicalVertex
