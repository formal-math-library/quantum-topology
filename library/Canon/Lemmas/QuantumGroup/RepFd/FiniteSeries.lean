/-
Finite sums of sequences in a ring that vanish from some index on.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel

/-!
# Sums of sequences that vanish from some index on

The quasi-R-matrix of a quantum group is an infinite sum of homogeneous parts; on a module of
finite dimension all but finitely many parts act by zero, and the sum is a `finsum`.  This file
collects the manipulations of such sums in a ring `T`, for sequences `θ : ℕ → T` with `θ m = 0`
for `m ≥ N`.

## Main results

* `QuantumGroup.finsum_eq_sum_range`: the sum is the sum over `m < N`.
* `QuantumGroup.add_mul_finsum_eq_finsum_mul_add`: telescoping.  If
  `a θ (m + 1) - θ (m + 1) a = θ m b - c θ m` for all `m` and `a` commutes with `θ 0`, then
  `(a + c) ∑ θ = (∑ θ) (a + b)`.
* `QuantumGroup.finsum_eq_finsum_mul_finsum`: the Cauchy product.
* `QuantumGroup.isUnit_finsum_of_mem_filtration`: if `θ 0 = 1` and `θ m` lies in the `m`-th term
  of a decreasing multiplicative filtration that reaches zero, then the sum is invertible.
* `QuantumGroup.map_ringInverse`: ring isomorphisms, and ring maps at units, commute with
  `Ring.inverse`.
-/

namespace QuantumGroup

section sums

variable {M : Type*} [AddCommMonoid M]

/-- The sum of a sequence that vanishes from the index `N` on is the sum of its first `N`
terms. -/
theorem finsum_eq_sum_range {θ : ℕ → M} {N : ℕ} (h : ∀ m, N ≤ m → θ m = 0) :
    ∑ᶠ m, θ m = ∑ m ∈ Finset.range N, θ m :=
  finsum_eq_sum_of_support_subset _ fun m hm => by
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hN
    exact hm (h m (not_lt.mp hN))

/-- An additive map commutes with the sum of a sequence that vanishes from some index on. -/
theorem map_finsum_of_eventually_zero {M' F : Type*} [AddCommMonoid M'] [FunLike F M M']
    [AddMonoidHomClass F M M'] (φ : F) {θ : ℕ → M} {N : ℕ} (h : ∀ m, N ≤ m → θ m = 0) :
    φ (∑ᶠ m, θ m) = ∑ᶠ m, φ (θ m) := by
  rw [finsum_eq_sum_range h, finsum_eq_sum_range (N := N) fun m hm => by rw [h m hm, map_zero],
    map_sum]

end sums

section ring

variable {T : Type*} [Ring T]

/-- **Telescoping.**  Let `θ` be a sequence that vanishes from some index on.  If `a` commutes
with `θ 0` and `a θ (m + 1) - θ (m + 1) a = θ m b - c θ m` for all `m`, then
`(a + c) ∑ θ = (∑ θ) (a + b)`. -/
theorem add_mul_finsum_eq_finsum_mul_add {θ : ℕ → T} {a b c : T} {N : ℕ}
    (hN : ∀ m, N ≤ m → θ m = 0) (h0 : a * θ 0 = θ 0 * a)
    (h : ∀ m, a * θ (m + 1) - θ (m + 1) * a = θ m * b - c * θ m) :
    (a + c) * ∑ᶠ m, θ m = (∑ᶠ m, θ m) * (a + b) := by
  have hN' : ∀ m, N + 1 ≤ m → θ m = 0 := fun m hm => hN m (by omega)
  rw [finsum_eq_sum_range hN', ← sub_eq_zero, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  have h1 : ∀ m, (a + c) * θ m - θ m * (a + b) =
      (a * θ m - θ m * a) - (θ m * b - c * θ m) := fun m => by
    rw [add_mul, mul_add]
    abel
  rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_sub_distrib, Finset.sum_range_succ',
    Finset.sum_range_succ (fun m => θ m * b - c * θ m), Finset.sum_congr rfl fun m _ => h m,
    h0, sub_self, add_zero, hN N le_rfl, zero_mul, mul_zero, sub_self, add_zero, sub_self]

/-- **The Cauchy product.**  Let `a`, `b` be sequences that vanish from some index on.  If
`c m = ∑_{p + r = m} a p * b r` for all `m`, then `∑ c = (∑ a) (∑ b)`. -/
theorem finsum_eq_finsum_mul_finsum {a b c : ℕ → T} {N : ℕ} (ha : ∀ m, N ≤ m → a m = 0)
    (hb : ∀ m, N ≤ m → b m = 0)
    (hc : ∀ m, c m = ∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2) :
    ∑ᶠ m, c m = (∑ᶠ m, a m) * ∑ᶠ m, b m := by
  have hc0 : ∀ m, 2 * N ≤ m → c m = 0 := by
    intro m hm
    rw [hc]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases le_or_gt N p.1 with h | h
    · rw [ha _ h, zero_mul]
    · rw [hb _ (by omega), mul_zero]
  have ha' : ∀ m, 2 * N ≤ m → a m = 0 := fun m hm => ha m (by omega)
  rw [finsum_eq_sum_range hc0, finsum_eq_sum_range ha', finsum_eq_sum_range hb,
    Finset.sum_congr rfl fun m _ => hc m,
    Finset.sum_congr rfl fun m _ =>
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p => a p.1 * b p.2) m,
    Finset.sum_range_diag_flip (2 * N) fun p r => a p * b r, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum]
  rcases le_or_gt N m with h | h
  · rw [ha _ h, zero_mul, zero_mul]
  · rw [Finset.eventually_constant_sum (fun r hr => hb r hr) (by omega : N ≤ 2 * N - m)]

/-- Let `J` be a decreasing sequence of additive subgroups of a ring with `J i * J j ⊆ J (i + j)`
and `J N = 0`.  If `θ 0 = 1` and `θ m` lies in `J m` for all `m`, then the sum of the `θ m` is
invertible: it is `1` plus a nilpotent element. -/
theorem isUnit_finsum_of_mem_filtration {θ : ℕ → T} {J : ℕ → AddSubgroup T} {N : ℕ}
    (hJ : Antitone J) (hmul : ∀ i j, ∀ x ∈ J i, ∀ y ∈ J j, x * y ∈ J (i + j)) (hN : J N = ⊥)
    (h0 : θ 0 = 1) (hθ : ∀ m, θ m ∈ J m) : IsUnit (∑ᶠ m, θ m) := by
  have hvan : ∀ m, N + 1 ≤ m → θ m = 0 := fun m hm => by
    have h := hJ (by omega : N ≤ m) (hθ m)
    rwa [hN, AddSubgroup.mem_bot] at h
  rw [finsum_eq_sum_range hvan, Finset.sum_range_succ', h0, add_comm]
  refine IsNilpotent.isUnit_one_add ⟨N + 1, ?_⟩
  have hX : ∑ m ∈ Finset.range N, θ (m + 1) ∈ J 1 :=
    sum_mem fun m _ => hJ (by omega : 1 ≤ m + 1) (hθ (m + 1))
  have hpow : ∀ j : ℕ, (∑ m ∈ Finset.range N, θ (m + 1)) ^ (j + 1) ∈ J (j + 1) := by
    intro j
    induction j with
    | zero => rwa [zero_add, pow_one]
    | succ j ih =>
      rw [pow_succ]
      exact hmul _ _ _ ih _ hX
  have h := hJ (by omega : N ≤ N + 1) (hpow N)
  rwa [hN, AddSubgroup.mem_bot] at h

/-- A ring map sends the inverse of a unit to the inverse of its image, for `Ring.inverse`. -/
theorem map_ringInverse {T' F : Type*} [Ring T'] [FunLike F T T'] [RingHomClass F T T'] (φ : F)
    {x : T} (hx : IsUnit x) : φ (Ring.inverse x) = Ring.inverse (φ x) := by
  obtain ⟨u, rfl⟩ := hx
  have h : φ (u : T) = ((Units.map (φ : T →* T') u : T'ˣ) : T') := rfl
  rw [Ring.inverse_unit, h, Ring.inverse_unit]
  rfl

end ring

end QuantumGroup
