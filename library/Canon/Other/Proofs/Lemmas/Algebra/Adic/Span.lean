import Canon.Other.Proofs.Algebra.AdicSum
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Ring.GeomSum

/-!
# Adic sums from submodules

For submodules `P m` of a module and a parameter `t` the sums `∑ t ^ m • p m` with `p m` in `P m`
form a submodule. It contains sums of elements of this shape whose exponents are shifted, is
respected by linear maps, and inherits products and inverses of elements that are `1` modulo `t`
from the submodules.

## Main definitions

* `Canon.gradedAdicSpan`: the submodule of these sums.
* `Canon.adicSpan`: the same when all the submodules are one.

## Main statements

* `Canon.mem_gradedAdicSpan_of_hasAdicSum`: sums with exponents having finite fibres.
* `Canon.map_mem_gradedAdicSpan`: linear maps.
* `Canon.mul_mem_gradedAdicSpan`, `Canon.mem_gradedAdicSpan_of_mul_eq_one`: products and inverses.
-/

open Finset

namespace Canon

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {t : R}

/-- A family of multiples of the powers of `t` has the sum `x` as soon as `x` agrees with its
initial partial sums modulo these powers. -/
theorem hasAdicSum_pow_smul {g : ℕ → M} {x : M}
    (h : ∀ n, ∃ y, x - ∑ m ∈ range n, t ^ m • g m = t ^ n • y) :
    HasAdicSum t (fun m ↦ t ^ m • g m) x := fun n ↦ by
  classical
  refine ⟨range n, fun s hs ↦ ?_⟩
  obtain ⟨y, hy⟩ := h n
  refine ⟨y - ∑ m ∈ s \ range n, t ^ (m - n) • g m, ?_⟩
  rw [← sum_sdiff hs, smul_sub, ← hy, smul_sum]
  have : ∀ m ∈ s \ range n, t ^ n • t ^ (m - n) • g m = t ^ m • g m := fun m hm ↦ by
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (not_lt.1 fun hlt ↦
      (mem_sdiff.1 hm).2 (mem_range.2 hlt))]
  rw [sum_congr rfl this]
  abel

/-- The initial partial sums of such a family agree with its sum modulo the powers of `t`. -/
theorem HasAdicSum.exists_sub_sum_range {g : ℕ → M} {x : M}
    (h : HasAdicSum t (fun m ↦ t ^ m • g m) x) (n : ℕ) :
    ∃ y, x - ∑ m ∈ range n, t ^ m • g m = t ^ n • y := by
  classical
  obtain ⟨s, hs⟩ := h n
  obtain ⟨y, hy⟩ := hs (range n ∪ (s \ range n)) (by simp)
  refine ⟨y + ∑ m ∈ s \ range n, t ^ (m - n) • g m, ?_⟩
  rw [sum_union disjoint_sdiff] at hy
  have : ∀ m ∈ s \ range n, t ^ n • t ^ (m - n) • g m = t ^ m • g m := fun m hm ↦ by
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (not_lt.1 fun hlt ↦
      (mem_sdiff.1 hm).2 (mem_range.2 hlt))]
  rw [smul_add, smul_sum, sum_congr rfl this, ← hy]
  abel

variable (t) in
/-- The sums `∑ t ^ m • p m` with `p m` in the submodule `P m`. -/
def gradedAdicSpan (P : ℕ → Submodule R M) : Submodule R M where
  carrier := {x | ∃ g : ℕ → M, (∀ m, g m ∈ P m) ∧ HasAdicSum t (fun m ↦ t ^ m • g m) x}
  add_mem' := by
    rintro x y ⟨g, hg, hx⟩ ⟨g', hg', hy⟩
    exact ⟨g + g', fun m ↦ (P m).add_mem (hg m) (hg' m),
      by simpa [Pi.add_def, smul_add] using hx.add hy⟩
  zero_mem' := ⟨0, fun m ↦ (P m).zero_mem,
    by simpa [Pi.zero_def] using HasAdicSum.zero (ι := ℕ)⟩
  smul_mem' := by
    rintro r x ⟨g, hg, hx⟩
    exact ⟨r • g, fun m ↦ (P m).smul_mem r (hg m),
      by simpa [Pi.smul_def, smul_comm r] using hx.smul r⟩

variable (t) in
/-- The sums `∑ t ^ m • p m` with every `p m` in the submodule `P`. -/
abbrev adicSpan (P : Submodule R M) : Submodule R M := gradedAdicSpan t fun _ ↦ P

variable {P Q : ℕ → Submodule R M}

/-- An element of the `l`-th submodule times `t ^ l` is a sum. -/
theorem pow_smul_mem_gradedAdicSpan {l : ℕ} {x : M} (hx : x ∈ P l) :
    t ^ l • x ∈ gradedAdicSpan t P := by
  classical
  refine ⟨Pi.single l x, fun m ↦ ?_, hasAdicSum_pow_smul fun n ↦ ?_⟩
  · rcases eq_or_ne m l with rfl | hm
    · simpa using hx
    · simp [Pi.single_eq_of_ne hm]
  · by_cases hl : l < n
    · exact ⟨0, by rw [smul_zero, sub_eq_zero, sum_eq_single l (fun m _ hm ↦ by
        simp [Pi.single_eq_of_ne hm]) fun h ↦ absurd (mem_range.2 hl) h, Pi.single_eq_same]⟩
    · refine ⟨t ^ (l - n) • x, ?_⟩
      rw [sum_eq_zero fun m hm ↦ by
        rw [Pi.single_eq_of_ne (by have := mem_range.1 hm; omega), smul_zero], sub_zero,
        smul_smul, ← pow_add, Nat.add_sub_cancel' (not_lt.1 hl)]

/-- The first submodule lies in the sums. -/
theorem mem_gradedAdicSpan_of_mem {x : M} (hx : x ∈ P 0) : x ∈ gradedAdicSpan t P := by
  simpa using pow_smul_mem_gradedAdicSpan (t := t) hx

/-- A submodule lies in its sums. -/
theorem le_adicSpan {P : Submodule R M} : P ≤ adicSpan t P :=
  fun _ hx ↦ mem_gradedAdicSpan_of_mem hx

/-- A sum `∑ t ^ m • x m` of sums shifted by `m` is a sum. -/
theorem mem_gradedAdicSpan_of_hasAdicSum_pow {x : ℕ → M}
    (hx : ∀ m, x m ∈ gradedAdicSpan t fun j ↦ P (m + j)) {z : M}
    (hz : HasAdicSum t (fun m ↦ t ^ m • x m) z) : z ∈ gradedAdicSpan t P := by
  choose g hg hsum using hx
  refine ⟨fun p ↦ ∑ m ∈ range (p + 1), g m (p - m), fun p ↦ (P p).sum_mem fun m hm ↦ by
    simpa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hm))] using hg m (p - m),
    hasAdicSum_pow_smul fun n ↦ ?_⟩
  obtain ⟨y, hy⟩ := hz.exists_sub_sum_range n
  choose v hv using fun m ↦ (hsum m).exists_sub_sum_range (n - m)
  refine ⟨y + ∑ m ∈ range n, v m, ?_⟩
  have e : ∑ m ∈ range n, t ^ n • v m =
      ∑ m ∈ range n, t ^ m • (x m - ∑ j ∈ range (n - m), t ^ j • g m j) := by
    refine sum_congr rfl fun m hm ↦ ?_
    rw [hv, smul_smul, ← pow_add, Nat.add_sub_cancel' (mem_range.1 hm).le]
  have d : ∑ p ∈ range n, t ^ p • ∑ m ∈ range (p + 1), g m (p - m) =
      ∑ m ∈ range n, ∑ j ∈ range (n - m), t ^ m • t ^ j • g m j := by
    rw [← sum_range_diag_flip n fun m j ↦ t ^ m • t ^ j • g m j]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [smul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hm))]
  rw [smul_add, smul_sum, e, ← hy, d]
  simp only [smul_sub, sum_sub_distrib, smul_sum]
  abel

/-- A sum of multiples `t ^ e i • g i` of sums shifted by `e i`, the exponents having finite
fibres, is a sum. -/
theorem mem_gradedAdicSpan_of_hasAdicSum {e : ι → ℕ} (he : ∀ n, {i | e i < n}.Finite) {g : ι → M}
    (hg : ∀ i, g i ∈ gradedAdicSpan t fun j ↦ P (e i + j)) {x : M}
    (hx : HasAdicSum t (fun i ↦ t ^ e i • g i) x) : x ∈ gradedAdicSpan t P := by
  classical
  have hfin : ∀ m, {i | e i = m}.Finite := fun m ↦
    (he (m + 1)).subset fun i (hi : e i = m) ↦ show e i < m + 1 by omega
  refine mem_gradedAdicSpan_of_hasAdicSum_pow (x := fun m ↦ ∑ i ∈ (hfin m).toFinset, g i)
    (fun m ↦ Submodule.sum_mem _ fun i hi ↦ (show e i = m by simpa using hi) ▸ hg i)
    (hasAdicSum_pow_smul fun n ↦ ?_)
  obtain ⟨s, hs⟩ := hx n
  obtain ⟨y, hy⟩ := hs (s ∪ (he n).toFinset) subset_union_left
  refine ⟨y + ∑ i ∈ s \ (he n).toFinset, t ^ (e i - n) • g i, ?_⟩
  have d : ∑ m ∈ range n, t ^ m • ∑ i ∈ (hfin m).toFinset, g i =
      ∑ i ∈ (he n).toFinset, t ^ e i • g i := by
    rw [← sum_fiberwise_of_maps_to (g := e) (t := range n)
      fun i hi ↦ mem_range.2 (show e i < n by simpa using hi)]
    refine sum_congr rfl fun m hm ↦ ?_
    have : (hfin m).toFinset = (he n).toFinset.filter fun i ↦ e i = m := by
      ext i
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_filter]
      exact ⟨fun h ↦ ⟨h ▸ mem_range.1 hm, h⟩, fun h ↦ h.2⟩
    rw [← this, smul_sum]
    exact sum_congr rfl fun i hi ↦ by
      rw [show e i = m by simpa using hi]
  have r : ∀ i ∈ s \ (he n).toFinset, t ^ n • t ^ (e i - n) • g i = t ^ e i • g i := fun i hi ↦ by
    rw [smul_smul, ← pow_add, Nat.add_sub_cancel']
    simpa using (mem_sdiff.1 hi).2
  rw [d, smul_add, smul_sum, sum_congr rfl r, ← hy]
  rw [show s ∪ (he n).toFinset = (s \ (he n).toFinset) ∪ (he n).toFinset by simp,
    sum_union disjoint_sdiff.symm]
  abel

/-- A linear map that takes the `m`-th submodule into the sums shifted by `m` takes sums to
sums. -/
theorem map_mem_gradedAdicSpan {Q : ℕ → Submodule R N} (L : M →ₗ[R] N)
    (hL : ∀ m, ∀ p ∈ P m, L p ∈ gradedAdicSpan t fun j ↦ Q (m + j))
    {x : M} (hx : x ∈ gradedAdicSpan t P) : L x ∈ gradedAdicSpan t Q := by
  obtain ⟨g, hg, hsum⟩ := hx
  refine mem_gradedAdicSpan_of_hasAdicSum_pow (fun m ↦ hL m _ (hg m))
    (hasAdicSum_pow_smul fun n ↦ ?_)
  obtain ⟨y, hy⟩ := hsum.exists_sub_sum_range n
  refine ⟨L y, ?_⟩
  rw [← map_smul, ← hy, map_sub, map_sum]
  simp only [map_smul]

section Algebra

variable {A : Type*} [Ring A] [Algebra R A] {P Q S : ℕ → Submodule R A}

/-- Products of sums are sums of products. -/
theorem mul_mem_gradedAdicSpan
    (h : ∀ i j, ∀ p ∈ P i, ∀ q ∈ Q j, p * q ∈ gradedAdicSpan t fun l ↦ S (i + j + l))
    {x y : A} (hx : x ∈ gradedAdicSpan t P) (hy : y ∈ gradedAdicSpan t Q) :
    x * y ∈ gradedAdicSpan t S :=
  map_mem_gradedAdicSpan (LinearMap.mulRight R y) (fun i p hp ↦
    map_mem_gradedAdicSpan (LinearMap.mulLeft R p) (fun j q hq ↦ by
      simpa [add_assoc] using h i j p hp q hq) hy) hx

/-- The powers of a sum shifted by one are shifted by their exponent, if `1` is in the first
submodule and the submodules multiply by adding their indices. -/
theorem pow_mem_gradedAdicSpan (h1 : (1 : A) ∈ P 0)
    (h : ∀ i j, ∀ p ∈ P i, ∀ q ∈ P j, p * q ∈ P (i + j)) {x : A}
    (hx : x ∈ gradedAdicSpan t fun j ↦ P (1 + j)) :
    ∀ m : ℕ, x ^ m ∈ gradedAdicSpan t fun j ↦ P (m + j)
  | 0 => by simpa using mem_gradedAdicSpan_of_mem h1
  | m + 1 => by
    rw [pow_succ]
    refine mul_mem_gradedAdicSpan (fun i j p hp q hq ↦ mem_gradedAdicSpan_of_mem ?_)
      (pow_mem_gradedAdicSpan h1 h hx m) hx
    convert h _ _ p hp q hq using 2
    omega

/-- A left inverse of `1 - t • y` is a sum when `y` is one shifted by one, under the same
conditions on the submodules. -/
theorem mem_gradedAdicSpan_of_mul_eq_one (h1 : (1 : A) ∈ P 0)
    (h : ∀ i j, ∀ p ∈ P i, ∀ q ∈ P j, p * q ∈ P (i + j))
    {x y : A} (hy : y ∈ gradedAdicSpan t fun j ↦ P (1 + j)) (hxy : x * (1 - t • y) = 1) :
    x ∈ gradedAdicSpan t P := by
  refine mem_gradedAdicSpan_of_hasAdicSum_pow (pow_mem_gradedAdicSpan h1 h hy)
    (hasAdicSum_pow_smul fun n ↦ ⟨x * y ^ n, ?_⟩)
  have hpow : ∀ m, (t • y) ^ m = t ^ m • y ^ m := smul_pow t y
  have e : x * ((1 - t • y) * ∑ m ∈ range n, (t • y) ^ m) = x * (1 - (t • y) ^ n) := by
    rw [mul_neg_geom_sum]
  simp only [hpow] at e
  rw [← mul_assoc, hxy, one_mul, mul_sub, mul_one, mul_smul_comm] at e
  rw [e]
  abel

end Algebra

end Canon
