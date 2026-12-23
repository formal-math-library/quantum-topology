/-
The exponents of an alternating word in the orbit of a commutator.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.ReturnSlots.SlotWord
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.DoubledGaps

/-!
# Exponents in the orbit of a commutator

Let a word in turn in `x` and `y`, with no exponent zero, be in the orbit of the commutator of
`x ^ n` and `y`. Its exponents of `x` add to zero, so both signs occur; if some exponent of `y` is
no unit, all those of `x` are units, and `n` is not zero.

## Main results

* `Manifold3.SeifertIsotopy.unit_exponents_of_commutator`
-/

open List
open FreeGroup (of syllableProd IsTight)

namespace Manifold3.SeifertIsotopy

variable {N : ℕ} {n : ℤ} {z : ℕ → ℤ} {φ : MulAut (FreeGroup (Fin 2))}

/-- The exponents of `x` add to zero. -/
private theorem sum_eq_zero
    (h : IsConj ((range (2 * N)).map fun p => of (if Even p then 0 else 1 : Fin 2) ^ z p).prod
      (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹))) :
    ∑ i ∈ Finset.range N, z (2 * i) = 0 := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun l => Multiplicative.ofAdd (if l = 0 then (1 : ℤ) else 0)
  have h' := congrArg f hc
  have h0 : f (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹)) = 1 := by
    simp [map_mul, map_inv, mul_comm]
  rw [h0, map_mul, map_mul, map_inv, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul,
    prod_alternating] at h'
  have key : ∀ k, f ((range k).map fun i =>
      of (0 : Fin 2) ^ z (2 * i) * of (1 : Fin 2) ^ z (2 * i + 1)).prod =
        Multiplicative.ofAdd (∑ i ∈ Finset.range k, z (2 * i)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [range_succ, map_append, prod_append, map_mul, ih, Finset.sum_range_succ, ofAdd_add]
      simp [f, map_zpow, ← ofAdd_zsmul]
  rw [key] at h'
  exact Multiplicative.ofAdd.injective (h'.trans ofAdd_zero.symm)

/-- **The exponents of `x` are units** if some exponent of `y` is none, and the power of the
commutator is not trivial. -/
theorem unit_exponents_of_commutator (hN : 0 < N) (hx : ∀ i < N, z (2 * i) ≠ 0)
    (hy : ∀ i < N, z (2 * i + 1) ≠ 0) (hbig : ∃ i < N, (z (2 * i + 1)).natAbs ≠ 1)
    (h : IsConj ((range (2 * N)).map fun p => of (if Even p then 0 else 1 : Fin 2) ^ z p).prod
      (φ (of 0 ^ n * of 1 * (of 0 ^ n)⁻¹ * (of 1)⁻¹))) :
    n ≠ 0 ∧ ∀ i < N, z (2 * i) = 1 ∨ z (2 * i) = -1 := by
  have hunit : ∀ i < N, z (2 * i) = 1 ∨ z (2 * i) = -1 := by
    by_contra hbad
    push Not at hbad
    obtain ⟨j, hj, hj2⟩ := hbad
    obtain ⟨i₀, hi₀, hbig⟩ := hbig
    have hmem : 0 ∈ Finset.range N := Finset.mem_range.2 hN
    obtain ⟨i, hi, hpos⟩ : ∃ i ∈ Finset.range N, 0 < z (2 * i) :=
      Finset.exists_pos_of_sum_zero_of_exists_nonzero _ (sum_eq_zero h) ⟨0, hmem, hx 0 hN⟩
    obtain ⟨i', hi', hneg⟩ : ∃ i ∈ Finset.range N, 0 < -z (2 * i) :=
      Finset.exists_pos_of_sum_zero_of_exists_nonzero _ (by simp [sum_eq_zero h])
        ⟨0, hmem, by simpa using hx 0 hN⟩
    refine hbig (natAbs_eq_one_of_doubled φ (fun i => z (2 * i)) (fun i => z (2 * i + 1))
      (w := range N) (fun i hi => hx i (mem_range.1 hi)) (fun i hi => hy i (mem_range.1 hi))
      ⟨j, mem_range.2 hj, by have := hx j hj; omega⟩
      ⟨i, mem_range.2 (Finset.mem_range.1 hi), hpos⟩
      ⟨i', mem_range.2 (Finset.mem_range.1 hi'), by omega⟩
      (.inl ⟨n, ?_⟩) i₀ (mem_range.2 hi₀))
    rwa [← prod_alternating]
  refine ⟨?_, hunit⟩
  rintro rfl
  set s : List (Bool × ℤ) :=
    (range N).map fun i => (decide (z (2 * i) = 1), z (2 * i + 1)) with hs
  have htight : IsTight s := by
    intro q hq h0
    obtain ⟨i, hi, rfl⟩ := exists_of_mem_cyclicPairs_range _ hq
    exact absurd h0 (hy i hi)
  have he := FreeGroup.eq_nil_of_isConj_zpow (n := 0) htight (by
    rw [hs, syllableProd_alternating fun i hi => by rcases hunit i hi with e | e <;> simp [e]]
    simpa using h)
  simp [hs] at he
  omega

end Manifold3.SeifertIsotopy
