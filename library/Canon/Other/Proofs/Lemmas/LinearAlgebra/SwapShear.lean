import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic

/-!
# Vectors indexed by integer pairs with a swap and a shear

A family `F m l` of vectors in which an invertible matrix exchanges `(m, -l)` with `(l, m)` and a
diagonal matrix takes `(m, l)` to `(m, l + m)` is determined, by Euclid's algorithm, by its values
at `l = 0`: it has values in every subfield containing those values and the two matrices.
-/

open Matrix

namespace Canon

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k]

/-- If an invertible matrix with entries in a subfield carries a vector to one with entries in
the subfield, the vector has entries there. -/
theorem mem_subfield_of_vecMul_mem (K : Subfield k) {S : Matrix I I k} (hS : IsUnit S)
    (hSK : ∀ i j, S i j ∈ K) {v : I → k} (hv : ∀ j, ∑ i, v i * S i j ∈ K) (i : I) : v i ∈ K := by
  let S₀ : Matrix I I K := Matrix.of fun i j => ⟨S i j, hSK i j⟩
  have hmap : S₀.map K.subtype = S := rfl
  have hdet : K.subtype S₀.det = S.det := by rw [RingHom.map_det]; rfl
  have h0 : IsUnit S₀.det := by
    refine isUnit_iff_ne_zero.2 fun h => ?_
    have := (isUnit_iff_isUnit_det S).1 hS
    rw [← hdet, h, map_zero] at this
    exact not_isUnit_zero this
  have h1 : S * S₀⁻¹.map K.subtype = 1 := by
    rw [← hmap, ← Matrix.map_mul, mul_nonsing_inv _ h0, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : v = (v ᵥ* S) ᵥ* S₀⁻¹.map K.subtype := by
    rw [vecMul_vecMul, h1, vecMul_one]
  rw [h2]
  exact sum_mem fun j _ => mul_mem (hv j) (S₀⁻¹ j i).2

/-- Euclid's algorithm for the swap and the shear: all values lie in a subfield that contains
the values at `(m, 0)`, the entries of the two matrices and the factor of the swap. -/
theorem mem_subfield_of_swap_shear (K : Subfield k) {S : Matrix I I k} (hS : IsUnit S)
    (hSK : ∀ i j, S i j ∈ K) {c : k} (hc : c ∈ K) (hc0 : c ≠ 0) (d : I ≃ I) {θ : I → k}
    (hθ : ∀ i, θ i ∈ K) (hθ0 : ∀ i, θ i ≠ 0) (F : ℕ → ℤ → I → k)
    (hswap : ∀ (m l : ℕ) (j : I), ∑ i, F m (-l) i * S i j = c * F l m (d j))
    (hshear : ∀ (m : ℕ) (l : ℤ) (i : I), 0 < m → F m (l + m) i = θ i * F m l i)
    (h0 : ∀ m i, F m 0 i ∈ K) (m : ℕ) (l : ℤ) (i : I) : F m l i ∈ K := by
  induction m using Nat.strong_induction_on generalizing l i with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨j, rfl | rfl⟩ := l.eq_nat_or_neg
      · have h := hswap j 0 (d.symm i)
        simp only [Nat.cast_zero, neg_zero, Equiv.apply_symm_apply] at h
        rw [← inv_mul_cancel_left₀ hc0 (F 0 (j : ℤ) i), ← h]
        exact mul_mem (inv_mem hc) (sum_mem fun i' _ => mul_mem (h0 j i') (hSK _ _))
      · refine mem_subfield_of_vecMul_mem K hS hSK (v := F 0 (-j : ℤ)) (fun i' => ?_) i
        rw [hswap 0 j i']
        simpa using mul_mem hc (h0 j (d i'))
    · have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
      -- the window `-m < l ≤ 0` is reached by the swap from a smaller first index
      have hwin : ∀ r : ℕ, r < m → ∀ i, F m (-r : ℤ) i ∈ K := fun r hr i =>
        mem_subfield_of_vecMul_mem K hS hSK (v := F m (-r : ℤ))
          (fun j => by rw [hswap m r j]; exact mul_mem hc (ih r hr m (d j))) i
      obtain ⟨q, r, hr, rfl⟩ : ∃ (q : ℤ) (r : ℕ), r < m ∧ l = -r + q * m := by
        refine ⟨-((-l) / m), ((-l) % m).toNat, ?_, ?_⟩
        · have := Int.emod_lt_of_pos (-l) (Nat.cast_pos.2 hm)
          have := Int.emod_nonneg (-l) hm'
          omega
        · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm'), Int.emod_def, neg_mul, mul_comm]
          ring
      induction q using Int.induction_on with
      | zero => simpa using hwin r hr i
      | succ q hq =>
        rw [show (-r : ℤ) + (q + 1) * m = (-r + q * m) + m by ring, hshear m _ i hm]
        exact mul_mem (hθ i) hq
      | pred q hq =>
        have h := hshear m (-r + (-q - 1) * m) i hm
        rw [show (-r : ℤ) + (-q - 1) * m + m = -r + -q * m by ring] at h
        rw [← inv_mul_cancel_left₀ (hθ0 i) (F m _ i), ← h]
        exact mul_mem (inv_mem (hθ i)) hq

/-- If the swap matrix times its dual in one index is the square of the factor, conjugation sends
the value at `(0, j)` to that at `(0, -j)` as soon as the values at `(j, 0)` are real and
conjugation dualises the columns of the matrix and fixes the factor. -/
theorem conj_swap_zero {S : Matrix I I ℂ} (hS : IsUnit S) {c : ℂ} (hc : c ≠ 0)
    (hcr : (starRingEnd ℂ) c = c) (d : I ≃ I) (hd : Function.Involutive d)
    (hSc : ∀ i j, (starRingEnd ℂ) (S i j) = S i (d j))
    (hSS : ∀ i j, ∑ y, S i (d y) * S y j = if i = j then c ^ 2 else 0) (F : ℕ → ℤ → I → ℂ)
    (hswap : ∀ (m l : ℕ) (j : I), ∑ i, F m (-l) i * S i j = c * F l m (d j))
    (h0 : ∀ m i, (starRingEnd ℂ) (F m 0 i) = F m 0 i) (j : ℕ) (i : I) :
    (starRingEnd ℂ) (F 0 j i) = F 0 (-j : ℤ) i := by
  have e₁ : ∀ y, c * F 0 (j : ℤ) y = ∑ i, F j 0 i * S i (d y) := fun y => by
    simpa [hd y] using (hswap j 0 (d y)).symm
  have e₂ : ∀ y, ∑ i, F 0 (j : ℤ) i * S i y = c * F j 0 y := fun y => by
    refine mul_left_cancel₀ hc ?_
    simp_rw [Finset.mul_sum, ← mul_assoc, e₁, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hSS]
    ring
  suffices h : (fun i => (starRingEnd ℂ) (F 0 j i)) = F 0 (-j : ℤ) from congrFun h i
  refine (Matrix.vecMul_injective_iff_isUnit.2 hS) (funext fun y => ?_)
  change ∑ i, _ * S i y = ∑ i, _ * S i y
  rw [hswap 0 j y, Nat.cast_zero]
  have h := congrArg (starRingEnd ℂ) (e₂ (d y))
  simpa [map_sum, hSc, hd y, hcr, h0] using h

end Canon
