/-
Elements with one exact pole from elements with prescribed principal parts.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.VectorFields

/-!
# Kernels with one pole

Let linear forms `c b j` read the coefficient of degree `j` at two branches.  From elements which
up to degree `1` are `ξ ^ (-k)` at one branch and zero at the other, and jets of degrees `0` and
`1`, one gets elements with the leading terms of `ξ ^ (1 - N)` times a power series, with geometric
growth.  Times the inverse series, these are exactly `ξ ^ (1 - N)` up to degree `1`.

## Main results

* `FarTopology.ConformalBlocks.exists_kernels_mul`: elements for a power series.
* `LaurentSeries.coeff_mul_eq_ite_of_inverse`: times the inverse series they are exact.
-/

noncomputable section

open Finset

namespace LaurentSeries

/-- If `f` agrees up to degree `1` with `ξ ^ (1 - N)` times the inverse of the power series `v`,
then `f v` is `ξ ^ (1 - N)` up to degree `1`. -/
theorem coeff_mul_eq_ite_of_inverse {f v w : LaurentSeries ℂ} {N : ℤ} {a : ℂ}
    (hv : ∀ j < 0, v.coeff j = 0) (hvw : w * v = 1)
    (hf : ∀ j ≤ 1, f.coeff j = a * w.coeff (j - 1 + N)) {j : ℤ} (hj : j ≤ 1) :
    (f * v).coeff j = if j = 1 - N then a else 0 := by
  have hsingle : ∀ i, (HahnSeries.single (1 - N) a * w).coeff i = a * w.coeff (i - 1 + N) :=
    fun i => by rw [HahnSeries.coeff_single_mul, show i - (1 - N) = i - 1 + N by ring]
  have h := coeff_mul_eq_zero_of_lt (f := f - HahnSeries.single (1 - N) a * w) (h := v) (a := 2)
    (fun i hi => by rw [HahnSeries.coeff_sub, hsingle, hf i (by omega), sub_self]) hv
    (n := j) (by omega)
  rw [sub_mul, HahnSeries.coeff_sub, mul_assoc, hvw, mul_one, HahnSeries.coeff_single, sub_eq_zero]
    at h
  rw [h]
  split_ifs <;> rfl

end LaurentSeries

namespace FarTopology.ConformalBlocks

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **Kernels for a power series.**  From elements `g b k`, which up to degree `1` are `ξ ^ (-k)`
at the branch `b` and zero at the other, and the jets `F b 0`, `F b 1` of degrees `0` and `1`,
elements `E b N` which up to degree `1` are `ξ ^ (1 - N)` times the series `w b` at `b` and zero
at the other; linear forms bounded geometrically on `g` and on `F` are so on them. -/
theorem exists_kernels_mul (c : Bool → ℤ → W →ₗ[ℂ] ℂ) (g F : Bool → ℕ → W)
    (w : Bool → LaurentSeries ℂ)
    (hg : ∀ b' b (k : ℕ), 1 ≤ k → ∀ j : ℤ, j ≤ 1 →
      c b' j (g b k) = if b' = b ∧ j = -(k : ℤ) then 1 else 0)
    (hF : ∀ b' b (d : ℕ), d ≤ 1 → ∀ j : ℤ, j ≤ 1 →
      c b' j (F b d) = if b' = b ∧ j = (d : ℤ) then 1 else 0)
    (hw : ∀ b, ∀ j : ℤ, j < 0 → (w b).coeff j = 0) {U R : ℝ} (hR : 1 ≤ R)
    (hwb : ∀ b (i : ℕ), ‖(w b).coeff (i : ℤ)‖ ≤ U * R ^ i) :
    ∃ E : Bool → ℕ → W,
      (∀ b' b (N : ℕ), ∀ j : ℤ, j ≤ 1 →
        c b' j (E b N) = (if b' = b then 1 else 0) * (w b).coeff (j - 1 + N)) ∧
      ∀ (L : W →ₗ[ℂ] ℂ) (A : ℝ), (∀ b (k : ℕ), 1 ≤ k → ‖L (g b k)‖ ≤ A * R ^ k) →
        (∀ b (d : ℕ), d ≤ 1 → ‖L (F b d)‖ ≤ A) →
        ∀ b N, ‖L (E b N)‖ ≤ A * U * (2 * R) ^ N := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  let e : Bool → ℕ → W := fun b k => if k ≤ 1 then F b (1 - k) else g b (k - 1)
  have he : ∀ b' b (k : ℕ), ∀ j : ℤ, j ≤ 1 →
      c b' j (e b k) = if b' = b ∧ j = 1 - (k : ℤ) then 1 else 0 := fun b' b k j hj => by
    dsimp only [e]
    by_cases hk : k ≤ 1
    · rw [if_pos hk, hF b' b _ (by omega) j hj, Nat.cast_sub hk, Nat.cast_one]
    · rw [if_neg hk, hg b' b _ (by omega) j hj, Nat.cast_sub (by omega : 1 ≤ k), neg_sub,
        Nat.cast_one]
  refine ⟨fun b N => ∑ i ∈ range (N + 1), (w b).coeff (i : ℤ) • e b (N - i),
    fun b' b N j hj => ?_, fun L A hLg hLF b N => ?_⟩
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rcases lt_or_ge (j - 1 + N) 0 with hlt | hge
    · rw [hw b _ hlt, mul_zero, Finset.sum_eq_zero fun i hi => by
        rw [he b' b _ j hj, if_neg fun h => by
          have := mem_range.1 hi
          omega, mul_zero]]
    · obtain ⟨i, hi⟩ : ∃ i : ℕ, j - 1 + N = (i : ℤ) := ⟨_, (Int.toNat_of_nonneg hge).symm⟩
      rw [hi, Finset.sum_eq_single i (fun i' hi' hne => by
          rw [he b' b _ j hj, if_neg fun h => hne (by
            have := mem_range.1 hi'
            omega), mul_zero])
        (fun h => absurd (mem_range.2 (by omega)) h), he b' b _ j hj, mul_comm]
      congr 1
      exact if_congr (and_iff_left (by omega)) rfl rfl
  · have hA : 0 ≤ A := (norm_nonneg _).trans (hLF b 0 zero_le_one)
    have hU : 0 ≤ U := by simpa using (norm_nonneg _).trans (hwb b 0)
    have hL : ∀ k, ‖L (e b k)‖ ≤ A * R ^ k := fun k => by
      dsimp only [e]
      by_cases hk : k ≤ 1
      · rw [if_pos hk]
        exact (hLF b _ (by omega)).trans (le_mul_of_one_le_right hA (one_le_pow₀ hR))
      · rw [if_neg hk]
        exact (hLg b _ (by omega)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.sub_le k 1)) hA)
    rw [map_sum]
    refine (norm_sum_le_of_le (range (N + 1)) (n := fun _ => A * U * R ^ N) fun i hi => ?_).trans ?_
    · rw [map_smul, norm_smul]
      refine (mul_le_mul (hwb b i) (hL (N - i)) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [← pow_mul_pow_sub R (Nat.lt_succ_iff.1 (mem_range.1 hi))]
      ring
    · rw [sum_const, card_range, nsmul_eq_mul, mul_pow, mul_left_comm]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR0 N))
        (mul_nonneg hA hU)
      exact_mod_cast Nat.lt_two_pow_self

end FarTopology.ConformalBlocks

end
