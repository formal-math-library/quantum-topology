/-
Coordinates of a torus with a given primitive vector first.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Reparam
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinates with a given vector first

A primitive vector of the lattice has a bounded partner, so a bounded linear map of the plane that
keeps the lattice carries `1` to the vector, and composed with it bounded coordinates of a torus
stay bounded.

## Main results

* `LowDimensionalTopology.Tower.exists_small_bezout`: the partner.
* `LowDimensionalTopology.Tower.IsTorusChart.exists_firstVector`: the coordinates.
* `LowDimensionalTopology.Tower.firstVectorSize_le`: their size.
-/

open Set Complex Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Coprime numbers have small coefficients with sum one. -/
theorem exists_small_bezout {a b : ℤ} (hab : IsCoprime a b) :
    ∃ m n : ℤ, m * a + n * b = 1 ∧ m.natAbs ≤ b.natAbs + 1 ∧ n.natAbs ≤ a.natAbs + 1 := by
  obtain ⟨m₀, n₀, h₀⟩ := hab
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, add_zero] at h₀
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h₀ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [⟨1, 0, by ring, by simp, by simp⟩, ⟨-1, 0, by ring, by simp, by simp⟩]
  obtain ⟨q, r, hr, hr0, hrb⟩ : ∃ q r : ℤ, m₀ = b * q + r ∧ 0 ≤ r ∧ r < |b| :=
    ⟨m₀ / b, m₀ % b, (Int.mul_ediv_add_emod m₀ b).symm, Int.emod_nonneg _ hb,
      Int.emod_lt_abs _ hb⟩
  rw [Int.abs_eq_natAbs] at hrb
  have h1 : r * a + (n₀ + q * a) * b = 1 := by linear_combination h₀ - a * hr
  refine ⟨r, n₀ + q * a, h1, by omega, ?_⟩
  have hle : (n₀ + q * a).natAbs * b.natAbs ≤ (a.natAbs + 1) * b.natAbs := by
    rw [← Int.natAbs_mul, show (n₀ + q * a) * b = 1 + -(r * a) by linarith]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_one, add_mul, one_mul, add_comm]
    refine Nat.add_le_add ?_ (Int.natAbs_pos.2 hb)
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_of_mul_le_mul_right hle (Int.natAbs_pos.2 hb)

/-- The pieces of coordinates changed by a vector of size `R`. -/
def firstVectorSize (N R : ℕ) : ℕ :=
  (2 * (2 * R + 1) + 3) ^ 2 * N + 3 ^ (3 * ((2 * (2 * R + 1) + 3) ^ 2 * N) ^ 2)

/-- **Coordinates with a given primitive vector first.** -/
theorem IsTorusChart.exists_firstVector {N R : ℕ} {T : Set (EuclideanSpace ℝ (Fin 3))}
    {c : ℂ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hc : IsTorusChart N T c d) {a b : ℤ} (hab : IsCoprime a b) (ha : a.natAbs ≤ R)
    (hb : b.natAbs ≤ R) :
    ∃ (L : ℂ →ₗ[ℝ] ℂ) (δ : EuclideanSpace ℝ (Fin 3) → ℂ),
      IsTorusChart (firstVectorSize N R) T (c ∘ L) δ ∧ L 1 = a + b * I := by
  obtain ⟨m, n, hmn, hm, hn⟩ := exists_small_bezout hab
  let L₀ : ℂ →ₗ[ℝ] ℂ :=
    reLm.smulRight ((a : ℂ) + b * I) + imLm.smulRight ((-n : ℂ) + m * I)
  have hL₀ : ∀ z : ℂ, L₀ z =
      ((a : ℝ) * z.re - n * z.im : ℝ) + ((b : ℝ) * z.re + m * z.im : ℝ) * I := fun z => by
      simp [L₀, Complex.real_smul]
      ring
  have hmnR : (m : ℝ) * a + n * b = 1 := by exact_mod_cast hmn
  have hsurj : Function.Surjective L₀ := fun w =>
    ⟨((m : ℝ) * w.re + n * w.im : ℝ) + ((-b : ℝ) * w.re + a * w.im : ℝ) * I, by
      rw [hL₀]
      apply Complex.ext
      · simp
        linear_combination w.re * hmnR
      · simp
        linear_combination w.im * hmnR⟩
  have hlat : ∀ z w, (∃ i j : ℤ, L₀ z - L₀ w = i + j * I) ↔ ∃ i j : ℤ, z - w = i + j * I := by
    intro z w
    rw [← map_sub]
    generalize z - w = u
    constructor
    · rintro ⟨i, j, e⟩
      rw [hL₀] at e
      have e1 := congrArg Complex.re e
      have e2 := congrArg Complex.im e
      simp at e1 e2
      exact ⟨m * i + n * j, -b * i + a * j, Complex.ext
        (by simp; linear_combination (m : ℝ) * e1 + (n : ℝ) * e2 - u.re * hmnR)
        (by simp; linear_combination (-b : ℝ) * e1 + (a : ℝ) * e2 - u.im * hmnR)⟩
    · rintro ⟨i, j, rfl⟩
      exact ⟨a * i - n * j, b * i + m * j, by rw [hL₀]; simp⟩
  obtain ⟨δ, hχ⟩ := hc.exists_comp_affine (R := 2 * R + 1) L₀.toAffineMap hsurj hlat
    fun z hz => by
      obtain ⟨hre, him⟩ := hz
      have key : ∀ i j : ℤ, i.natAbs ≤ R → j.natAbs ≤ R + 1 →
          |(i : ℝ) * z.re + j * z.im| ≤ ((2 * R + 1 : ℕ) : ℝ) := fun i j hi hj => by
        have hi' : |(i : ℝ)| ≤ R := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hi
        have hj' : |(j : ℝ)| ≤ R + 1 := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hj
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hre.1, abs_of_nonneg him.1]
        push_cast
        nlinarith [hre.1, hre.2, him.1, him.2, abs_nonneg (i : ℝ), abs_nonneg (j : ℝ)]
      refine ⟨?_, ?_⟩
      · simpa [hL₀, sub_eq_add_neg] using key a (-n) ha (by rw [Int.natAbs_neg]; omega)
      · simpa [hL₀] using key b m hb (by omega)
  have hsize : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  rw [hsize] at hχ
  refine ⟨L₀, δ, hχ, ?_⟩
  rw [hL₀]
  simp

/-- The pieces of changed coordinates are fifteen storeys over the data. -/
theorem firstVectorSize_le {k x N R : ℕ} (hx : 10 ≤ x) (hN : N ≤ iteratedExp k x)
    (hR : R ≤ iteratedExp k x) :
    firstVectorSize N R ≤ iteratedExp (k + 15) x := by
  have hx0 : 0 < x := by omega
  have h2' : ∀ i j, i < j → 2 * iteratedExp i x ≤ iteratedExp j x := fun i j h =>
    (two_mul_iteratedExp_le i hx0).trans (iteratedExp_le_iteratedExp h le_rfl)
  have hm : ∀ {i j}, i ≤ j → iteratedExp i x ≤ iteratedExp j x := fun h =>
    iteratedExp_le_iteratedExp h le_rfl
  have h1 : 2 * (2 * R + 1) + 3 ≤ iteratedExp (k + 3) x := by
    have := h2' k (k + 1) (by omega)
    have := h2' (k + 1) (k + 2) (by omega)
    have := h2' (k + 2) (k + 3) (by omega)
    have := self_le_iteratedExp k x
    omega
  have h2 : (2 * (2 * R + 1) + 3) ^ 2 ≤ iteratedExp (k + 5) x := by
    rw [pow_two]
    exact iteratedExp_mul_le hx0 h1 h1
  have h3 : (2 * (2 * R + 1) + 3) ^ 2 * N ≤ iteratedExp (k + 7) x :=
    iteratedExp_mul_le hx0 h2 (hN.trans (hm (by omega)))
  set y := (2 * (2 * R + 1) + 3) ^ 2 * N
  have h4 : 3 * y ^ 2 ≤ iteratedExp (k + 11) x := by
    have hy : y ^ 2 ≤ iteratedExp (k + 9) x := by
      rw [pow_two]
      exact iteratedExp_mul_le hx0 h3 h3
    have := h2' (k + 9) (k + 10) (by omega)
    have := h2' (k + 10) (k + 11) (by omega)
    omega
  have h5 : 3 ^ (3 * y ^ 2) ≤ iteratedExp (k + 14) x := by
    refine iteratedExp_pow_le hx0 ?_ h4
    have := self_le_iteratedExp (k + 11) x
    omega
  have h6 : y ≤ iteratedExp (k + 14) x := h3.trans (hm (by omega))
  show y + 3 ^ (3 * y ^ 2) ≤ iteratedExp (k + 15) x
  have := h2' (k + 14) (k + 15) (by omega)
  omega

end LowDimensionalTopology.Tower

end
