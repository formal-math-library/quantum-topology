import Canon.Cluster.Scattering.Wall
import Mathlib.Data.Finsupp.Weight
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-!
# The pairing with integer covectors

The pairing of `N = ℤ ^ ι` with `M_ℝ` is continuous and linear in the vector.  In the plane, two
different rational lines meet in the origin alone, and a point whose coordinates are a whole number
and a whole multiple of `√2`, both not zero, lies on no rational line.  The primitive covectors in
`N⁺` of degree `1` are the basis vectors.
-/

namespace Published5.Scattering

open Cluster

section General

variable {ι : Type*} [Fintype ι]

/-- The pairing with an integer covector is continuous. -/
theorem continuous_intPairing (c : ι → ℤ) : Continuous (intPairing c) := by
  unfold intPairing dotProduct
  fun_prop

/-- The pairing with the covector `0` vanishes. -/
theorem intPairing_zero_left (x : ι → ℝ) : intPairing 0 x = 0 := by
  simp [intPairing]

/-- The pairing with the vector `0` vanishes. -/
theorem intPairing_zero_right (c : ι → ℤ) : intPairing c 0 = 0 :=
  dotProduct_zero _

/-- The pairing is additive in the vector. -/
theorem intPairing_add_right (c : ι → ℤ) (x y : ι → ℝ) :
    intPairing c (x + y) = intPairing c x + intPairing c y :=
  dotProduct_add _ _ _

/-- The pairing is homogeneous in the vector. -/
theorem intPairing_smul_right (c : ι → ℤ) (r : ℝ) (x : ι → ℝ) :
    intPairing c (r • x) = r * intPairing c x :=
  dotProduct_smul _ _ _

/-- A vector of natural numbers with greatest common divisor `1` and sum at most `1` is a basis
vector. -/
theorem exists_eq_single {n : ι →₀ ℕ} (hn : Finset.univ.gcd n = 1) (h : n.degree ≤ 1) :
    ∃ j, n = Finsupp.single j 1 := by
  have h0 : n ≠ 0 := fun h0 =>
    one_ne_zero (hn.symm.trans (Finset.gcd_eq_zero_iff.2 fun j _ => DFunLike.congr_fun h0 j))
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 h0
  have h1 := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))
  have h2 := congrArg Finsupp.degree h1
  rw [map_add, Finsupp.degree_single] at h2
  have h3 : (n - Finsupp.single j 1).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h3
  exact ⟨j, by rw [← h1, h3, zero_add]⟩

end General

/-- The value of a covector of the plane. -/
theorem intPairing_fin_two (n : Fin 2 → ℤ) (x : Fin 2 → ℝ) :
    intPairing n x = n 0 * x 0 + n 1 * x 1 := by
  simp [intPairing, dotProduct, Fin.sum_univ_two]

/-- A rational line of the plane that has a point other than the origin in common with another one
is contained in it. -/
theorem intPairing_eq_zero {x y : Fin 2 → ℝ} (hx : x ≠ 0) {n n' : Fin 2 → ℤ} (hn : n ≠ 0)
    (h : intPairing n x = 0) (h' : intPairing n' x = 0) (hy : intPairing n y = 0) :
    intPairing n' y = 0 := by
  rw [intPairing_fin_two] at *
  have hdet : (n 0 * n' 1 - n 1 * n' 0 : ℝ) = 0 := by
    rcases Fin.exists_fin_two.1 (Function.ne_iff.1 hx) with hi | hi <;>
      refine (mul_eq_zero.1 ?_).resolve_left hi
    · linear_combination n' 1 * h - n 1 * h'
    · linear_combination n 0 * h' - n' 0 * h
  rcases Fin.exists_fin_two.1 (Function.ne_iff.1 hn) with hi | hi <;>
    refine (mul_eq_zero.1 ?_).resolve_left (Int.cast_ne_zero.2 hi)
  · linear_combination n' 0 * hy + y 1 * hdet
  · linear_combination n' 1 * hy - y 0 * hdet

/-- Whole numbers `a` and `b` with `a + b * √2 = 0` are zero. -/
theorem eq_zero_of_add_mul_sqrt_two {a b : ℤ} (h : (a : ℝ) + b * √2 = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    refine (irrational_sqrt_two.intCast_mul hb).intCast_add a ⟨0, ?_⟩
    simpa using h.symm
  subst hb
  simpa using h

/-- The points `(a, b * √2)` of the plane with whole numbers `a` and `b` other than `0` lie on no
rational line. -/
theorem intPairing_mul_sqrt_two_ne_zero {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (n : Fin 2 → ℤ)
    (hn : n ≠ 0) : intPairing n ![a, b * √2] ≠ 0 := by
  rw [intPairing_fin_two]
  intro h
  obtain ⟨h0, h1⟩ := eq_zero_of_add_mul_sqrt_two (a := n 0 * a) (b := n 1 * b)
    (by push_cast; simpa [mul_assoc] using h)
  exact hn (funext fun i => by
    fin_cases i
    · exact (mul_eq_zero.1 h0).resolve_right ha
    · exact (mul_eq_zero.1 h1).resolve_right hb)

end Published5.Scattering
