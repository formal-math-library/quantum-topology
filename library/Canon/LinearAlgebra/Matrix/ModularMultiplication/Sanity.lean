import Canon.LinearAlgebra.Matrix.ModularMultiplication
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Matrix.Sanity

/-- The `m × m` integer identity matrix is invertible modulo every prime `p`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Exercise 14.17
(definition embedded in the exercise statement, p. 396).
Catalogue: nt-def-matrix-invertible-modulo-a-prime. -/
theorem isInvertibleMod_one (m p : ℕ) (_hp : p.Prime) :
    IsInvertibleMod p (1 : Matrix (Fin m) (Fin m) ℤ) :=
  ⟨1, fun i j => by simp only [mul_one]; exact ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩⟩

/-- The integer matrix `[[1, 1], [0, 2]]` is invertible modulo `3`: it is its own inverse
there. It is not invertible over `ℤ`, since its determinant is `2`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Exercise 14.17
(definition embedded in the exercise statement, p. 396).
Catalogue: nt-def-matrix-invertible-modulo-a-prime. -/
theorem isInvertibleMod_three_not_isUnit :
    IsInvertibleMod 3 !![(1 : ℤ), 1; 0, 2] ∧ ¬ IsUnit !![(1 : ℤ), 1; 0, 2] := by
  refine ⟨⟨!![1, 1; 0, 2], fun i j => ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      exact ⟨by unfold Int.ModEq; decide +kernel, by unfold Int.ModEq; decide +kernel⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, Int.isUnit_iff]
    decide

/-- The integer matrix `[[1, 1], [1, 1]]` is invertible modulo no `p ≥ 2`. For every `B`, the
`(1, 1)` and `(2, 1)` entries of `AB` are equal, so `1 ≡ 0 (mod p)`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Exercise 14.17
(definition embedded in the exercise statement, p. 396).
Catalogue: nt-def-matrix-invertible-modulo-a-prime. -/
theorem not_isInvertibleMod_allOnes (p : ℕ) (hp : 2 ≤ p) :
    ¬ IsInvertibleMod p !![(1 : ℤ), 1; 1, 1] := by
  rintro ⟨B, hB⟩
  have e0 : (!![(1 : ℤ), 1; 1, 1] * B) 0 0 = B 0 0 + B 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e1 : (!![(1 : ℤ), 1; 1, 1] * B) 1 0 = B 0 0 + B 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h0 := (hB 0 0).1
  have h1 := (hB 1 0).1
  rw [e0, Matrix.one_apply_eq] at h0
  rw [e1, Matrix.one_apply_ne (by decide)] at h1
  have h2 : (p : ℤ) ∣ 1 := by simpa using (h1.symm.trans h0).dvd
  have h3 : p ∣ 1 := by exact_mod_cast h2
  have := Nat.le_of_dvd one_pos h3
  omega

/-- Modulo `1` every square integer matrix is invertible, since `ℤ/1ℤ` is the zero ring.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Exercise 14.17
(definition embedded in the exercise statement, p. 396).
Catalogue: nt-def-matrix-invertible-modulo-a-prime. -/
theorem isInvertibleMod_one_modulus {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    IsInvertibleMod 1 A :=
  ⟨A, fun _ _ => ⟨Int.modEq_one, Int.modEq_one⟩⟩

/-- With the moduli `3, 5, 7` (so `n = 105 > 2 · 52`), the algorithm computes exactly
`[[1, −2], [3, 4]] · [[5, 6], [7, 8]] = [[−9, −10], [43, 50]]`, negative entries included.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §4.4, unnumbered
(algorithm, pp. 85–86).
Catalogue: nt-con-modular-crt-based-integer-matrix-multiplication-algorithm. -/
theorem modularMul_three_five_seven :
    modularMul ![3, 5, 7] !![(1 : ℤ), -2; 3, 4] !![5, 6; 7, 8] = !![-9, -10; 43, 50] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The balanced remainder is taken in `[−n/2, n/2)`. With the moduli `2, 3` (`n = 6`), the
product `[1] · [3]` has residues `1 mod 2` and `0 mod 3`, and the output is `−3`, not `3`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §4.4, unnumbered
(algorithm, pp. 85–86).
Catalogue: nt-con-modular-crt-based-integer-matrix-multiplication-algorithm. -/
theorem modularMul_two_three_boundary :
    modularMul ![2, 3] !![(1 : ℤ)] !![3] = !![-3] := by
  ext i j
  fin_cases i
  fin_cases j
  decide +kernel

/-- If the moduli's product is too small (`n = 3 ≤ 2 · 2`), the algorithm does not return the
product. On `[2] · [1]` with the single modulus `3` it outputs `[−1]`, not `[2]`.

See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §4.4, unnumbered
(algorithm, pp. 85–86).
Catalogue: nt-con-modular-crt-based-integer-matrix-multiplication-algorithm. -/
theorem modularMul_small_modulus_ne_mul :
    modularMul ![3] !![(2 : ℤ)] !![1] = !![-1] ∧
      modularMul ![3] !![(2 : ℤ)] !![1] ≠ !![(2 : ℤ)] * !![1] := by
  refine ⟨?_, fun h => ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    decide +kernel
  · have := congrFun (congrFun h 0) 0
    revert this
    decide +kernel

end Matrix.Sanity
