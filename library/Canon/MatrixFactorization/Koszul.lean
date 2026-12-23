import Canon.MatrixFactorization.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Koszul factorizations of rank one

The factorization `{a, b}` of the potential `a * b`: two copies of the polynomial ring, joined
by the multiplications by `a` and by `b`.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type}

/-- The graded Koszul factorization `{a, b}` of the potential `a * b`, for `a` homogeneous of degree
`k` and `b` homogeneous of degree `2 (n + 1) - k`: the factorization `R → R{n + 1 - k} → R` whose
first map is multiplication by `a` and whose second map is multiplication by `b`. The basis element
`0` spans the two outer copies of `R`, in parity `0` and degree `0`, and the basis element `1` spans
the middle copy, in parity `1` and degree `n + 1 - k`.

See more: khovanov-rozansky-matrix-factorizations-i p.45
See more: khovanov-rozansky-matrix-factorizations-i p.14 -/
noncomputable def koszul (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) : GradedFactorization ι n (a * b) :=
  have hd : IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)) (fun g => if g = 0 then 0 else 1)
      (fun g => if g = 0 then 0 else n + 1 - k) (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
      (fun g => if g = 0 then 0 else 1) (fun g => if g = 0 then 0 else n + 1 - k)
      (Matrix.toLin' !![0, b; a, 0]) 1 (n + 1) := by
    intro g h
    fin_cases g <;> fin_cases h
    · simp [HasDegree.zero]
    · refine ⟨fun hne => absurd rfl hne, ?_⟩
      have e : (0 : ℤ) + (n + 1) - (n + 1 - k) = k := by ring
      simpa [e] using ha
    · refine ⟨fun hne => absurd (by decide) hne, ?_⟩
      have e : (n + 1 - k : ℤ) + (n + 1) - 0 = 2 * (n + 1) - k := by ring
      simpa [e] using hb
    · simp [HasDegree.zero]
  { carrier := Fin 2 → MvPolynomial ι ℚ
    Gen := Fin 2
    basis := Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)
    parity := fun g => if g = 0 then 0 else 1
    deg := fun g => if g = 0 then 0 else n + 1 - k
    d := Matrix.toLin' !![0, b; a, 0]
    d_graded := hd
    d_sq := fun m => by
      funext i
      fin_cases i
      · simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
        ring
      · simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
        ring }

end MatrixFactorization
