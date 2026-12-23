import Canon.KhovanovRozansky.Resolution
import Canon.Topology.Knot.KhovanovRozansky.Basic

/-!
# Graded factorizations as matrices

A factorization of `MatrixFactorization.GradedFactorization` has a homogeneous basis.  When the
basis is finite its differential is a matrix, and this gives exactly the factorizations of
`GradedFactorization` over the polynomial ring.

## Main definitions

* `SharedLemmasB.matrixForm`: the matrix of a factorization with a finite basis.

## Main results

* `SharedLemmasB.exists_matrixForm_eq`: every factorization given by a matrix is of this form.
* `SharedLemmasB.matrixForm_circleFactorizationB`: the two factorizations of a circle agree.
-/

open MvPolynomial

namespace SharedLemmasB

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}

/-- The matrix of the differential of a graded factorization in its homogeneous basis, with the
parities and the degrees of the basis. -/
noncomputable def matrixForm (M : MatrixFactorization.GradedFactorization ι n w wt)
    [Fintype M.Gen] [DecidableEq M.Gen] :
    GradedFactorization (weightedHomogeneousSubmodule ℚ wt) (n + 1 : ℤ) w where
  ι := M.Gen
  parity := M.parity
  deg := M.deg
  d := LinearMap.toMatrix M.basis M.basis M.d
  d_odd i j h := (LinearMap.toMatrix_apply ..).trans ((M.d_graded j i).1 h)
  d_mul_d := by
    rw [← LinearMap.toMatrix_comp M.basis M.basis M.basis,
      show M.d ∘ₗ M.d = w • LinearMap.id from LinearMap.ext M.d_sq, map_smul,
      LinearMap.toMatrix_id]
  d_mem i j := by
    rw [LinearMap.toMatrix_apply, mem_weightedHomogeneousSubmodule, sub_add_eq_add_sub]
    exact (M.d_graded j i).2

/-- Every graded factorization given by a matrix over the polynomial ring is the matrix of a graded
factorization with a finite basis. -/
theorem exists_matrixForm_eq
    (C : GradedFactorization (weightedHomogeneousSubmodule ℚ wt) (n + 1 : ℤ) w) :
    ∃ (M : MatrixFactorization.GradedFactorization ι n w wt) (_ : Fintype M.Gen)
      (_ : DecidableEq M.Gen), matrixForm M = C := by
  have h i j : (Pi.basisFun (MvPolynomial ι ℚ) C.ι).repr
      (Matrix.toLin' C.d (Pi.basisFun (MvPolynomial ι ℚ) C.ι j)) i = C.d i j := by
    simp
  refine ⟨{ carrier := C.ι → MvPolynomial ι ℚ
            Gen := C.ι
            basis := Pi.basisFun _ _
            parity := C.parity
            deg := C.deg
            d := Matrix.toLin' C.d
            d_graded := fun j i => ?_
            d_sq := fun m => ?_ }, C.fintype, C.decEq, ?_⟩
  · rw [h]
    exact ⟨C.d_odd i j, by simpa [sub_add_eq_add_sub] using! C.d_mem i j⟩
  · rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, C.d_mul_d, map_smul, Matrix.toLin'_one]
    rfl
  · have hd : LinearMap.toMatrix (Pi.basisFun (MvPolynomial ι ℚ) C.ι)
        (Pi.basisFun (MvPolynomial ι ℚ) C.ι) (Matrix.toLin' C.d) = C.d :=
      Matrix.ext fun i j => (LinearMap.toMatrix_apply ..).trans (h i j)
    obtain ⟨⟨⟩⟩ := C
    simp only [matrixForm]
    congr

/-- The two factorizations of a circle without marks agree. -/
theorem matrixForm_circleFactorizationB (n : ℕ)
    [h : Fintype (KhovanovRozansky.circleFactorizationB n).Gen]
    [h' : DecidableEq (KhovanovRozansky.circleFactorizationB n).Gen] :
    matrixForm (KhovanovRozansky.circleFactorizationB n) =
      KhovanovRozansky.circleFactorization n := by
  have hd : LinearMap.toMatrix (KhovanovRozansky.circleFactorizationB n).basis
      (KhovanovRozansky.circleFactorizationB n).basis
      (KhovanovRozansky.circleFactorizationB n).d = 0 := map_zero _
  obtain rfl : h = Fin.fintype n := Subsingleton.elim _ _
  obtain rfl : h' = instDecidableEqFin n := Subsingleton.elim _ _
  simp only [matrixForm, KhovanovRozansky.circleFactorization]
  congr

end SharedLemmasB
