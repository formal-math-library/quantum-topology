import Canon.Lemmas.Quantum.HallConductance.TorusModel

/-!
# The matrix of an annihilation operator

`Quantum.Fermion.annihilationMatrix` is the matrix of the annihilation operator
`Quantum.Fermion.annihilation` in the orthonormal basis of the sets of occupied modes.
-/

namespace SharedLemmasB

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- The annihilation matrix is the matrix of the annihilation operator. -/
theorem annihilationMatrix_eq (i : M) :
    Quantum.Fermion.annihilationMatrix i =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Quantum.Fermion.annihilation i) :=
  ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm_apply_apply _).symm

end SharedLemmasB
