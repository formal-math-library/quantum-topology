import Canon.Lemmas.QuantumGroup.RealizationWeylGroup
import Canon.LinearAlgebra.RootSystem.SymmetrizableCartanMatrix

/-!
# Cartan data and symmetrizable Cartan matrices

A Cartan datum is a matrix of integers with chosen symmetrizers, `QuantumGroup.CartanDatum`.  A
symmetrizable Cartan matrix with one fixed choice of symmetrizing integers is
`SymmetrizableCartanMatrix`.  Its matrix is asked in addition to vanish at `(i, j)` exactly when it
vanishes at `(j, i)`; this follows from the symmetrizers, so the two are the same data.

## Main definitions

* `SharedLemmasB.cartanDatumEquiv`: Cartan data are symmetrizable Cartan matrices, with the same
  matrix and the same symmetrizers.
-/

namespace SharedLemmasB

/-- Cartan data and symmetrizable Cartan matrices with chosen symmetrizing integers are the same:
the matrix and the integers are kept. -/
@[simps]
def cartanDatumEquiv {I : Type*} : QuantumGroup.CartanDatum I ≃ SymmetrizableCartanMatrix I where
  toFun C := ⟨C.cartan, C.isGeneralizedCartan, C.d, C.d_pos, C.symm⟩
  invFun A := ⟨A.toMatrix, A.symmetriser, A.isGeneralizedCartan.diag, A.isGeneralizedCartan.nonpos,
    A.symmetriser.pos, A.symmetriser.symm⟩

end SharedLemmasB
