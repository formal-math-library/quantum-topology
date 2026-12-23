import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.CentralTensor
import Canon.RingTheory.Frobenius.Separable

/-!
# Frobenius elements and Frobenius coalgebras

A Frobenius algebra is given in the library by a functional and a central element
(`Algebra.FrobeniusStructure`), or by a coalgebra structure which satisfies the Frobenius law
(`FrobeniusAlgebra`).  The two kinds of structure on an algebra correspond bijectively: the
functional is the counit and the element is the coproduct of the unit.

## Main definitions

* `SharedLemmasB.FrobeniusCoalgebras.equivCoalgebra`: the bijection.

## Main results

* `SharedLemmasB.FrobeniusCoalgebras.isSymmetric_iff`: the symmetric structures correspond.
-/

open scoped TensorProduct

noncomputable section

namespace SharedLemmasB.FrobeniusCoalgebras

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

open Frobenius.CentralTensor in
/-- The coalgebra structure of a functional and a Frobenius element. -/
abbrev toCoalgebra (F : Algebra.FrobeniusStructure k A) : Coalgebra k A :=
  coalgebraOf F.counit F.copairing F.isBimoduleCentral F.lid_rTensor_copairing
    F.rid_lTensor_copairing

open Frobenius.CentralTensor in
/-- The coalgebra structure of a functional and a Frobenius element satisfies the Frobenius law. -/
theorem frobeniusAlgebra_toCoalgebra (F : Algebra.FrobeniusStructure k A) :
    @FrobeniusAlgebra k A _ _ _ (toCoalgebra F) :=
  @FrobeniusAlgebra.mk k A _ _ _ (toCoalgebra F)
    (comulOf_comp_mul'_eq_rTensor _ F.isBimoduleCentral) (comulOf_comp_mul'_eq_lTensor _)

/-- The counit and the coproduct of the unit of a coalgebra structure with the Frobenius law. -/
def ofCoalgebra (c : Coalgebra k A) (hc : FrobeniusAlgebra k A) :
    Algebra.FrobeniusStructure k A where
  counit := c.counit
  copairing := c.comul 1
  isBimoduleCentral w := by
    rw [← FrobeniusAlgebra.comul_mul_eq_tmul_one_mul, ← FrobeniusAlgebra.comul_mul_eq_mul_one_tmul,
      mul_one, one_mul]
  lid_rTensor_copairing := by simp
  rid_lTensor_copairing := by simp

/-- **Frobenius structures are Frobenius coalgebras.**  The functionals with a Frobenius element on
an algebra correspond to the coalgebra structures which satisfy the Frobenius law. -/
def equivCoalgebra : Algebra.FrobeniusStructure k A ≃
    {c : Coalgebra k A // @FrobeniusAlgebra k A _ _ _ c} where
  toFun F := ⟨toCoalgebra F, frobeniusAlgebra_toCoalgebra F⟩
  invFun c := ofCoalgebra c.1 c.2
  left_inv F := by
    have h : Frobenius.CentralTensor.comulOf F.copairing 1 = F.copairing := by
      rw [Frobenius.CentralTensor.comulOf_apply, ← Algebra.TensorProduct.one_def, mul_one]
    cases F
    exact (Algebra.FrobeniusStructure.mk.injEq ..).mpr ⟨rfl, h⟩
  right_inv c := Subtype.ext (FrobeniusAlgebra.coalgebra_eq_of_counit_eq _ _
    (frobeniusAlgebra_toCoalgebra _) c.2 rfl)

/-- A Frobenius structure has a trace-like functional exactly when its coalgebra is symmetric. -/
theorem isSymmetric_iff (F : Algebra.FrobeniusStructure k A) :
    @FrobeniusAlgebra.IsSymmetric k A _ _ _ (toCoalgebra F) ↔
      ∀ x y : A, F.counit (x * y) = F.counit (y * x) :=
  ⟨fun h => h.counit_mul_comm, fun h => @FrobeniusAlgebra.IsSymmetric.mk k A _ _ _ (toCoalgebra F)
    (frobeniusAlgebra_toCoalgebra F) h⟩

end SharedLemmasB.FrobeniusCoalgebras
