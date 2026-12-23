import Canon.CategoryTheory.Linear.SemisimpleFCategory
import Canon.CategoryTheory.Linear.SemisimpleFCategory.Sanity

noncomputable section

namespace NT.Witnesses.CategoryTheory.Linear.SemisimpleFCategory

attribute [local instance] _root_.CategoryTheory.boolTrivialAction

/-- The category `FGModuleCat ℚ` of finite-dimensional `ℚ`-modules is a `ℚ`-linear category in
the sense of `IsFLinearCategory`: it has finite biproducts and every hom space is
finite-dimensional. -/
theorem isFLinearCategory_fgModuleCat_rat :
    _root_.CategoryTheory.IsFLinearCategory ℚ (FGModuleCat.{0} ℚ) :=
  _root_.CategoryTheory.isFLinearCategory_fgModuleCat ℚ

/-- The trivial action of `Aut(ℚ/ℚ)` on the discrete `Bool` is continuous, as the
Galois-graded category asks of its grading set. -/
@[local instance]
theorem continuousSMul_boolTrivialAction : ContinuousSMul (ℚ ≃ₐ[ℚ] ℚ) Bool :=
  _root_.CategoryTheory.boolTrivialAction_continuousSMul

/-- The one-dimensional object `V = ℚ` of the Galois-graded category for the trivial
`Aut(ℚ/ℚ)`-set `Bool`, with `ℚ ⊗_ℚ V` concentrated in degree `false`. -/
def galoisGradedSpace_line : _root_.CategoryTheory.GaloisGradedSpace.{0} ℚ ℚ Bool :=
  _root_.CategoryTheory.discreteLine false

end NT.Witnesses.CategoryTheory.Linear.SemisimpleFCategory

