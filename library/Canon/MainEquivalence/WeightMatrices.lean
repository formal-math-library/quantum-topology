import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WeightRep

/-!
# Matrices of one weight

Let a group have a faithful representation with a basis of weight vectors of a torus. A cocharacter
of the torus grades the matrices, and a matrix `C` of weight zero over a field with a derivation `d`
gives them the derivative `Y' - [C, Y]`, which keeps the grading.

## Main definitions

* `HopfAlgebra.WeightRep.lieMatrices`: the matrices of the Lie algebra of the group.
* `HopfAlgebra.WeightRep.weightMatrices`: the matrices of one weight.
* `MainEquivalence.matrixDerivative`: the derivative of a matrix for a connection.
-/

noncomputable section

open Matrix

namespace HopfAlgebra.WeightRep

variable {k H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)

/-- The matrices of the Lie algebra of the group, over an extension of the field. -/
def lieMatrices (F : Type*) [Field F] [Algebra k F] : Submodule F (Matrix (Fin n) (Fin n) F) :=
  Submodule.span F (Set.range fun ξ : PointDerivation k H ↦
    of fun i j ↦ algebraMap k F (PointDerivation.toForm k H ξ (V.c i j)))

/-- The matrices of weight `w` under a cocharacter. -/
def weightMatrices (l : X →+ ℤ) (F : Type*) [Field F] (w : ℤ) :
    Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := {Y | ∀ i j, l (V.χ i) ≠ l (V.χ j) + w → Y i j = 0}
  add_mem' hY hZ i j h := by simp [hY i j h, hZ i j h]
  zero_mem' := by simp
  smul_mem' := by simp +contextual

end HopfAlgebra.WeightRep

/-- The derivative `Y' - [C, Y]` of a matrix. -/
def MainEquivalence.matrixDerivative {k F n : Type*} [Field k] [Field F] [Algebra k F] [Fintype n]
    (d : Derivation k F F) (C : Matrix n n F) : Matrix n n F →ₗ[k] Matrix n n F where
  toFun Y := Y.map d - (C * Y - Y * C)
  map_add' Y Z := by
    ext
    simp [mul_add, add_mul]
    ring
  map_smul' a Y := by
    ext
    simp [smul_sub]

end
