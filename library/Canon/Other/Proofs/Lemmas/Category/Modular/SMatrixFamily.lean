import Canon.Other.Proofs.Lemmas.Category.Modular.SMatrix

/-!
# The S-matrix along a system of simple objects

A family with one simple object in each isomorphism class identifies the S-matrix with the
matrix of its Hopf link scalars.

## Main results

* `Canon.isUnit_sMatrix_of_bijective`
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [HasScalarEnd_o k (𝟙_ C)] [RightRigidCategory C] [PivotalCategory C]
  [BraidedCategory C] [Finite (SimpleClass C)]

/-- If a family has one simple object in each class and its matrix of Hopf link scalars is
invertible, so is the S-matrix. -/
theorem isUnit_sMatrix_of_bijective {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → C)
    [hs : ∀ a, Simple (S a)] (hS : Function.Bijective fun a => SimpleClass.mk (S a))
    (h : IsUnit (Matrix.of fun a b => hopfLinkScalar k (S a) (S b))) :
    IsUnit (sMatrix k C) := by
  let e : ι ≃ SimpleClass C := Equiv.ofBijective _ hS
  have he : (sMatrix k C).submatrix e e = Matrix.of fun a b => hopfLinkScalar k (S a) (S b) := by
    ext a b
    exact hopfLinkScalar_congr (SimpleClass.rep_mk (S a)).some (SimpleClass.rep_mk (S b)).some
  rwa [← he, Matrix.isUnit_submatrix_equiv] at h

end Canon
