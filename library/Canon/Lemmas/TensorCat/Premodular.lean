import Canon.TensorCat.Modular
import Canon.Lemmas.TensorCat.PremodularTrace

/-!
# The S-matrix and the dimensions of a braided fusion category with a twist

Let `C` be a braided fusion category over an algebraically closed field `k` with an
automorphism `θ` of the identity functor, and let traces and dimensions be taken with respect
to `θ` (`TensorCat.ribbonTrace`).  This file states the results of
`Canon.Lemmas.TensorCat.PremodularTrace` for the S-matrix `TensorCat.sMatrix` and the dimensions
`TensorCat.ribbonScalarDim`.

* `TensorCat.ribbonScalarDim_eq_sum`: the dimension is additive over the classes of simple
  objects.
* `TensorCat.sMatrix_mul_sMatrix`: for a twist `θ`, the rows of the S-matrix satisfy
  `s_{X,Y} s_{X,Z} = d(X) ∑_W N_{YZ}^W s_{X,W}` (EGNO Proposition 8.13.10).
* `TensorCat.ribbonScalarDim_ne_zero`: the dimension of a simple object is not zero.
* `TensorCat.sMatrix_symm`, `TensorCat.sMatrix_unit_right`: the S-matrix is symmetric, and its
  column of the unit class consists of the dimensions.
* `TensorCat.ribbonScalarDim_unit_out`: for a twist, the unit class has dimension `1`.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  (θ : 𝟭 C ≅ 𝟭 C)

section Sum

variable [Fintype (SimpleClass C)]

/-- The dimension is additive: `d(A) = ∑_w dim Hom(w, A) d(w)`, the sum over the classes of
simple objects. -/
theorem ribbonScalarDim_eq_sum (A : C) :
    ribbonScalarDim k θ A =
      ∑ w : SimpleClass C, (finrank k (w.out ⟶ A) : k) * ribbonScalarDim k θ w.out :=
  endScalar_ribbonDim_eq_sum k θ A

/-- **The rows of the S-matrix are characters of the fusion rules** (EGNO Proposition 8.13.10,
formula (8.49)): in a braided fusion category over an algebraically closed field with a twist
`θ`, `s_{X,Y} s_{X,Z} = d(X) ∑_W N_{YZ}^W s_{X,W}` for classes `X`, `Y`, `Z` of simple
objects. -/
theorem sMatrix_mul_sMatrix (hθ : IsTwist θ) (x y z : SimpleClass C) :
    sMatrix k θ x y * sMatrix k θ x z =
      ribbonScalarDim k θ x.out *
        ∑ w : SimpleClass C, (fusionCoeff k y.out z.out w.out : k) * sMatrix k θ x w :=
  endScalar_sPairing_mul_endScalar_sPairing k θ hθ x y z

end Sum

/-- **Dimensions of simple objects do not vanish**: in a braided fusion category over an
algebraically closed field, the dimension with respect to any automorphism `θ` of the identity
functor of a simple object is not zero. -/
theorem ribbonScalarDim_ne_zero (X : C) [Simple X] : ribbonScalarDim k θ X ≠ 0 :=
  endScalar_ribbonDim_ne_zero k θ X

section Labels

omit [IsAlgClosed k] [IsFusion k C] in
/-- The S-matrix is symmetric: `s_{X,Y} = s_{Y,X}`. -/
theorem sMatrix_symm (x y : SimpleClass C) : sMatrix k θ x y = sMatrix k θ y x :=
  congrArg (endScalar k) (sPairing_symm θ x.out y.out)

omit [IsAlgClosed k] in
/-- The column of the unit class of the S-matrix consists of the dimensions:
`s_{X,𝟙} = d(X)`. -/
theorem sMatrix_unit_right (x : SimpleClass C) :
    sMatrix k θ x (SimpleClass.unit k C) = ribbonScalarDim k θ x.out :=
  endScalar_sPairing_out_unit_out k θ x

omit [IsAlgClosed k] in
/-- The row of the unit class of the S-matrix consists of the dimensions: `s_{𝟙,X} = d(X)`. -/
theorem sMatrix_unit_left (x : SimpleClass C) :
    sMatrix k θ (SimpleClass.unit k C) x = ribbonScalarDim k θ x.out := by
  rw [sMatrix_symm, sMatrix_unit_right]

/-- For a twist `θ` on a braided fusion category over an algebraically closed field, the unit
class has dimension `1`. -/
theorem ribbonScalarDim_unit_out (hθ : IsTwist θ) :
    ribbonScalarDim k θ (SimpleClass.unit k C).out = 1 :=
  endScalar_ribbonDim_unit_out k θ hθ

end Labels

end TensorCat
