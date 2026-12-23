/-
The Frobenius–Perron dimension of a fusion category is an algebraic integer.
-/
import Canon.Lemmas.Grothendieck.Fusion
import Canon.TensorCat.FPdim

/-!
# Integrality of Frobenius–Perron dimensions

In a fusion category the Frobenius–Perron dimension of an object is an eigenvalue of a square
matrix with integer entries, the matrix of left multiplication by its class in the basis of the
simple classes of the Grothendieck ring; so it is integral over `ℤ`.  The Frobenius–Perron
dimension of the category is a finite sum of squares of such numbers.

* `TensorCat.isIntegral_FPdim`: the Frobenius–Perron dimension of an object of a fusion
  category is an algebraic integer;
* `TensorCat.isIntegral_FPdimCat`: so is the Frobenius–Perron dimension of a fusion category
  over an algebraically closed field.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- The Frobenius–Perron dimension of an object of a fusion category is an algebraic
integer. -/
theorem isIntegral_FPdim (X : C) : _root_.IsIntegral ℤ (FPdim X) :=
  GrothendieckRing.isIntegral_perronEigenvalue_mk k X

/-- The Frobenius–Perron dimension of a fusion category is an algebraic integer. -/
theorem isIntegral_FPdimCat [IsAlgClosed k] : _root_.IsIntegral ℤ (FPdimCat k C) :=
  finsum_induction _ isIntegral_zero (fun _ _ => IsIntegral.add)
    fun a => (isIntegral_FPdim k a.out).pow 2

end TensorCat
