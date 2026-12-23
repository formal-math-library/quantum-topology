/-
Values of the elements of a group algebra over polynomials.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic

/-!
# Values of the elements of the algebra of Frenkel and Reshetikhin

Maps from the group algebra of a lattice over the polynomials in the variables `h_{j,-n}`.

## Main definitions

* `Published5.QCharacterTrace.valueHom`: the algebra map with given values.
* `Published5.QCharacterTrace.coordinateCharacter`: the character `y ↦ r ^ y i` of `ℤ^I`.
-/

namespace Published5.QCharacterTrace

variable {L σ A : Type*} [AddMonoid L] [CommRing A] [Algebra ℂ A]

/-- The algebra map with given values at the elements of a lattice and at the variables. -/
noncomputable def valueHom (κ : Multiplicative L →* A) (b : σ → A) :
    AddMonoidAlgebra (MvPolynomial σ ℂ) L →ₐ[ℂ] A :=
  AddMonoidAlgebra.liftNCAlgHom (MvPolynomial.aeval b) κ fun _ _ => Commute.all _ _

/-- The value of a monomial. -/
@[simp]
theorem valueHom_single (κ : Multiplicative L →* A) (b : σ → A) (y : L) (p : MvPolynomial σ ℂ) :
    valueHom κ b (AddMonoidAlgebra.single y p) = MvPolynomial.aeval b p * κ (.ofAdd y) := by
  simp [valueHom]

/-- The character `y ↦ r ^ y i` of the lattice `ℤ^I`. -/
noncomputable def coordinateCharacter {I : Type*} (r : ℂˣ) (i : I) :
    Multiplicative (I → ℤ) →* ℂ where
  toFun y := ((r ^ y.toAdd i : ℂˣ) : ℂ)
  map_one' := by simp
  map_mul' y z := by simp [zpow_add]

/-- The value of a character `y ↦ r ^ y i`. -/
@[simp]
theorem coordinateCharacter_ofAdd {I : Type*} (r : ℂˣ) (i : I) (y : I → ℤ) :
    coordinateCharacter r i (.ofAdd y) = ((r ^ y i : ℂˣ) : ℂ) :=
  rfl

end Published5.QCharacterTrace
