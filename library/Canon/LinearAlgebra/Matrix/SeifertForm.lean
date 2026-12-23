/-
The module and the Blanchfield form of a square integer matrix.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The Blanchfield form of an integer matrix

Write `Λ = ℤ[T;T⁻¹]` with the involution `T ↦ T⁻¹` and `ℚ(T)` for its field of fractions.  A
square integer matrix `V` of size `n` presents the `Λ`-module `Λⁿ / (T V - Vᵀ) Λⁿ`.  When
`det (V - Vᵀ) = ±1`, as for a Seifert matrix of a knot, `V - T Vᵀ` is invertible over `ℚ(T)` and
`(x, y) ↦ (T - 1) xᵀ (V - T Vᵀ)⁻¹ ȳ` is a sesquilinear form on this module with values in
`ℚ(T) / Λ`, which is the Blanchfield form of the matrix.

## Main definitions

* `Matrix.seifertModule V`: the module `Λⁿ / (T V - Vᵀ) Λⁿ`.
* `Matrix.blanchfieldValue V x y`: the value of the form on two vectors of `Λⁿ`.
* `Matrix.BlanchfieldIsometric V W`: the forms of `V` and `W` are isometric.
-/

open LaurentPolynomial

namespace Matrix

variable {n m : ℕ}

/-- The module of the square integer matrix `V` of size `n` over `Λ = ℤ[T;T⁻¹]`: the quotient of
`Λⁿ` by the image of the matrix `T V - Vᵀ`.  For a Seifert matrix of a knot it is the Alexander
module of the knot.

See more: borodzik-zarzycki-real-seifert-forms p.10
Convention: defined for every square integer matrix; a vector is a column, and the relations are the columns of `T V - Vᵀ`. -/
abbrev seifertModule (V : Matrix (Fin n) (Fin n) ℤ) : Type :=
  (Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range
    (Matrix.mulVecLin ((T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C))

/-- The value on the vectors `x`, `y` of `Λⁿ` of the Blanchfield form of the square integer
matrix `V`: the class in `ℚ(T) / Λ` of `(T - 1) xᵀ (V - T Vᵀ)⁻¹ ȳ`, where `ȳ` is `y` with `T`
replaced by `T⁻¹` in every entry.  It is used when `det (V - Vᵀ) = ±1`; it then only depends on
the classes of `x` and `y` in `Matrix.seifertModule V`.

See more: borodzik-zarzycki-real-seifert-forms p.10
Convention: the page's factor `T - 1` and formula, for any square integer matrix; linear in `x`, conjugate-linear in `y`; `ℚ(T)` is `FractionRing ℤ[T;T⁻¹]`; when `V - T Vᵀ` is singular Mathlib's inverse is `0`, a default outside the domain of use. -/
noncomputable def blanchfieldValue (V : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ[T;T⁻¹]) :
    FractionRing ℤ[T;T⁻¹] ⧸
      LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
  Submodule.Quotient.mk
    (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1 - 1) *
      ((fun i => algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (x i)) ⬝ᵥ
        ((V.map C - (T 1 : ℤ[T;T⁻¹]) • V.transpose.map C).map
            (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))⁻¹ *ᵥ
          fun i => algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert (y i))))

/-- The Blanchfield forms of the square integer matrices `V` and `W` are **isometric**: there is
an isomorphism of `Λ`-modules from the module of `V` to that of `W` that carries the form of
`V` to the form of `W`, the forms being read on representatives of the classes.

See more: borodzik-zarzycki-real-seifert-forms p.10
Convention: used for matrices with `det (V - Vᵀ) = ±1`, where the values do not depend on the representatives; the sizes may differ. -/
def BlanchfieldIsometric (V : Matrix (Fin n) (Fin n) ℤ) (W : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ φ : V.seifertModule ≃ₗ[ℤ[T;T⁻¹]] W.seifertModule,
    ∀ (x y : Fin n → ℤ[T;T⁻¹]) (x' y' : Fin m → ℤ[T;T⁻¹]),
      φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk x' →
      φ (Submodule.Quotient.mk y) = Submodule.Quotient.mk y' →
        W.blanchfieldValue x' y' = V.blanchfieldValue x y

end Matrix
