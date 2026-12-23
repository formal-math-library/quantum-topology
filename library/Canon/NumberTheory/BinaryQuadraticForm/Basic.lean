import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.QuadraticForm.Basic

open Matrix QuadraticMap
open scoped MatrixGroups UpperHalfPlane

noncomputable section

/-- A binary quadratic form `q(x, y) = a x² + b x y + c y²` with coefficients in `R`: Mathlib's
quadratic form on `R²`.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759; Sutherland, 18.782
Introduction to Arithmetic Geometry (Fall 2013), Lecture 9.
Catalogue: nt-def-binary-quadratic-form-2. -/
abbrev BinaryQuadraticForm (R : Type*) [CommRing R] : Type _ := QuadraticForm R (Fin 2 → R)

namespace BinaryQuadraticForm

variable {R : Type*} [CommRing R]

/-- The form `[a, b, c]`, i.e. `(x, y) ↦ a x² + b x y + c y²`.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759; Sutherland, 18.782
Introduction to Arithmetic Geometry (Fall 2013), Lecture 9.
Catalogue: nt-def-binary-quadratic-form-2. -/
def mk (a b c : R) : BinaryQuadraticForm R :=
  a • proj (R := R) 0 0 + b • proj (R := R) 0 1 + c • proj (R := R) 1 1

/-- The coefficient `a = q(1, 0)` of `x²`.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759; Sutherland, 18.782
Introduction to Arithmetic Geometry (Fall 2013), Lecture 9.
Catalogue: nt-def-binary-quadratic-form-2. -/
def coeffA (Q : BinaryQuadraticForm R) : R := Q ![1, 0]

/-- The coefficient `b = q(1, 1) − q(1, 0) − q(0, 1)` of `x y`.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759; Sutherland, 18.782
Introduction to Arithmetic Geometry (Fall 2013), Lecture 9.
Catalogue: nt-def-binary-quadratic-form-2. -/
def coeffB (Q : BinaryQuadraticForm R) : R := polar Q ![1, 0] ![0, 1]

/-- The coefficient `c = q(0, 1)` of `y²`.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759; Sutherland, 18.782
Introduction to Arithmetic Geometry (Fall 2013), Lecture 9.
Catalogue: nt-def-binary-quadratic-form-2. -/
def coeffC (Q : BinaryQuadraticForm R) : R := Q ![0, 1]

/-- The discriminant `Δ = b² − 4ac` of the form `a x² + b x y + c y²`.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759; Sutherland, 18.782
Introduction to Arithmetic Geometry (Fall 2013), Lecture 9.
Catalogue: nt-def-binary-quadratic-form-2. -/
def discr (Q : BinaryQuadraticForm R) : R := discrim Q.coeffA Q.coeffB Q.coeffC

/-- A form is definite when its discriminant is negative, `b² − 4ac < 0`.
Regime: a standard treatment takes `a, b, c ∈ ℝ`; the library is wider: any commutative ring whose linear
order makes it a strictly ordered ring (`IsStrictOrderedRing R`), `ℝ` among them. There `Δ < 0`
gives `q(v) ≠ 0` for `v ≠ 0`; under a bare linear order it need not (on `ℤᵒᵈ`, `x² − y²` has
`Δ < 0` in the reversed order and vanishes at `(1, 1)`).
Original citation: Milne, Modular Functions and Modular Forms.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759; Sutherland, 18.782
Introduction to Arithmetic Geometry (Fall 2013), Lecture 9.
Catalogue: nt-def-binary-quadratic-form-2. -/
def IsDefinite [LinearOrder R] [IsStrictOrderedRing R] (Q : BinaryQuadraticForm R) : Prop :=
  Q.discr < 0

/-- A negative discriminant: a negative integer `D ≡ 0` or `1 (mod 4)`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered.
Catalogue: nt-def-discriminant-of-a-binary-quadratic-form-2. -/
def IsNegDiscriminant (D : ℤ) : Prop := D < 0 ∧ (D % 4 = 0 ∨ D % 4 = 1)

/-- An integral form `[A, B, C]` is primitive when `gcd(A, B, C) = 1`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered.
Catalogue: nt-def-binary-quadratic-form-3. -/
def IsPrimitive (Q : BinaryQuadraticForm ℤ) : Prop :=
  Int.gcd Q.coeffA (Int.gcd Q.coeffB Q.coeffC) = 1

/-- `Q_D`: the primitive positive definite integral forms `[A, B, C]` with `B² − 4AC = D`. It is
empty unless `D` is a negative discriminant.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered.
Catalogue: nt-def-binary-quadratic-form-3. -/
def primitivePosDefForms (D : ℤ) : Set (BinaryQuadraticForm ℤ) :=
  {Q | Q.discr = D ∧ QuadraticMap.PosDef Q ∧ Q.IsPrimitive}

/-- The right action of `SL(2, R)` on binary forms, `Q ↦ Q ∘ γ`, `(Q ∘ γ)(x, y) = Q(ax + by,
cx + dy)` for `γ = (a b; c d)`, written `MulOpposite.op γ • Q`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered.
Catalogue: nt-def-sl-2-action-on-binary-quadratic-forms. -/
instance instMulActionSL : MulAction (SL(2, R))ᵐᵒᵖ (BinaryQuadraticForm R) where
  smul γ Q := Q.comp (Matrix.mulVecLin (γ.unop : Matrix (Fin 2) (Fin 2) R))
  one_smul Q := QuadraticMap.ext fun v => by
    change Q (((1 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ v) = Q v
    simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  mul_smul γ δ Q := QuadraticMap.ext fun v => by
    change Q (((δ.unop * γ.unop : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ v) =
      Q ((δ.unop : Matrix (Fin 2) (Fin 2) R) *ᵥ ((γ.unop : Matrix (Fin 2) (Fin 2) R) *ᵥ v))
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

/-- The point `z_Q = (−B + √D)/2A ∈ ℍ`, `√D = i √|D|`, of a form `[A, B, C]` with `A > 0` and
`D = B² − 4AC < 0`: the root of `Q(z, 1) = 0` in the upper half-plane.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered.
Catalogue: nt-def-the-point-zq-in-h-attached-to-a-quadratic-form. -/
def upperHalfPlanePoint (Q : BinaryQuadraticForm ℤ) (hA : 0 < Q.coeffA) (hD : Q.discr < 0) : ℍ :=
  ⟨((-Q.coeffB / (2 * Q.coeffA) : ℝ) : ℂ) +
      ((Real.sqrt (-Q.discr) / (2 * Q.coeffA) : ℝ) : ℂ) * Complex.I, by
    have h1 : (0 : ℝ) < -(Q.discr : ℝ) := by exact_mod_cast neg_pos.2 hD
    have h2 : (0 : ℝ) < 2 * (Q.coeffA : ℝ) := by exact_mod_cast mul_pos two_pos hA
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    exact div_pos (Real.sqrt_pos.2 h1) h2⟩

/-- A form `[a, b, c]` is reduced when `−a < b ≤ a < c` or `0 ≤ b ≤ a = c` (for `a > 0`,
equivalently `|b| ≤ a ≤ c`, with `b ≥ 0` if `|b| = a` or `a = c`).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
equation (5).
Original citation: Milne, Modular Functions and Modular Forms.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759; Sutherland, 18.782
Introduction to Arithmetic Geometry (Fall 2013), Lecture 9.
Catalogue: nt-def-reduced-binary-quadratic-form. -/
def IsReduced [LinearOrder R] (Q : BinaryQuadraticForm R) : Prop :=
  (-Q.coeffA < Q.coeffB ∧ Q.coeffB ≤ Q.coeffA ∧ Q.coeffA < Q.coeffC) ∨
    (0 ≤ Q.coeffB ∧ Q.coeffB ≤ Q.coeffA ∧ Q.coeffA = Q.coeffC)

/-- `Q_D^red`: the reduced forms in `Q_D`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
equation (5).
Original citation: Milne, Modular Functions and Modular Forms.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759; Sutherland, 18.782
Introduction to Arithmetic Geometry (Fall 2013), Lecture 9.
Catalogue: nt-def-reduced-binary-quadratic-form. -/
def reducedForms (D : ℤ) : Set (BinaryQuadraticForm ℤ) :=
  {Q | Q ∈ primitivePosDefForms D ∧ Q.IsReduced}

/-- The class number `h(D)`: the number of `SL(2, ℤ)`-equivalence classes of forms in `Q_D`
(`0` when `D` is not a negative discriminant, `Q_D` being empty).
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered.
Catalogue: nt-def-class-number-2. -/
def classNumber (D : ℤ) : ℕ :=
  Nat.card (Quotient ((MulAction.orbitRel (SL(2, ℤ))ᵐᵒᵖ (BinaryQuadraticForm ℤ)).comap
    ((↑) : primitivePosDefForms D → BinaryQuadraticForm ℤ)))

/-- The form `q(x₁, x₂) = ‖x₁ f₁ + x₂ f₂‖²` of a basis `f₁, f₂` of a lattice (in `ℝ²`, or any real
inner product space): `[⟪f₁, f₁⟫, 2⟪f₁, f₂⟫, ⟪f₂, f₂⟫]`.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759; Sutherland, 18.782
Introduction to Arithmetic Geometry (Fall 2013), Lecture 9.
Catalogue: nt-con-quadratic-form-and-packing-density-of-a-planar-lattice. -/
def gramForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Fin 2 → E) :
    BinaryQuadraticForm ℝ :=
  mk (inner ℝ (f 0) (f 0)) (2 * inner ℝ (f 0) (f 1)) (inner ℝ (f 1) (f 1))

/-- The packing invariant `γ(q) = min {q(x) : x ∈ ℤ², x ≠ 0} / √(disc q)` of a real form, with
`disc q = ac − b²/4 = −Δ/4` the Gram determinant (so that `γ` is Hermite's invariant). Junk value
`0` when `q` is not positive definite.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759; Sutherland, 18.782
Introduction to Arithmetic Geometry (Fall 2013), Lecture 9.
Catalogue: nt-con-quadratic-form-and-packing-density-of-a-planar-lattice. -/
def packingInvariant (q : BinaryQuadraticForm ℝ) : ℝ :=
  sInf ((fun x : Fin 2 → ℤ => q fun i => (x i : ℝ)) '' {x | x ≠ 0}) / Real.sqrt (-q.discr / 4)

/-- `[a, b, c]` evaluated at `v` is `a v₀² + b v₀ v₁ + c v₁²`.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759; Sutherland, 18.782
Introduction to Arithmetic Geometry (Fall 2013), Lecture 9.
Catalogue: nt-def-binary-quadratic-form-2. -/
@[simp] lemma mk_apply (a b c : R) (v : Fin 2 → R) :
    mk a b c v = a * (v 0 * v 0) + b * (v 0 * v 1) + c * (v 1 * v 1) := rfl

/-- `(Q ∘ γ)(v) = Q(γ v)`: the right action of `SL(2, R)` evaluated at `v`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered.
Catalogue: nt-def-sl-2-action-on-binary-quadratic-forms. -/
@[simp] lemma op_smul_apply (γ : SL(2, R)) (Q : BinaryQuadraticForm R) (v : Fin 2 → R) :
    (MulOpposite.op γ • Q) v = Q ((γ : Matrix (Fin 2) (Fin 2) R) *ᵥ v) := rfl

end BinaryQuadraticForm
