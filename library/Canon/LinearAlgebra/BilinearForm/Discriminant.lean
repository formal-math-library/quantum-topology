import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.Transvection.Basic

open Polynomial
open LinearMap (BilinForm)
open scoped TensorProduct

namespace LinearMap.BilinForm

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- The discriminant `det (φ(eᵢ, eⱼ))` of a bilinear form `φ` relative to a finite basis
`{eᵢ}`: the determinant of the Gram matrix of `φ` in that basis. Over the empty basis (the zero
space) it is `1`, the determinant of the empty matrix. Defined over any commutative ring.
Catalogue: nt-def-discriminant-of-a-bilinear-form. -/
noncomputable def discr (φ : BilinForm R M) (b : Module.Basis ι R M) : R :=
  (BilinForm.toMatrix b φ).det

/-- The endomorphism `N(δ) : x ↦ x + ψ(x, δ) δ` attached to a bilinear form `ψ` and a vector `δ`,
Mathlib's transvection for the linear form `ψ(·, δ)`. A standard treatment writes `x ↦ x ± ψ(x, δ) δ`;
the sign `-` is `(-ψ).transvection δ`. The usual hypotheses (`ψ` nondegenerate,
`ψ(δ, δ) = 0`) are not needed to define the map and are assumed where it is used.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 191.
See more: Arias-de-Reyna, Dieulefait, Wiese, Classification of subgroups of symplectic groups over
finite fields containing a transvection, arXiv:1405.1258, §1 (T_v[λ], λ = 1); Calmès, Fasel, Groupes
classiques, arXiv:1401.1992.
Catalogue: nt-not-transvection-type-endomorphism-n. -/
def transvection (ψ : BilinForm R M) (δ : M) : M →ₗ[R] M :=
  LinearMap.transvection (LinearMap.flip ψ δ) δ

end LinearMap.BilinForm

/-- A symplectic space structure on a `k`-vector space `V`: a nondegenerate alternating bilinear
form `ψ` on `V`, with `V` finite-dimensional. The pair `(V, ψ)` is a symplectic space; its
dimension is then even. The source's standing assumption `char k ≠ 2` is not imposed (in
characteristic `2` this is still the usual notion).
See more: clay-harmonic-analysis-trace-formula, p.315, prose ('Symplectic spaces').
See more: milne-intro-shimura-varieties, p. 67, prose.
Catalogue: nt-def-symplectic-vector-space. -/
structure SymplecticSpace (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  /-- The symplectic form `ψ`. -/
  form : LinearMap.BilinForm k V
  /-- `ψ` is alternating: `ψ(x, x) = 0`. -/
  isAlt : form.IsAlt
  /-- `ψ` is nondegenerate. -/
  nondegenerate : form.Nondegenerate
  /-- `V` is finite-dimensional (of dimension `2n`). -/
  finiteDimensional : FiniteDimensional k V

namespace LinearMap

section TensorPower

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The endomorphism `α^{⊗m}` of the tensor power `V^{⊗m}` induced by an endomorphism `α` of
`V`, `v₁ ⊗ ⋯ ⊗ vₘ ↦ α v₁ ⊗ ⋯ ⊗ α vₘ`. For `m = 0` it is the identity of `R`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 177.
See more: Grinberg, Reiner, Hopf Algebras in Combinatorics, arXiv:1409.8356, Example 1.1.2; proof of
Proposition 1.4.22; Patterson, Exact sequences in graded KK-theory for Cuntz-Pimsner algebras,
arXiv:2005.02187, Definition 4.1.1.
Catalogue: nt-con-tensor-power-of-a-vector-space. -/
noncomputable def tensorPower (m : ℕ) (α : V →ₗ[R] V) : ⨂[R]^m V →ₗ[R] ⨂[R]^m V :=
  PiTensorProduct.map fun _ => α

end TensorPower

section Charpoly

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- The characteristic polynomial in the field's convention, `P_φ(t) = det(1 - φ t | V)`, of an
endomorphism `φ` of a finite free module (a finite-dimensional vector space). Mathlib's
`LinearMap.charpoly` is `det(t - φ)`; `P_φ` is its reverse (monic of degree `dim V`, so
`P_φ(t) = t^{dim V} charpoly(1/t)`). On the zero space `P_φ = 1`.
Original citation: Milne (2013), Lectures on Étale Cohomology, Lemma 27.5.
See more: Mustață, Zeta functions in algebraic geometry, Theorem 4.11 and Lemma 4.12.
Catalogue: nt-def-characteristic-polynomial. -/
noncomputable def charpolyRev (φ : M →ₗ[R] M) : R[X] :=
  φ.charpoly.reverse

end Charpoly

section Rational

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- An endomorphism `α` of a vector space `V` over a field `K ⊇ ℚ` is rational
when its characteristic polynomial has coefficients in `ℚ`, i.e. lies in the image of
`ℚ[X] → K[X]`. Mathlib's `charpoly` is used; since it is monic, its coefficients are those of
`charpolyRev α` (Milne's `det(1 - α t)`), so the two readings agree.
Original citation: Milne, Lectures on Étale Cohomology, Definition 30.3.
See more: Stacks Project, chapter Brauer; Mustaţă, Zeta functions in algebraic geometry.
Catalogue: nt-def-rational-endomorphism-of-a-vector-space-over-a-field-contain. -/
def IsRational (α : V →ₗ[K] V) : Prop :=
  α.charpoly ∈ Polynomial.lifts (algebraMap ℚ K)

end Rational

end LinearMap
