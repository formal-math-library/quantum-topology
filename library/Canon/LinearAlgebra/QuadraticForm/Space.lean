import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.QuadraticForm.Radical

namespace QuadraticMap

section CommRing

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A quadratic form `Q` is nondegenerate (in Milne's sense) if its bilinear form
`B(v, w) = Q(v + w) - Q(v) - Q(w)` is nondegenerate. This is stated over any field with no
restriction on the characteristic. In characteristic `2` it is stronger than Mathlib's
`QuadraticMap.Nondegenerate`; when `2` is invertible the two agree
(`QuadraticMap.polarBilinNondegenerate_iff_nondegenerate`).
Original citation: Milne (2020), Class Field Theory, §3.
See more: Sutherland, 18.782 Introduction to Arithmetic Geometry, Lecture 9, Definition 9.3,
Definition 9.7 with Example 9.8.
Catalogue: nt-def-nondegenerate-quadratic-form. -/
def PolarBilinNondegenerate (Q : QuadraticMap R M N) : Prop :=
  LinearMap.Nondegenerate (polarBilin Q)

/-- The orthogonal direct sum `V = U₁ ⊥ U₂`: every vector decomposes uniquely as `u₁ + u₂` with
`uᵢ ∈ Uᵢ` (`V = U₁ ⊕ U₂`, i.e. `U₁` and `U₂` are complements), and `B(u₁, u₂) = 0` for all
`u₁ ∈ U₁`, `u₂ ∈ U₂`, where `B` is the polar form. When `2` is invertible this is the same as
orthogonality for the symmetric bilinear form of Milne's Chapter VIII.
Original citation: Milne (2020), Class Field Theory, p. 250.
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847,
Definition 1.25 a); Zhu, Finite quadratic modules and lattices, arXiv:2110.06783.
Catalogue: nt-not-notation-v-u1-u2-and-v-u1-u2-for-subspaces-of-a-quadratic-sp. -/
def IsOrthogonalDirectSum (Q : QuadraticMap R M N) (U₁ U₂ : Submodule R M) : Prop :=
  IsCompl U₁ U₂ ∧ ∀ u₁ ∈ U₁, ∀ u₂ ∈ U₂, polar Q u₁ u₂ = 0

end CommRing

section CommSemiring

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The quadratic form `Q` represents `c` if `Q(v) = c` for some nonzero vector `v`. Milne's
standing assumption that `Q` is nondegenerate is not imposed. The zero vector is excluded, so
`Q` represents `0` exactly when `Q` is isotropic (not `QuadraticMap.Anisotropic`).
Original citation: Milne (2020), Class Field Theory, §3.
See more: Sutherland, 18.782 Introduction to Arithmetic Geometry, Lecture 9, Definition 9.3,
Definition 9.7 with Example 9.8.
Catalogue: nt-def-quadratic-form-represents-c. -/
def Represents (Q : QuadraticMap R M N) (c : N) : Prop :=
  ∃ v : M, v ≠ 0 ∧ Q v = c

end CommSemiring

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The rank of a quadratic form `Q` on `V` (the rank of the quadratic space `(V, Q)`): the rank
of the matrix `(B(eᵢ, eⱼ))` in any basis `(eᵢ)`. Here `B` is the polar form, and the rank is
defined without a basis as the rank of `v ↦ B(v, ·)`, `V → V*`. When `2 ≠ 0` this is the rank of
the symmetric form `B/2`, and for a diagonal form `a₁X₁² + ⋯ + aₙXₙ²` it is the number of
nonzero `aᵢ`. The zero form has rank `0`. Milne's `V` is finite-dimensional; on an
infinite-dimensional `V` this is Mathlib's `finrank`, which is `0` when the range is
infinite-dimensional.
Original citation: Milne (2020), Class Field Theory, p. 252.
See more: Sutherland, 18.782 Introduction to Arithmetic Geometry, Lecture 9, Definition 9.3.
Catalogue: nt-def-rank-of-a-quadratic-form. -/
noncomputable def rank (Q : QuadraticForm K V) : ℕ :=
  Module.finrank K (LinearMap.range (polarBilin Q))

end Field

end QuadraticMap

/-- A quadratic space over a field `K` of characteristic `≠ 2`: a finite-dimensional `K`-vector
space `V` with a nondegenerate quadratic form `Φ`. Since `2 ≠ 0`, `Φ(x) = φ(x, x)` for a unique
symmetric bilinear form `φ` (`QuadraticMap.associated Φ`). `φ` is nondegenerate exactly when the
polar form `2φ` is, which is the field `nondegenerate`. The zero space with the zero form is a
quadratic space.
Original citation: Milne (2020), Class Field Theory, Exercise A.
See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847,
§1.1.1, Definition 1.1; Clark, Quadratic forms, Chapter I: Witt's theory, Section 3.
Catalogue: nt-def-quadratic-space. -/
structure QuadraticSpace (K V : Type*) [Field K] [NeZero (2 : K)] [AddCommGroup V]
    [Module K V] where
  /-- The quadratic form `Φ`.
  Original citation: Milne (2020), Class Field Theory, Exercise A.
  See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847,
  §1.1.1, Definition 1.1; Clark, Quadratic forms, Chapter I: Witt's theory, Section 3.
  Catalogue: nt-def-quadratic-space. -/
  form : QuadraticForm K V
  /-- `Φ` is nondegenerate.
  Original citation: Milne (2020), Class Field Theory, Exercise A.
  See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847,
  §1.1.1, Definition 1.1; Clark, Quadratic forms, Chapter I: Witt's theory, Section 3.
  Catalogue: nt-def-quadratic-space. -/
  nondegenerate : form.PolarBilinNondegenerate
  /-- `V` is finite-dimensional.
  Original citation: Milne (2020), Class Field Theory, Exercise A.
  See more: Schulze-Pillot, Lecture Notes on Quadratic Forms and their Arithmetic, arXiv:2008.12847,
  §1.1.1, Definition 1.1; Clark, Quadratic forms, Chapter I: Witt's theory, Section 3.
  Catalogue: nt-def-quadratic-space. -/
  finiteDimensional : FiniteDimensional K V

namespace QuadraticSpace

/-- The quadratic space `(kⁿ, q)` defined by a nondegenerate quadratic form `q` in the variables
`(Xᵢ)_{i ∈ ι}`. This is the converse of taking the form `QuadraticMap.basisRepr Φ b` of a
quadratic space in a basis `b`. Milne takes `ι = Fin n`.
Original citation: Milne (2020), Class Field Theory, p. 251.
See more: Hanke, Quadratic Forms and Automorphic Forms, arXiv:1105.5759, §1.5; Sutherland, 18.782
Introduction to Arithmetic Geometry, Lecture 9.
Catalogue: nt-con-quadratic-form-associated-to-a-basis-and-the-converse-constr. -/
def ofForm {K ι : Type*} [Field K] [NeZero (2 : K)] [Finite ι] (q : QuadraticForm K (ι → K))
    (hq : q.PolarBilinNondegenerate) : QuadraticSpace K (ι → K) :=
  ⟨q, hq, inferInstance⟩

end QuadraticSpace
