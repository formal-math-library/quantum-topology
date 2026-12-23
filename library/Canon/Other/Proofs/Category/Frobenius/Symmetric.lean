import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Symmetric Frobenius algebras, separable algebras and fully dualizable algebras

We work with an associative unital algebra `A` over a commutative ring `k`.

* A Frobenius structure on `A` is a functional `λ` (the counit) together with a central tensor
  `e ∈ A ⊗ A` (the copairing) that is dual to it: `FrobeniusTriple`.
* `A` is separable if some central tensor multiplies to `1`: `IsSeparableAlgebra`. For commutative
  algebras this is the property that Mathlib calls formally unramified, under finiteness hypotheses;
  it is not `Algebra.IsSeparable`, which concerns minimal polynomials.
* `A` is fully dualizable if it is separable and finitely generated projective as a module:
  `IsFullyDualizableAlgebra`.
* A tensor is bicentral if it is central in both directions at once (`IsBicentralTensor`). A
  copairing is inverse to a bilinear form if the two snake identities hold (`IsInverseCopairing`).
* A trace on `A` is a linear functional `l`; it can be symmetric (`IsSymmetricTrace`) and
  non-degenerate, which says that its pairing `(x, y) ↦ l (x * y)` (`tracePairing`), read as a map
  from `A` to its dual, is bijective.
-/

open scoped TensorProduct

namespace Canon

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- A tensor `e = ∑ xᵢ ⊗ yᵢ` of `A ⊗ A` is central if left multiplication of the first factor by
any `w` has the same effect on it as right multiplication of the second factor by `w`, that is
`∑ (w * xᵢ) ⊗ yᵢ = ∑ xᵢ ⊗ (yᵢ * w)`. The products below are taken in the algebra `A ⊗ A`.

-/
def IsCentralTensor (e : A ⊗[k] A) : Prop :=
  ∀ w : A, (w ⊗ₜ[k] (1 : A)) * e = e * ((1 : A) ⊗ₜ[k] w)

/-- A tensor `e = ∑ xᵢ ⊗ yᵢ` of `A ⊗ A` is bicentral if `∑ (w * xᵢ * z) ⊗ yᵢ` and
`∑ xᵢ ⊗ (z * yᵢ * w)` are equal for all `w` and `z`. The case `z = 1` is centrality.

-/
def IsBicentralTensor (e : A ⊗[k] A) : Prop :=
  ∀ w z : A, (w ⊗ₜ[k] (1 : A)) * e * (z ⊗ₜ[k] (1 : A)) =
    ((1 : A) ⊗ₜ[k] z) * e * ((1 : A) ⊗ₜ[k] w)

variable {k}

/-- A tensor `e = ∑ xᵢ ⊗ yᵢ` of `M ⊗ M` is the copairing inverse to a bilinear form `b` on `M` if
`∑ b x xᵢ • yᵢ = x` and `∑ b yᵢ x • xᵢ = x` for every `x`; these are the two snake identities.


-/
def IsInverseCopairing {M : Type*} [AddCommMonoid M] [Module k M] (b : M →ₗ[k] M →ₗ[k] k)
    (e : M ⊗[k] M) : Prop :=
  (∀ x, TensorProduct.lid k M ((b x).rTensor M e) = x) ∧
    ∀ x, TensorProduct.rid k M ((b.flip x).lTensor M e) = x

variable (k A)

/-- A Frobenius algebra structure on the algebra `A`, as a triple `(A, counit, copairing)`: a
linear functional and a central tensor `∑ xᵢ ⊗ yᵢ` such that `∑ counit xᵢ • yᵢ = 1` and
`∑ counit yᵢ • xᵢ = 1`.

-/
structure FrobeniusTriple where
  /-- The functional of the Frobenius algebra; it is the counit of the coproduct
  `a ↦ (a ⊗ 1) * copairing`. -/
  counit : A →ₗ[k] k
  /-- The copairing, a tensor in `A ⊗ A`. -/
  copairing : A ⊗[k] A
  /-- The copairing is central. -/
  central : IsCentralTensor k copairing
  /-- Applying the counit to the first factor of the copairing gives the unit. -/
  counit_left : TensorProduct.lid k A (counit.rTensor A copairing) = 1
  /-- Applying the counit to the second factor of the copairing gives the unit. -/
  counit_right : TensorProduct.rid k A (counit.lTensor A copairing) = 1

/-- An algebra is separable if it has a central tensor `∑ xᵢ ⊗ yᵢ` with `∑ xᵢ * yᵢ = 1`.

-/
def IsSeparableAlgebra : Prop :=
  ∃ e : A ⊗[k] A, IsCentralTensor k e ∧ LinearMap.mul' k A e = 1

/-- An algebra is fully dualizable if it is separable and, as a module over the ground ring,
finitely generated and projective.

-/
def IsFullyDualizableAlgebra : Prop :=
  IsSeparableAlgebra k A ∧ Module.Finite k A ∧ Module.Projective k A

variable {k A}

/-- A linear functional `l` on an algebra is symmetric, or trace-like, if `l (x * y) = l (y * x)`
for all `x` and `y`.

-/
def IsSymmetricTrace (l : A →ₗ[k] k) : Prop :=
  ∀ x y : A, l (x * y) = l (y * x)

/-- The bilinear form `(x, y) ↦ l (x * y)` of a linear functional `l` on an algebra.

-/
def tracePairing (l : A →ₗ[k] k) : A →ₗ[k] A →ₗ[k] k :=
  (LinearMap.mul k A).compr₂ l

/-- A Frobenius algebra is symmetric if its counit is a symmetric trace.

-/
def FrobeniusTriple.IsSymmetric (F : FrobeniusTriple k A) : Prop :=
  IsSymmetricTrace F.counit

end Canon
