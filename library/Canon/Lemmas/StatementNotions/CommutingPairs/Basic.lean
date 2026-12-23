import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Forms on a flag variety with values in functions on commuting pairs

Let `L` be a Lie algebra with root vectors `e`, `f`, and let `a`, `b` be elements of `L` with
coefficients in a commutative ring `Q`.  The forms on the flag variety of `L` with values in `Q`,
together with Koszul variables for the condition that `a` and `b` lie in the Borel subalgebra, are
an exterior algebra in three families of odd variables.  It has an odd derivation.  If `a` and `b`
commute, the product of the Euler factors is closed; it represents the Euler class.

## Main definitions

* `StatementNotions.CommutingPairs.TriangularBasis`: root vectors of a Lie algebra.
* `StatementNotions.CommutingPairs.Forms`: the exterior algebra.
* `StatementNotions.CommutingPairs.IsDifferential`: the odd derivation.
* `StatementNotions.CommutingPairs.TriangularBasis.eulerFactor`: the Euler factors.
-/

open TensorProduct

noncomputable section

namespace StatementNotions.CommutingPairs

/-- *Root vectors* of a Lie algebra `L`.  The `e` span a complement of a subalgebra `B`, the common
kernel of the coordinates `ξ`, and the `f` span a subalgebra of `B`.  The indices are ordered by
height, so the elements of `B` do not raise the index of an `e`.  The permanent is, up to sign, the
product of the Euler number of the flag variety and of the heights of the coroots. -/
structure TriangularBasis (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (n : ℕ) where
  /-- The root vectors outside of `B`. -/
  e : Fin n → L
  /-- The root vectors in `B`. -/
  f : Fin n → L
  /-- The coordinates with respect to the `e`. -/
  ξ : Fin n → Module.Dual K L
  /-- The structure constants of the `f`. -/
  c : Fin n → Fin n → Fin n → K
  ξ_e : ∀ i j, ξ i (e j) = if i = j then 1 else 0
  ξ_f : ∀ i j, ξ i (f j) = 0
  lie_f : ∀ i j, ⁅f i, f j⁆ = ∑ k, c i j k • f k
  c_left : ∀ i j, c i j i = 0
  c_right : ∀ i j, c i j j = 0
  ξ_lie : ∀ x y, (∀ i, ξ i x = 0) → (∀ i, ξ i y = 0) → ∀ i, ξ i ⁅x, y⁆ = 0
  ξ_lie_e : ∀ x, (∀ i, ξ i x = 0) → ∀ i j, j < i → ξ i ⁅x, e j⁆ = 0
  ξ_lie_f_e : ∀ i j, ξ i ⁅f j, e i⁆ = 0
  ξ_lie_self : ∀ i j, ξ i ⁅f j, e j⁆ = 0
  ξ_lie_lie : ∀ i j k, j ≠ k → ξ i ⁅⁅f j, e k⁆ - ∑ l, ξ l ⁅f j, e k⁆ • e l, e i⁆ = 0
  permanent_ne_zero : Matrix.permanent (fun i j ↦ ξ i ⁅⁅f j, e j⁆, e i⁆) ≠ 0

section Forms

variable (K Q : Type*) [Field K] [CommRing Q] [Algebra K Q] (n : ℕ)

/-- The exterior algebra over `Q` in three families of `n` odd variables. -/
abbrev Forms : Type _ :=
  ExteriorAlgebra K (Fin 3 × Fin n → K) ⊗[K] Q

variable {n}

/-- The odd variable number `i` of the family `p`. -/
def oddVar (p : Fin 3) (i : Fin n) : Forms K Q n :=
  ExteriorAlgebra.ι K (Pi.single (p, i) 1) ⊗ₜ[K] 1

variable (n)

/-- The automorphism that changes the signs of the odd variables. -/
def parity : Forms K Q n →ₐ[K] Forms K Q n :=
  Algebra.TensorProduct.map CliffordAlgebra.involute (AlgHom.id K Q)

end Forms

variable {K L Q : Type*} [Field K] [LieRing L] [LieAlgebra K L] [CommRing Q] [Algebra K Q] {n : ℕ}

/-- The value in `Q` of a linear form on an element of `L` with coefficients in `Q`. -/
def value (ξ : Module.Dual K L) (a : Q ⊗[K] L) : Q :=
  TensorProduct.rid K Q (ξ.lTensor Q a)

/-- The *differential* of the forms, for derivations `d` of `Q` by which the `f` act.  The family
`0` consists of the one-forms dual to the `f`, the families `1` and `2` are Koszul variables for
the coordinates of `b` and `a` with respect to the `e`. -/
structure IsDifferential (T : TriangularBasis K L n) (d : Fin n → Derivation K Q Q)
    (a b : Q ⊗[K] L) (D : Forms K Q n →ₗ[K] Forms K Q n) : Prop where
  map_mul : ∀ u v, D (u * v) = D u * v + parity K Q n u * D v
  map_coeff : ∀ q, D (1 ⊗ₜ q) = ∑ i, oddVar K Q 0 i * 1 ⊗ₜ d i q
  map_zero : ∀ k, D (oddVar K Q 0 k) =
    -((2 : K)⁻¹ • ∑ i, ∑ j, T.c i j k • (oddVar K Q 0 i * oddVar K Q 0 j))
  map_one : ∀ i, D (oddVar K Q 1 i) = 1 ⊗ₜ value (T.ξ i) b -
    ∑ g, ∑ j, T.ξ i ⁅T.f g, T.e j⁆ • (oddVar K Q 0 g * oddVar K Q 1 j)
  map_two : ∀ i, D (oddVar K Q 2 i) = 1 ⊗ₜ value (T.ξ i) a -
    ∑ g, ∑ j, T.ξ i ⁅T.f g, T.e j⁆ • (oddVar K Q 0 g * oddVar K Q 2 j)

namespace TriangularBasis

/-- The projection to `B` along the `e`. -/
def proj (T : TriangularBasis K L n) : L →ₗ[K] L :=
  LinearMap.id - ∑ i, (T.ξ i).smulRight (T.e i)

/-- The factors of the Euler class of the flag variety for the pair `a`, `b`. -/
def eulerFactor (T : TriangularBasis K L n) (a b : Q ⊗[K] L) (i : Fin n) : Forms K Q n :=
  ∑ j, 1 ⊗ₜ value (T.ξ i ∘ₗ LieAlgebra.ad K L (T.e j)) a * oddVar K Q 1 j -
    ∑ j, 1 ⊗ₜ value (T.ξ i ∘ₗ LieAlgebra.ad K L (T.e j) ∘ₗ T.proj) b * oddVar K Q 2 j -
    ∑ g, ∑ k, ∑ j, T.ξ i ⁅T.proj ⁅T.f g, T.e k⁆, T.e j⁆ •
      (oddVar K Q 0 g * oddVar K Q 1 k * oddVar K Q 2 j)

end TriangularBasis

end StatementNotions.CommutingPairs
