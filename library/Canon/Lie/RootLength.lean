/-
The form induced on the dual of a subalgebra by a bilinear form on a Lie algebra, and the
normalisation of an invariant form by the square length of the long roots.
-/
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Canon.Lie.Root

/-!
# Square lengths of roots

Let `L` be a Lie algebra over a field `K` and `H` a Lie subalgebra, in practice a Cartan
subalgebra of a reductive Lie algebra.  A bilinear form on `L` whose restriction to `H` is
nondegenerate induces a form on the dual of `H`, which measures the square lengths of the roots.

## Main definitions

* `LieSubalgebra.dualForm H B`: the form on the dual of `H` induced by a form `B` on `L`.
* `LieSubalgebra.IsLongRootNormalized H B`: `H` is a splitting Cartan subalgebra, `B` is a
  symmetric invariant form, and on every simple ideal the long roots have square length `2`.
-/

open Classical in
/-- The bilinear form on the dual of a module `M` induced by a bilinear form `B` on `M`: when
`x ↦ B x` is a bijection from `M` to its dual, the value on two linear forms `l = B x` and
`m = B y` is `B x y`; otherwise it is the form `0`. -/
noncomputable def LinearMap.BilinForm.dualForm {K : Type*} [CommRing K] {M : Type*}
    [AddCommGroup M] [Module K M] (B : LinearMap.BilinForm K M) :
    LinearMap.BilinForm K (Module.Dual K M) :=
  if hB : Function.Bijective B then
    B.compl₁₂ (LinearEquiv.ofBijective B hB).symm.toLinearMap
      (LinearEquiv.ofBijective B hB).symm.toLinearMap
  else 0

namespace LieSubalgebra

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L)

/-- The bilinear form on the dual of the subalgebra `H` induced by a bilinear form `B` on the
Lie algebra `L`: the dual form of the restriction of `B` to `H`, whose value on two linear forms
`l = B x` and `m = B y`, for `x`, `y` in `H`, is `B x y`.  For a Cartan subalgebra `H` of a
reductive Lie algebra and a nondegenerate invariant symmetric form `B` this is the form `(·, ·)`
in which the square lengths `(α, α)` of the roots are measured.

See more: standard textbooks
Convention: the form `0` when the restriction of `B` to `H` does not identify `H` with its dual. -/
noncomputable def dualForm (B : LinearMap.BilinForm K L) :
    LinearMap.BilinForm K (Module.Dual K H) :=
  LinearMap.BilinForm.dualForm (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))

/-- The bilinear form `B` on the Lie algebra `L` is a symmetric invariant form **normalised so
that long roots have square length `2`** on each simple ideal, with respect to the splitting
Cartan subalgebra `H`, over a field of characteristic zero: `H` is a Cartan subalgebra of `L`
and is splitting, that is, every element of `H` acts on `L` by a triangularisable endomorphism,
which holds for every Cartan subalgebra when `L` is finite-dimensional over an algebraically
closed field; the form `B` is symmetric and invariant, `B ⁅x, y⁆ z = -B y ⁅x, z⁆`; and if `I` is
a simple ideal of `L` and `β` is a long root of `I`, that is, a root of `I` such that every root
`γ` of `I` has square length `(γ, γ) = r (β, β)` for a rational number `r ≤ 1`, then
`(β, β) = 2`.  The square lengths are taken in the form `H.dualForm B` on the dual of `H`.  For
a simple Lie algebra `L` the only simple ideal is `L` itself, and the condition is `(β, β) = 2`
for the long roots `β` of `L`.

See more: kirillov-jr-lie-groups-lie-algebras p.123 -/
def IsLongRootNormalized [CharZero K] (B : LinearMap.BilinForm K L) : Prop :=
  H.IsCartanSubalgebra ∧ LieModule.IsTriangularizable K H L ∧ B.IsSymm ∧ B.lieInvariant L ∧
    ∀ I : LieIdeal K L, LieAlgebra.IsSimple K I → ∀ β, H.IsRootOf I β →
      (∀ γ, H.IsRootOf I γ → ∃ r : ℚ, r ≤ 1 ∧ H.dualForm B γ γ = r * H.dualForm B β β) →
        H.dualForm B β β = 2

end LieSubalgebra
