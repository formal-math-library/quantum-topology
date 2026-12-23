/-
The symmetric function of a linear operator with a covector.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Algebraic
import Canon.SymmetricFunction.Schur
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The symmetric function of an operator with a covector

A set of complex subspaces has the Euler characteristic of the set of its orthogonal projectors.
An operator on a finite-dimensional space has the product of the complete functions of the sizes
of its Jordan blocks.  An operator with a covector gets the sum of `(-1) ^ dim U e(U) h(V/U)`
over the invariant subspaces `U` killed by the covector, the sum taken with Euler
characteristics.  It is multiplicative over the generalised eigenspaces and unchanged by adding a
scalar; on a nilpotent pair it is the signed Schur function of a diagram if the pair follows the
pattern of the diagram in some basis, and zero otherwise.

## Main definitions

* `SkeinStructure.PlaneCurve.subspaceChi`, `SkeinStructure.PlaneCurve.subspaceSum`.
* `SkeinStructure.PlaneCurve.elementary`, `SkeinStructure.PlaneCurve.blockProd`.
* `SkeinStructure.PlaneCurve.omega`.
-/

open Set Module
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The entries, in real and imaginary parts, of the orthogonal projector onto a subspace. -/
def subspaceCoord (W : Submodule ℂ (ι → ℂ)) : ι × ι × Bool → ℝ := fun t =>
  let W' : Submodule ℂ (EuclideanSpace ℂ ι) :=
    W.map (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap
  let p : ℂ := (W'.starProjection (EuclideanSpace.single t.2.1 1)).ofLp t.1
  if t.2.2 then p.im else p.re

/-- The Euler characteristic with compact supports of a set of subspaces, read on the projectors. -/
def subspaceChi (S : Set (Submodule ℂ (ι → ℂ))) : ℤ :=
  chi (subspaceCoord '' S)

/-- The sum of a function over a set of subspaces with respect to the Euler characteristic. -/
def subspaceSum {A : Type*} [AddCommGroup A] (S : Set (Submodule ℂ (ι → ℂ)))
    (φ : Submodule ℂ (ι → ℂ) → A) : A :=
  ∑ᶠ a : A, subspaceChi (S ∩ φ ⁻¹' {a}) • a

/-- The elementary symmetric function `e_k`, through `∑ (-1) ^ i h_i e_(k - i) = 0`. -/
def elementary : ℕ → MvPolynomial ℕ ℤ
  | 0 => 1
  | k + 1 => ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * complete ℤ ((i : ℕ) + 1) * elementary (k - i)
termination_by k => k
decreasing_by omega

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The number of Jordan blocks of size at least `k` at the eigenvalue `c`. -/
def blocksAtLeast (a : End ℂ V) (c : ℂ) (k : ℕ) : ℕ :=
  finrank ℂ (LinearMap.ker ((a - c • 1) ^ k)) - finrank ℂ (LinearMap.ker ((a - c • 1) ^ (k - 1)))

/-- The product of `g` over the sizes of the Jordan blocks. -/
def blockProd {A : Type*} [CommMonoid A] (g : ℕ → A) (a : End ℂ V) : A :=
  ∏ᶠ c : ℂ, ∏ k ∈ Finset.Icc 1 (finrank ℂ V),
    g k ^ (blocksAtLeast a c k - blocksAtLeast a c (k + 1))

open scoped Classical in
/-- The term of an invariant subspace in `omega`. -/
def omegaTerm (a : End ℂ V) (U : Submodule ℂ V) : MvPolynomial ℕ ℤ :=
  if h : U ≤ U.comap a then
    (-1) ^ finrank ℂ U * blockProd elementary (a.restrict h) *
      blockProd (fun k => complete ℤ k) (U.mapQ U a h)
  else 0

/-- The symmetric function of an operator and a covector. -/
def omega [FiniteDimensional ℂ V] (a : End ℂ V) (η : Dual ℂ V) : MvPolynomial ℕ ℤ :=
  let e := (Module.finBasis ℂ V).equivFun
  subspaceSum
    {U | U ≤ U.comap (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) ∧
      U ≤ LinearMap.ker (η ∘ₗ e.symm.toLinearMap)}
    fun U => omegaTerm (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) U

end SkeinStructure.PlaneCurve

end
