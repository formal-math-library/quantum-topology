import Canon.Lemmas.SatakeTheory.Package.DerivedGeometry.SmoothCrystals.Transport
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Taylor expansions in several variables

An expansion of a function of several variables in an algebra `R` along a point `h` writes it as a
combination of products of values at `h` of differential operators of the variables. A product of
maps of finite order has one, and any two give the same combination in every multilinear setting,
so the transport of multilinear maps between infinitesimally close points can be computed from
any expansion.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.IsExpansion`: expansions.
-/

noncomputable section

universe u

open TensorProduct

namespace SatakePackage.DerivedGeometry.SmoothCrystals

variable {k R B : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing B]

/-- `(c, P)` expands `F` along `h`: `F r = ∑ i, c i * ∏ a, h (P i a (r a))`. -/
def IsExpansion {ι : Type*} [Fintype ι] {σ : Type*} [Fintype σ] (h : R → B) (F : (ι → R) → B)
    (c : σ → B) (P : σ → ι → operators k R R) : Prop :=
  ∀ r, F r = ∑ i, c i * ∏ a, h ((P i a).1 (r a))

/-- The composite of two operators of finite order. -/
def composeOperators (P Q : operators k R R) : operators k R R :=
  composeRight k R (toDifferentialOperator k R Q) P

@[simp]
theorem composeOperators_apply (P Q : operators k R R) (r : R) :
    (composeOperators P Q).1 r = P.1 (Q.1 r) :=
  rfl

end SatakePackage.DerivedGeometry.SmoothCrystals
