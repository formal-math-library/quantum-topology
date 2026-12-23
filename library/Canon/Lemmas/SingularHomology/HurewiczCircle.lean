import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.FundamentalGroup.Product

/-!
# The first singular homology group of the torus and of products with the circle

Consequences of the Hurewicz theorem in degree one:

* `Hurewicz.homologyOneLinearEquivOfMulEquiv`: for a path-connected space `X` whose fundamental
  group is isomorphic to a commutative group `G`, the group `H₁(X; ℤ)` is `G` written
  additively.
* `Hurewicz.homologyOneTorusLinearEquiv`: `H₁` of the torus is free abelian of rank two.
* `Hurewicz.homologyOneCircleProdEquiv`: `H₁` of the product of the circle with a simply
  connected space is free of rank one.

Throughout, `H₁(X; A₀)` is Mathlib's
`((AlgebraicTopology.singularHomologyFunctor (ModuleCat R) 1).obj A₀).obj (TopCat.of X)` for a
free `R`-module of rank one `A₀` given with a linear equivalence `φ : A₀ ≃ₗ[R] R`.
-/

universe v u

open CategoryTheory

namespace Hurewicz

section

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {B₀ : ModuleCat.{u} ℤ}
  (ψ : B₀ ≃ₗ[ℤ] ℤ)

/-- If the fundamental group of a path-connected space `X` is isomorphic to a commutative group
`G`, then `H₁(X; ℤ)` is `G` written additively. -/
noncomputable def homologyOneLinearEquivOfMulEquiv {x : X} {G : Type*} [CommGroup G]
    (e : FundamentalGroup X x ≃* G) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj B₀).obj
      (TopCat.of X)) ≃ₗ[ℤ] Additive G :=
  ((hurewiczAddEquiv ψ x).symm.trans (MulEquiv.toAdditive
    (e.abelianizationCongr.trans Abelianization.equivOfComm.symm))).toIntLinearEquiv

end

/-- The first singular homology group of the torus is free abelian of rank two. -/
noncomputable def homologyOneTorusLinearEquiv {B₀ : ModuleCat.{0} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀).obj
      (TopCat.of (Circle × Circle))) ≃ₗ[ℤ] ℤ × ℤ :=
  (homologyOneLinearEquivOfMulEquiv ψ ((FundamentalGroup.prodMulEquiv (1 : Circle)
    (1 : Circle)).trans ((Circle.fundamentalGroupEquiv 1).prodCongr
      (Circle.fundamentalGroupEquiv 1)))).trans
    ((AddEquiv.prodAdditive (G := Multiplicative ℤ) (H := Multiplicative ℤ)).trans
      ((AddEquiv.additiveMultiplicative (G := ℤ)).prodCongr
        (AddEquiv.additiveMultiplicative (G := ℤ)))).toIntLinearEquiv

/-- The first singular homology of the product of the circle with a simply connected space,
with coefficients in a free module of rank one over `R`, is free of rank one. -/
noncomputable def homologyOneCircleProdEquiv {R : Type v} [CommRing R] {Y : Type u}
    [TopologicalSpace Y] [SimplyConnectedSpace Y] {A₀ : ModuleCat.{max u v} R} (φ : A₀ ≃ₗ[R] R)
    (y : Y) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{max u v} R) 1).obj A₀).obj
      (TopCat.of (Circle × Y))) ≃ₗ[R] R :=
  homologyOneEquivOfMulEquivInt φ ((1 : Circle), y)
    ((FundamentalGroup.fstMulEquiv (1 : Circle) y).trans (Circle.fundamentalGroupEquiv 1))

end Hurewicz
