/-
Values of first singular cohomology: simply connected spaces and the circle.
-/
import Canon.Lemmas.SingularCohomology.FirstCohomologyLinear
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# First singular cohomology of simply connected spaces and of the circle

Consequences of the identification of singular `1`-cocycles modulo coboundaries with
homomorphisms on the fundamental group: the quotient vanishes for a simply connected space and
is the coefficient module for the circle, where the isomorphism is evaluation on the loop that
runs once counterclockwise.  All statements take the cocycles and coboundaries as any two
submodules equal to `SingularCochain.oneCocyclesSubmodule` and
`SingularCochain.oneCoboundariesSubmodule`.
-/

open CategoryTheory Simplicial Opposite SingularSimplex

universe u

namespace SingularCochain

variable (R : Type*) [Ring R] {X : Type u} [TopologicalSpace X] (A : Type*) [AddCommGroup A]
  [Module R A]

/-- Homomorphisms to `A` out of two isomorphic groups form linearly isomorphic modules. -/
def homLinearEquivOfMulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (Additive G →+ A) ≃ₗ[R] (Additive H →+ A) where
  toFun f := f.comp (MonoidHom.toAdditive e.symm.toMonoidHom)
  invFun f := f.comp (MonoidHom.toAdditive e.toMonoidHom)
  map_add' f g := rfl
  map_smul' r f := rfl
  left_inv f := by
    refine AddMonoidHom.ext fun p => ?_
    change f (Additive.ofMul (e.symm (e p.toMul))) = f p
    rw [MulEquiv.symm_apply_apply]
    rfl
  right_inv f := by
    refine AddMonoidHom.ext fun p => ?_
    change f (Additive.ofMul (e (e.symm p.toMul))) = f p
    rw [MulEquiv.apply_symm_apply]
    rfl

/-- Homomorphisms from the infinite cyclic group to `A` are given by the image of the
generator. -/
def homMultiplicativeIntLinearEquiv : (Additive (Multiplicative ℤ) →+ A) ≃ₗ[R] A where
  toFun f := f (Additive.ofMul (Multiplicative.ofAdd 1))
  invFun a := (zmultiplesAddHom A a).comp (AddEquiv.additiveMultiplicative ℤ).toAddMonoidHom
  map_add' f g := rfl
  map_smul' r f := rfl
  left_inv f := by
    refine AddMonoidHom.ext fun p => ?_
    change (p.toMul.toAdd : ℤ) • f (Additive.ofMul (Multiplicative.ofAdd 1)) = f p
    rw [← map_zsmul]
    congr 1
    change Additive.ofMul (Multiplicative.ofAdd ((p.toMul.toAdd : ℤ) • (1 : ℤ))) = p
    simp
  right_inv a := by
    change (1 : ℤ) • a = a
    exact one_zsmul a

variable {A}

/-- For a path-connected space whose fundamental group at `x` is isomorphic to a group `G`, the
singular `1`-cocycles with values in `A` modulo the coboundaries are linearly isomorphic to the
homomorphisms from `G` to `A`.  The cocycles and coboundaries enter as any two submodules `Z`
and `B` equal to them. -/
noncomputable def firstCohomologyLinearEquivOfMulEquiv [PathConnectedSpace X] (x : X)
    {G : Type*} [Group G] (e : FundamentalGroup X x ≃* G)
    (Z B : Submodule R ((TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A))
    (hZ : Z = oneCocyclesSubmodule R X A) (hB : B = oneCoboundariesSubmodule R X A) :
    (Z ⧸ B.submoduleOf Z) ≃ₗ[R] (Additive G →+ A) :=
  (firstCohomologyLinearEquivHomOfEq R A x Z B hZ hB).trans (homLinearEquivOfMulEquiv R A e)

/-- On a simply connected space every singular `1`-cocycle is a coboundary: the first
cohomology, with any coefficients, is zero. -/
theorem subsingleton_firstCohomology_of_simplyConnected [SimplyConnectedSpace X]
    (Z B : Submodule R ((TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A))
    (hZ : Z = oneCocyclesSubmodule R X A) (hB : B = oneCoboundariesSubmodule R X A) :
    Subsingleton (Z ⧸ B.submoduleOf Z) := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have h : Subsingleton (Additive (FundamentalGroup X x) →+ A) := by
    refine ⟨fun f g => AddMonoidHom.ext fun p => ?_⟩
    have hp : p = 0 := by
      have : Subsingleton (Path.Homotopic.Quotient x x) := inferInstance
      exact Subsingleton.elim (α := Path.Homotopic.Quotient x x) _ _
    rw [hp, map_zero, map_zero]
  exact (firstCohomologyLinearEquivHomOfEq R A x Z B hZ hB).toEquiv.subsingleton

/-- The first cohomology of the circle with coefficients in `A` is `A`: the singular
`1`-cocycles of the unit circle with values in `A`, modulo the coboundaries, are linearly
isomorphic to `A`.  The cocycles and coboundaries enter as any two submodules `Z` and `B` equal
to them. -/
noncomputable def circleFirstCohomologyLinearEquiv
    (Z B : Submodule R ((TopCat.toSSet.obj (TopCat.of Circle)) _⦋1⦌ → A))
    (hZ : Z = oneCocyclesSubmodule R Circle A) (hB : B = oneCoboundariesSubmodule R Circle A) :
    (Z ⧸ B.submoduleOf Z) ≃ₗ[R] A :=
  (firstCohomologyLinearEquivOfMulEquiv R (Circle.exp 0)
    (Circle.fundamentalGroupEquiv (Circle.exp 0)) Z B hZ hB).trans
      (homMultiplicativeIntLinearEquiv R A)

/-- The isomorphism of the first cohomology of the circle with `A` is evaluation on the loop
that runs once counterclockwise around the circle. -/
theorem circleFirstCohomologyLinearEquiv_mk
    (Z B : Submodule R ((TopCat.toSSet.obj (TopCat.of Circle)) _⦋1⦌ → A))
    (hZ : Z = oneCocyclesSubmodule R Circle A) (hB : B = oneCoboundariesSubmodule R Circle A)
    (φ : Z) :
    circleFirstCohomologyLinearEquiv R Z B hZ hB (Submodule.Quotient.mk φ) =
      φ.1 (ofPath (Circle.loop 0 1)) := by
  subst hZ hB
  have h : (Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd 1) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)) := by
    rw [MulEquiv.symm_apply_eq, Circle.fundamentalGroupEquiv_loop]
  change loopHom (Circle.exp 0) ⟨φ.1, φ.2⟩ (Additive.ofMul
    ((Circle.fundamentalGroupEquiv (Circle.exp 0)).symm (Multiplicative.ofAdd 1))) = _
  rw [h]
  rfl

end SingularCochain
