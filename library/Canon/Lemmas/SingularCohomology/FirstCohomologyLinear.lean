/-
First singular cohomology and the fundamental group: the linear form.
-/
import Canon.Lemmas.SingularCohomology.FirstCohomology
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.Hom

/-!
# Singular one-cocycles with values in a module

For a ring `R` and an `R`-module `A`, the singular `1`-cocycles and `1`-coboundaries of a space
`X` with values in `A` are submodules of the module of functions on singular `1`-simplices, and
for a path-connected `X` the quotient is `R`-linearly isomorphic to the module of homomorphisms
from the fundamental group to `A`.  The isomorphism is also given for any two submodules that
are equal to the cocycles and the coboundaries, so that it applies to a cohomology module
defined as such a quotient.

## Main definitions

* `SingularCochain.oneCocyclesSubmodule R X A`, `SingularCochain.oneCoboundariesSubmodule R X A`.
* `SingularCochain.firstCohomologyLinearEquivHom R A x`: cocycles modulo coboundaries are
  linearly isomorphic to homomorphisms on the fundamental group at `x`.
* `SingularCochain.firstCohomologyLinearEquivHomOfEq R A x Z B hZ hB`: the same for submodules
  `Z`, `B` equal to the cocycles and the coboundaries.
-/

open CategoryTheory Simplicial Opposite SingularSimplex

universe u

namespace SingularCochain

variable (R : Type*) [Ring R] (X : Type u) [TopologicalSpace X] (A : Type*) [AddCommGroup A]
  [Module R A]

/-- The singular `1`-cocycles of `X` with values in an `R`-module `A`, as a submodule of the
module of functions on singular `1`-simplices. -/
def oneCocyclesSubmodule : Submodule R ((TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A) where
  toAddSubmonoid := (oneCocycles X A).toAddSubmonoid
  smul_mem' := fun r φ hφ s => by
    have h := hφ s
    simp only [Pi.smul_apply]
    rw [← smul_sub, ← smul_add, h, smul_zero]

/-- The singular `1`-coboundaries of `X` with values in an `R`-module `A`, as a submodule of the
module of functions on singular `1`-simplices. -/
def oneCoboundariesSubmodule : Submodule R ((TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A) where
  toAddSubmonoid := (oneCoboundaries X A).toAddSubmonoid
  smul_mem' := by
    rintro r φ ⟨ψ, hψ⟩
    refine ⟨r • ψ, fun e => ?_⟩
    simp only [Pi.smul_apply, hψ e, smul_sub]

variable {X A}

/-- Membership in the submodule of `1`-cocycles. -/
theorem mem_oneCocyclesSubmodule {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A} :
    φ ∈ oneCocyclesSubmodule R X A ↔ φ ∈ oneCocycles X A := Iff.rfl

/-- Membership in the submodule of `1`-coboundaries. -/
theorem mem_oneCoboundariesSubmodule {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A} :
    φ ∈ oneCoboundariesSubmodule R X A ↔ φ ∈ oneCoboundaries X A := Iff.rfl

variable (A)

/-- Restriction of singular `1`-cocycles to loops at `x`, as an `R`-linear map from the module
of cocycles to the module of homomorphisms from the fundamental group to `A`. -/
noncomputable def loopHomLinearMap (x : X) :
    oneCocyclesSubmodule R X A →ₗ[R] (Additive (FundamentalGroup X x) →+ A) where
  toFun φ := loopHom x ⟨φ.1, φ.2⟩
  map_add' φ ψ := (loopHomAddHom A x).map_add ⟨φ.1, φ.2⟩ ⟨ψ.1, ψ.2⟩
  map_smul' r φ := by
    refine AddMonoidHom.ext fun p => ?_
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p.toMul)
    have hp : p = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
      rw [hγ]
      rfl
    rw [hp]
    rfl

/-- The linear restriction map evaluated on the class of a loop. -/
theorem loopHomLinearMap_apply (x : X) (φ : oneCocyclesSubmodule R X A) (γ : Path x x) :
    loopHomLinearMap R A x φ
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      φ.1 (ofPath γ) := rfl

variable [PathConnectedSpace X]

/-- On a path-connected space the linear restriction map to loops is surjective. -/
theorem loopHomLinearMap_surjective (x : X) : Function.Surjective (loopHomLinearMap R A x) :=
  fun f => ⟨⟨homCochain x f, homCochain_mem_oneCocycles x f⟩, loopHom_homCochain x f⟩

/-- On a path-connected space the kernel of the linear restriction map to loops consists of the
coboundaries. -/
theorem ker_loopHomLinearMap (x : X) :
    LinearMap.ker (loopHomLinearMap R A x) =
      (oneCoboundariesSubmodule R X A).submoduleOf (oneCocyclesSubmodule R X A) := by
  ext φ
  rw [LinearMap.mem_ker]
  change _ ↔ φ.1 ∈ oneCoboundaries X A
  exact ⟨mem_oneCoboundaries_of_loopHom_eq_zero x ⟨φ.1, φ.2⟩,
    loopHom_eq_zero_of_mem_oneCoboundaries x ⟨φ.1, φ.2⟩⟩

/-- **First singular cohomology and the fundamental group, linear form.**  For a path-connected
space `X` with base point `x` and an `R`-module `A`, the module of singular `1`-cocycles with
values in `A` modulo the coboundaries is `R`-linearly isomorphic to the module of homomorphisms
from the fundamental group of `X` at `x` to `A`. -/
noncomputable def firstCohomologyLinearEquivHom (x : X) :
    (oneCocyclesSubmodule R X A ⧸
        (oneCoboundariesSubmodule R X A).submoduleOf (oneCocyclesSubmodule R X A)) ≃ₗ[R]
      (Additive (FundamentalGroup X x) →+ A) :=
  (Submodule.quotEquivOfEq _ _ (ker_loopHomLinearMap R A x).symm).trans
    ((loopHomLinearMap R A x).quotKerEquivOfSurjective (loopHomLinearMap_surjective R A x))

/-- The linear isomorphism sends the class of a cocycle `φ` to the homomorphism whose value on
the class of a loop `γ` is `φ` of the simplex of `γ`. -/
theorem firstCohomologyLinearEquivHom_apply (x : X) (φ : oneCocyclesSubmodule R X A)
    (γ : Path x x) :
    firstCohomologyLinearEquivHom R A x (Submodule.Quotient.mk φ)
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      φ.1 (ofPath γ) := rfl

/-- The same isomorphism for any pair of submodules of cochains that are known to be the
cocycles and the coboundaries. -/
noncomputable def firstCohomologyLinearEquivHomOfEq (x : X)
    (Z B : Submodule R ((TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A))
    (hZ : Z = oneCocyclesSubmodule R X A) (hB : B = oneCoboundariesSubmodule R X A) :
    (Z ⧸ B.submoduleOf Z) ≃ₗ[R] (Additive (FundamentalGroup X x) →+ A) :=
  (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq Z _ hZ) (by
    subst hZ hB
    ext φ
    simp [Submodule.submoduleOf])).trans (firstCohomologyLinearEquivHom R A x)

end SingularCochain
