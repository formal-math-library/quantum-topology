import Canon.GradedModule.Restriction
import Canon.GradedObject.ModuleCat

/-!
# Finite dimension of graded modules and of graded vector spaces

A graded module over a graded algebra over a field `k` has two descriptions as a graded vector
space: it is a vector space with a decomposition, and its homogeneous components form a family of
vector spaces.  Finite dimension is the same condition in both.

## Main definitions

* `SharedLemmasB.component`: a homogeneous component, as a subspace over the ground field.
* `SharedLemmasB.components`: the family of the homogeneous components, a graded vector space.

## Main results

* `SharedLemmasB.isFiniteDimensional_components_iff`: the graded module has finite dimension exactly
  when the family of its components has.
-/

open CategoryTheory

open scoped DirectSum

universe u

namespace SharedLemmasB

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- The homogeneous component of degree `n` of a graded module, as a subspace over the ground
field. -/
def component (M : GradedModuleCatB 𝒜) (n : ℤ) : Submodule k (RestrictScalars k A M.carrier) where
  toAddSubmonoid := (M.deg n).toAddSubmonoid
  smul_mem' r x hx := by
    have h := M.smul_mem (SetLike.algebraMap_mem_graded 𝒜 r) hx
    rwa [zero_add] at h

/-- The homogeneous components of a graded module, as a graded vector space over the ground
field. -/
def components (M : GradedModuleCatB 𝒜) : GradedObject ℤ (ModuleCat.{u} k) :=
  fun n => @ModuleCat.of k _ (component M n) (component M n).addCommGroup _

/-- A graded module over a graded algebra over a field has finite dimension exactly when the graded
vector space of its homogeneous components has. -/
theorem isFiniteDimensional_components_iff (M : GradedModuleCatB 𝒜) :
    GradedObject.isFiniteDimensional ℤ k (components M) ↔
      GradedModuleCatB.isFiniteDimensional k 𝒜 M :=
  Module.Finite.equiv_iff (LinearEquiv.ofBijective (DirectSum.coeLinearMap (component M))
    M.isInternal)

end SharedLemmasB
