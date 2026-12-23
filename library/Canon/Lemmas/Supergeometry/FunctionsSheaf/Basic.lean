import Canon.Lemmas.Supergeometry.FunctionsSheaf.Complete

/-!
# The trivial family of rank one

The functions on a supermanifold form a family of topological vector spaces over it, with the
topology of uniform convergence on compact sets of all derivatives of all coefficients.

## Main definitions

* `Supermanifold.functionsSheaf`: the family.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace Supermanifold

/-- The trivial family of rank `1|0` over `S`: the functions themselves. -/
def functionsSheaf (S : Supermanifold.{u}) : ModuleSheaf S :=
  let _ : ∀ U, TopologicalSpace (S.functions U) := functionsTopology S
  have : ∀ U, IsTopologicalAddGroup (S.functions U) := isTopologicalAddGroup_functions
  { sections := fun U => S.functions U
    module := fun _ => Semiring.toModule
    realModule := fun _ => Algebra.toModule
    isScalarTower := fun _ => IsScalarTower.right
    uniformSpace := fun U => IsTopologicalAddGroup.rightUniformSpace (S.functions U)
    isUniformAddGroup := fun _ => isUniformAddGroup_of_addCommGroup
    completeSpace := completeSpace_functions
    t2Space := t2Space_functions
    locallyConvexSpace := locallyConvexSpace_functions
    continuousRealSMul := continuousSMul_functions
    continuous_smul := continuous_mul_functions
    parity := fun U => (S.functions U).parity.toLinearMap
    parity_parity := fun U => (S.functions U).parity_parity
    parity_smul := fun U => map_mul (S.functions U).parity
    continuous_parity := continuous_parity_functions
    restrict := fun h => (S.restrict h).toAlgHom.toLinearMap
    restrict_refl := S.restrict_refl
    restrict_restrict := S.restrict_restrict
    restrict_smul := fun h => map_mul (S.restrict h).toAlgHom
    restrict_parity := fun h => (S.restrict h).map_parity
    continuous_restrict := continuous_restrict_functions
    glue := S.glue
    isInducing_restrict := isInducing_restrict_functions }

end Supermanifold

end
