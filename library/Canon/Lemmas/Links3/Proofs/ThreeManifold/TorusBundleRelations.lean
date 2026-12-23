import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Bundle
import Canon.Published3.Manifold3.TorusBundleGroup

/-!
# The relations of the group of a torus bundle

Elements `x`, `y` and `t` of a group satisfy the relations `LowDimensionalTopology.Sol.BundleRelations A`
exactly when the relators of the torus bundle with the transposed monodromy vanish at them.

## Main statement

* `Published3.Links.TorusBundle.bundleRelations_iff`
-/

namespace Published3.Links.TorusBundle

open Matrix

/-- The relations, in which the columns of `A` are the images of the two generators of the fibre,
are the relators of the matrix whose rows are these images. -/
theorem bundleRelations_iff {H : Type*} [Group H] (A : Matrix (Fin 2) (Fin 2) ℤ) (x y t : H) :
    LowDimensionalTopology.Sol.BundleRelations A x y t ↔
      ∀ r ∈ torusBundleRelators Aᵀ, FreeGroup.lift ![t, x, y] r = 1 := by
  simp only [torusBundleRelators, transpose_apply, Set.forall_mem_insert, Set.mem_singleton_iff,
    forall_eq, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, mul_inv_eq_one]
  exact ⟨fun h => ⟨h.comm, h.conj_x, h.conj_y⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

end Published3.Links.TorusBundle
