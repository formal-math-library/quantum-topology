/-
The fibre on the boundary torus of a fibred solid torus, inside a part of the manifold.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RigidityExterior
import Canon.Published3.Seifert.FibreClass

/-!
# The fibre on the boundary of a fibred solid torus

`Manifold3.SeifertFibration.boundaryFibre V hA` is the fibre on the boundary torus of the fibred
solid torus `V`, as a closed curve in a set `A` which contains the torus.  The official
`Published3.Seifert.boundaryFibre V` is the closed curve in the manifold.

## Main results

* `Published3.Links.BoundaryFibre.subtypeVal_comp_boundaryFibre`: the agreement.
-/

namespace Published3.Links.BoundaryFibre

open Manifold3

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- **Agreement.**  In the manifold the two closed curves are equal. -/
theorem subtypeVal_comp_boundaryFibre (V : S.FibredTube) {A : Set M}
    (hA : ∀ z, V.boundaryPoint z ∈ A) :
    (ContinuousMap.mk Subtype.val continuous_subtype_val).comp
      (SeifertFibration.boundaryFibre V hA) = Published3.Seifert.boundaryFibre V := by
  ext θ
  exact congrArg (fun w => V.boundaryPoint (θ ^ V.p, w)) (zpow_natCast θ V.α)

end Published3.Links.BoundaryFibre
