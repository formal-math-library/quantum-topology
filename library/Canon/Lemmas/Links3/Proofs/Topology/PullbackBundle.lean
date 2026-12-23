import Canon.Bordism.Higher.StructureGroup.Proofs.PullbackBundle
import Canon.Published3.Topology.PullbackBundle

/-!
# The action of the group on a pullback of a principal bundle

The proofs on bordism with structure groups let the group act on the pairs of a point of a space and
a point of a principal bundle over the same point of the base. These pairs are the points of the
official pullback of the bundle, and the action is the same.

## Main results

* `Published3.Links.PullbackBundle.mulAction_pullbackBundle`
-/

open CobordismGeneral.StructureGroup

namespace Published3.Links.PullbackBundle

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Y]

/-- **The actions agree**: the group acts on the official pullback of a principal bundle along a
continuous map as it does in the proofs. -/
theorem mulAction_pullbackBundle (P : PrincipalBundleB G X) (f : C(Y, X)) :
    (pullbackBundle P f).mulAction = pullbackAction P.isPrincipalBundle f :=
  rfl

end Published3.Links.PullbackBundle
