/-
Maps with amenable image.
-/
import Canon.Lemmas.Links2.Proofs.GroupTheory.InvariantMean
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.CollapseImages
import Canon.Published3.Topology.AmenableImage

/-!
# Maps with amenable image

The proofs call a group amenable when it has an invariant mean of the bounded real functions, the
official definition takes an invariant mean of the bounded complex functions. So the maps with
amenable image are the same.

## Main results

* `Published3.Links.AmenableImage.hasAmenableImage_iff`
-/

namespace Published3.Links.AmenableImage

/-- **Maps with amenable image.** The image of a continuous map on the fundamental groups carries
invariant means exactly when the map has amenable image in the official sense. -/
theorem hasAmenableImage_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Geometrisation.HasAmenableImage f ↔ Published3.HasAmenableImage f :=
  forall_congr' fun _ => Published2.Links.GroupTheory.hasInvariantMean_iff

end Published3.Links.AmenableImage
