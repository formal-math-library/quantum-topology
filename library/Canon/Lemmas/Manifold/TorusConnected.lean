import Canon.Lemmas.Manifold.FlatTorus

/-!
# The flat torus is path connected

* `Manifold.FlatTorus.isPathConnected_torus`: the torus is path connected, as a continuous image
  of a Euclidean space.
-/

open Module
open scoped Manifold

noncomputable section

namespace Manifold.FlatTorus

/-- The torus is path connected, as a continuous image of a Euclidean space. -/
theorem isPathConnected_torus (d : ℕ) : PathConnectedSpace (FlatTorus d) :=
  proj_surjective.pathConnectedSpace continuous_proj

end Manifold.FlatTorus
